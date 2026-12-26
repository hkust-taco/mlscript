import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

import bench
import confirm
import patterns
import pr_page


def samples(sizes, batches, value):
    return {size: {case: [value] * batches for case in patterns.CASES} for size in sizes}


class PatternTests(unittest.TestCase):
    def test_refresh_and_recheck_compile_the_same_variant_even_with_an_older_prelude(self):
        mode = "compiled"
        name = f"{mode} / patterns / compile / JVM warm (40 warm-ups)"
        expected = bench.workload_files(bench.jvm_warm, mode)
        with tempfile.TemporaryDirectory() as root:
            prelude = Path(root, bench.PRELUDE)
            prelude.parent.mkdir(parents=True)
            prelude.write_text("older prelude without refocusing")
            checkout = bench.Checkout(root)
            for initial in (True, False):
                plan = confirm.selected_steps([name], initial=initial)
                confirm.stage_plan(checkout, plan)
                files = bench.step_files(root, bench.jvm_warm, mode)
                self.assertEqual(files, expected)
                self.assertEqual(bench.source_digest(root, files).digest(),
                                 bench.source_digest(bench.ROOT, expected).digest())
                self.assertEqual(prelude.read_text(), "older prelude without refocusing")

    def test_pattern_modes_on_older_compilers_differ_only_at_match_sites(self):
        with tempfile.TemporaryDirectory() as root:
            ordinary = patterns.prepare(root, "ordinary", Path(root, patterns.PRELUDE))
            compiled = patterns.prepare(root, "compiled", Path(root, patterns.PRELUDE))
            self.assertEqual(len(ordinary), len(compiled))
            matches = 0
            for plain, annotated in zip(ordinary, compiled):
                source = Path(root, annotated).read_text()
                matches += source.count("@compile")
                self.assertNotIn("@annotations.refocus", source)
                self.assertEqual(Path(root, plain).read_text(), source.replace("@compile ", ""))
            self.assertEqual(matches, 13)

    def test_only_the_selected_implementation_contributes_to_compilation_time(self):
        with tempfile.TemporaryDirectory() as root:
            baseline = patterns.prepare(root, "recursive", Path(root, patterns.PRELUDE))
            self.assertEqual(len(baseline), 10)
            for file in baseline:
                functions = Path(root, file).read_text()
                self.assertNotRegex(functions, r"(?m)^\s*pattern ")
                self.assertNotIn("@compile", functions)
                self.assertNotIn("module Recursive", functions)
            for mode in ("ordinary", "compiled"):
                files = patterns.prepare(root, mode, Path(root, patterns.PRELUDE))
                self.assertEqual([Path(f).name for f in files], [Path(f).name for f in baseline])
                for file in files:
                    source = Path(root, file).read_text()
                    self.assertIn("  pattern ", source)
                    self.assertNotIn("module Recursive", source)

    def test_ordinary_opts_out_of_compiled_unapply(self):
        with tempfile.TemporaryDirectory() as root:
            prelude = Path(root, patterns.PRELUDE)
            prelude.parent.mkdir(parents=True)
            prelude.write_text("object naiveMatching\nobject refocus")
            for file in patterns.prepare(root, "ordinary", Path(root, patterns.PRELUDE)):
                source = Path(root, file).read_text()
                self.assertNotIn("@compile", source)
                self.assertNotIn("@annotations.refocus", source)
                for line in source.splitlines():
                    if line.strip().startswith("pattern "):
                        self.fail(f"missing opt-out in {file}: {line}")
                self.assertIn("@annotations.naiveMatching pattern ", source)

    def test_compiled_traversals_require_refocusing_when_available(self):
        with tempfile.TemporaryDirectory() as root:
            prelude = Path(root, patterns.PRELUDE)
            prelude.parent.mkdir(parents=True)
            for has_refocus in (False, True):
                prelude.write_text("object naiveMatching" + ("\nobject refocus" if has_refocus else ""))
                checked = []
                for file in patterns.prepare(root, "compiled", Path(root, patterns.PRELUDE)):
                    source = Path(root, file).read_text()
                    self.assertNotIn("@annotations.naiveMatching", source)
                    for line in source.splitlines():
                        if "@annotations.refocus pattern " in line:
                            checked.append((Path(file).stem, line.split()[2]))
                expected = [("Evaluator", "ByValue"), ("Evaluator", "ByName"), ("Fusion", "Steps"),
                            ("Nier26", "Parse"), ("Nier26", "Letters"), ("Precedence", "Parse")]
                self.assertEqual(checked, expected if has_refocus else [])

    def test_equal_weight_per_size_and_workload_after_batch_medians(self):
        process = samples(patterns.SHARED, 3, 1)
        # Two ShiftReduce shapes and four NIER variants each form one workload.
        count = len(patterns.SHARED) * (len(patterns.OTHERS) + 2)
        process["32"]["flat"] = [1, 2**(count - 3), 2**(count + 4)]
        process["32"]["nested"] = [2**(count + 3), 2**(count + 4), 1]
        self.assertAlmostEqual(patterns.score(process, patterns.SHARED, 3), 2)
        process["32"]["nier-ident-flat"] = [2**(4 * count)] * 3
        self.assertAlmostEqual(patterns.score(process, patterns.SHARED, 3), 4)
        del process["32"]["flat"]
        with self.assertRaises(ValueError):
            patterns.score(process, patterns.SHARED, 3)

    def test_eight_published_metrics_and_detailed_results(self):
        checkout = Mock(java=["java"])
        n = dict(bench.iterations(False), jvm_warm_procs=1)
        results = bench.Results()
        names = []
        for step, mode, metrics in bench.steps():
            if mode not in patterns.MODES:
                continue
            names.extend(metrics)
            if step is bench.jvm_warm:
                checkout.measure.return_value = (0, 0, {"times_ms": list(range(1, 51))})
                step(checkout, results, mode, [], n)
                self.assertEqual(results.samples[metrics[0]], list(range(41, 51)))
            else:
                sizes = patterns.SHARED if step is bench.run_patterns else patterns.LARGE
                scale = {"recursive": 1, "ordinary": 6, "compiled": 2}[mode]
                checkout.measure.side_effect = [
                    (0, 0, samples(sizes, n["pattern_run"], v * scale)) for v in (1, 100, 2)]
                step(checkout, results, mode, [], n)
                checkout.measure.side_effect = None
                self.assertAlmostEqual(results.time[-1]["value"], 2 * scale)
        published = pr_page.validate({"time": results.time, "memory": results.memory})
        self.assertEqual([b["name"] for b in published["time"]], names)
        self.assertEqual(len(set(names)), 8)
        self.assertNotIn(patterns.run_name("ordinary", patterns.LARGE), names)
        report = patterns.report(results)
        self.assertIn("| compile / JVM warm (40 warm-ups) | 45.500 ms |", report)
        self.assertIn("| invoice | 256 | 2.000 | 12.000 (6.00×) | 4.000 (2.00×) | 3.00× |", report)
        self.assertIn("| invoice | 8192 | 2.000 | — | 4.000 (2.00×) | — |", report)
        self.assertIn("| flat | 256 | 2.000 | 12.000 (6.00×) | 4.000 (2.00×) | 3.00× |", report)
        self.assertIn("| nier-ident-nested | 256 | 2.000 | 12.000 (6.00×) | 4.000 (2.00×) | 3.00× |", report)
        self.assertIn("| precedence | 8192 | 2.000 | — | 4.000 (2.00×) | — |", report)
        self.assertIn("| flat | 8192 | 2.000 | — | 4.000 (2.00×) | — |", report)

    def test_only_recheck_requested_group_and_prepare_js_once_per_revision(self):
        name = patterns.run_name("compiled", patterns.LARGE)
        plan = confirm.selected_steps([name], initial=False)
        self.assertEqual([(step, mode) for step, mode, _ in plan], [(bench.run_large_patterns, "compiled")])
        sides = {side: Mock(java=["java"], root=side) for side in ("base", "head")}
        with patch.object(bench, "closure", side_effect=lambda *_: ["Runtime.mls"]), \
                patch.object(patterns, "prepare", return_value=["Workload.mls"]), patch.object(bench, "run_step"):
            for pairs in (range(2), range(2, 4)):
                list(confirm.alternating_runs(plan, sides, pairs))
        for checkout in sides.values():
            checkout.measure.assert_called_once_with(["java", "compile", "1", "Runtime.mls", "Workload.mls"])

    def test_a_baseline_that_cannot_compile_the_workloads_leaves_out_only_their_samples(self):
        workloads, other = patterns.run_name("compiled", patterns.LARGE), "nofib / compile / JVM cold"

        def compile(side):
            def measure(cmd):
                # Like PerfCore, emit every module, including those that report errors.
                for f in cmd[3:]:
                    Path(sides[side].root, f).with_suffix(".mjs").write_text("")
                if side == "base":
                    raise SystemExit("compilation reported errors")
            return measure

        def run_step(checkout, results, step, app, n):
            value = 1 if checkout is sides["base"] else 2
            if step is bench.run_large_patterns:
                if not any(Path(checkout.root, patterns.directory(app)).glob("*.mjs")):
                    raise SystemExit("cannot find the emitted modules")
                results.samples[workloads] = [value]
            else:
                results.samples[other] = [value]

        with tempfile.TemporaryDirectory() as tmp:
            sides = {side: Mock(java=["java"], root=str(Path(tmp, side))) for side in ("base", "head")}
            for side, checkout in sides.items():
                checkout.measure.side_effect = compile(side)
            with patch.object(bench, "closure", return_value=[]), patch.object(bench, "run_step", side_effect=run_step):
                metrics = confirm.measure_again([workloads, other], {workloads: (0.1, "us"), other: (0.1, "ms")},
                                                sides, 4)
        self.assertEqual(metrics, [{"name": other, "unit": "ms", "base": [1] * 4, "head": [2] * 4}])
        for checkout in sides.values():
            checkout.measure.assert_called_once()
