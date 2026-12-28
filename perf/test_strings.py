import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

import bench
import confirm
import pr_page
import strings


class StringBenchmarks(unittest.TestCase):
    def test_weight_cases_equally_and_reject_missing_or_invalid_timings(self):
        groups = {"prefix": ("short", "long")}
        process = {"short": [1, 100, 1], "long": [9, 9, 9]}
        self.assertAlmostEqual(strings.score(process, groups, 3)["prefix"], 3)
        for bad in ({"short": [1, 1, 1]}, dict(process, extra=[1, 1, 1]),
                    dict(process, long=[9]), dict(process, short=[1, 0, 1]),
                    dict(process, short=[1, float("nan"), 1])):
            with self.assertRaises(ValueError):
                strings.score(bad, groups, 3)

    def test_driver_changes_do_not_invalidate_compile_or_size_inputs(self):
        def tags():
            return [bench.workload_id(step, "stress", bench.iterations(False)) for step in (bench.jvm_warm, bench.run_strings)]

        compile_id, run_id = tags()
        with patch.object(strings, "RUNNER", Path(__file__)):
            changed_compile, changed_run = tags()
        self.assertEqual(compile_id, changed_compile)
        self.assertNotEqual(run_id, changed_run)
        self.assertIn(bench.RUNTIME, bench.workload_files(bench.run_strings, "stress"))
        self.assertNotIn(bench.RUNTIME, bench.workload_files(bench.jvm_warm, "stress"))

    def test_separate_metrics_and_exact_module_sizes_on_an_older_checkout(self):
        # The baseline can predate the fixtures. Only the selected modules
        # should contribute to the size, even if a previous run left others.
        with tempfile.TemporaryDirectory() as root:
            checkout = Mock(java=["java"], root=root)
            plan = [step for step in bench.steps() if step[1] in strings.MODULES]
            n = dict(bench.iterations(False), jvm_warm_procs=1, pattern_procs=1)
            for suite in strings.MODULES:
                bench.copy_inputs(bench.ROOT, root, strings.files(suite))
            Path(root, "hkmc2Perf/bench/strings/unused.mjs").write_bytes(b"unused")

            def measure(cmd):
                if cmd[0] == "java":
                    for file in cmd[3:]:
                        Path(root, file).with_suffix(".mjs").write_bytes(Path(file).stem.encode())
                    return 0, 0, {"times_ms": list(range(1, 51)), "allocated_bytes": [bench.MB] * 50}
                suite = cmd[-3]
                return 0, 0, {case: [1] * n["pattern_run"]
                              for cases in strings.GROUPS[suite].values() for case in cases}

            checkout.measure.side_effect = measure
            with patch.object(bench, "steps", return_value=plan):
                results = bench.measure(checkout, n)
            clean = pr_page.validate(results.series())
            published = {b["name"] for kind in ("time", "memory") for b in clean[kind]}
            self.assertEqual(published, {name for _, _, names in plan for name in names})
            self.assertEqual({b["name"]: b["value"] for b in clean["size"]},
                             {"typical / strings / JS output size": len("TokensFields"),
                              "stress / strings / JS output size": len("OverlapLookahead")})
            for b in clean["size"]:
                suite = b["name"].split(" / ")[0]
                self.assertEqual(b["extra"], "sha256:" + bench.source_digest(root, strings.files(suite)).hexdigest())
            bench.write(results, root, n)
            self.assertIn("suffix8192", Path(root, "strings.md").read_text())
            sizes = Path(root, "size.md").read_text()
            self.assertIn("| typical / strings | 2 | 12 |", sizes)
            self.assertIn("| stress / strings | `Lookahead.mjs` | 9 |", sizes)
            raw = json.loads(Path(root, "raw.json").read_text())
            self.assertEqual(raw["string_runs_us"], results.string_runs)
            self.assertEqual(raw["js_bytes"], results.js_bytes)

    def test_runtime_only_recheck_prepares_both_revisions_once(self):
        flags = [strings.run_name("stress", group) for group in ("recursive values", "long remainder")]
        plan = confirm.selected_steps(flags, initial=False)
        self.assertEqual([(step, app) for step, app, _ in plan], [(bench.run_strings, "stress")])
        checkouts = {side: Mock(java=["java"]) for side in ("base", "head")}
        with patch.object(bench, "closure", return_value=["Runtime.mls"]), patch.object(bench, "run_step") as run:
            sides = [side for side, _ in confirm.alternating_runs(plan, checkouts, range(2))]
        self.assertEqual(sides, ["base", "head", "head", "base"])
        self.assertEqual(run.call_count, 4)
        for checkout in checkouts.values():
            checkout.measure.assert_called_once_with(["java", "compile", "1", "Runtime.mls", *strings.files("stress")])
