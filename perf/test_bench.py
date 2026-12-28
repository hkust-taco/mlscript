import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

import bench
import compare
import patterns
import pr_page
import strings
import verify


class CheckoutTests(unittest.TestCase):
    def test_application_execution_rejects_a_short_parse_or_dropped_nofib_result(self):
        with tempfile.TemporaryDirectory() as tmp:
            library = Path(tmp, bench.RUNTIME).parent
            tree = library / "apps/parsing/Tree.mjs"
            tree.parent.mkdir(parents=True)
            tree.write_text("export default {}")
            (library / "Stack.mjs").write_text("export default {Cons: {class: class {}}}")
            module = Path(tmp, "app.mjs")
            for app, answer in (("parsing", "[]"), ("nofib", "['last result only']")):
                module.write_text("export default { run: () => " + answer + " }")
                with self.subTest(app=app):
                    proc = subprocess.run(["node", bench.RUN_JS, "run", module, app, "0", "1"],
                                          cwd=tmp, capture_output=True, text=True)
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn("AssertionError", proc.stderr)
                    self.assertNotIn("times_ms", proc.stdout)

    def test_scala_js_compilations_cannot_replace_modules_used_by_execution_steps(self):
        with tempfile.TemporaryDirectory() as tmp:
            checkout = bench.Checkout(tmp)
            bundle = Path(checkout.js_bundle)
            bundle.parent.mkdir(parents=True)
            bundle.write_text(r"""
                import {readFileSync, writeFileSync} from 'node:fs';
                export function compileFiles(files) {
                  for (const f of files) {
                    if (readFileSync(f, 'utf8') !== 'source') throw Error('wrong input');
                    writeFileSync(f.replace(/\.mls$/, '.mjs'), 'Scala.js');
                  }
                  return new Array(10000).fill(1);
                }
                export function timeCompile(files, count) {
                  compileFiles(files);
                  return Array(count).fill(1);
                }
            """)
            files = [bench.RUNTIME, "app.mls"]
            for f in [bench.PRELUDE, *files]:
                path = Path(tmp, f)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("source")
            for f in files:
                Path(tmp, f).with_suffix(".mjs").write_text("JVM")
            for step in (bench.js_compile, bench.js_retain):
                step(checkout, bench.Results(), "app", files, bench.iterations(True))
                for f in files:
                    self.assertEqual(Path(tmp, f).with_suffix(".mjs").read_text(), "JVM")

    def test_retained_heap_excludes_warmup_objects_released_after_a_gc_turn(self):
        with tempfile.TemporaryDirectory() as tmp:
            bundle = Path(tmp, "compiler.mjs")
            # Model a context that stays reachable until the turn following GC.
            # Both compilations allocate the same large array. Subtracting two
            # live contexts, or dropping both, would give a near-zero difference.
            bundle.write_text("""
                let pending;
                const collect = globalThis.gc;
                globalThis.gc = () => {
                  collect();
                  setImmediate(() => { pending = undefined; });
                };
                export function compileFiles() {
                  pending = new Array(2 ** 21).fill(1);
                  return pending;
                }
            """)
            output = subprocess.check_output(["node", "--expose-gc", bench.RUN_JS, "retain", bundle])
            self.assertGreater(json.loads(output)["retained_heap_bytes"], 4 * bench.MB)

    def test_relative_baseline_directory_resolves_the_js_bundle_once(self):
        with tempfile.TemporaryDirectory(dir=bench.ROOT) as tmp:
            root = Path(tmp) / "baselines" / "compiler"
            bundle = root / bench.JS_BUNDLE
            bundle.parent.mkdir(parents=True)
            bundle.write_text("export function timeCompile() { return [12]; }")
            checkout = bench.Checkout(os.path.relpath(root))
            output = subprocess.check_output(["node", bench.RUN_JS, "compile", checkout.js_bundle, "1"],
                                             cwd=checkout.root)
            self.assertEqual(json.loads(output)["times_ms"], [12])


class WorkloadTests(unittest.TestCase):
    def test_sampling_windows_and_compiler_drivers_are_part_of_the_measurement(self):
        n = bench.iterations(False)
        for step in (bench.jvm_warm, bench.js_compile, bench.run, bench.run_strings):
            app = "stress" if step is bench.run_strings else "parsing"
            with self.subTest(step=step.__name__):
                tag = bench.workload_id(step, app, n)
                self.assertNotEqual(tag, bench.workload_id(step, app, bench.iterations(True)))
                more = dict(n, jvm_warm_procs=7, js_procs=7, run_procs=7, pattern_procs=7)
                self.assertEqual(tag, bench.workload_id(step, app, more))
                with patch.object(bench, "PERF_JVM", __file__):
                    self.assertEqual(tag != bench.workload_id(step, app, n), step is bench.jvm_warm)

    def test_pattern_driver_sizes_and_scoring_only_invalidate_the_runs_that_use_them(self):
        def tags():
            return [bench.workload_id(step, "compiled", bench.iterations(False)) for step in
                    (bench.jvm_warm, bench.run_patterns, bench.run_large_patterns)]

        warm, shared, large = tags()
        with patch.object(patterns, "SHARED", ("4", "64", "256")):
            current = tags()
            self.assertEqual(current[0], warm)
            self.assertNotEqual(current[1], shared)
            self.assertEqual(current[2], large)
        for field, value in (("RUNNER", Path(__file__)), ("OTHERS", (*patterns.OTHERS, "new-case"))):
            with self.subTest(field=field), patch.object(patterns, field, value):
                current = tags()
                self.assertEqual(current[0], warm)
                self.assertNotEqual(current[1], shared)
                self.assertNotEqual(current[2], large)

    def test_transitive_imports_invalidate_only_their_consumers(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(bench, "ROOT", tmp), \
                patch.object(bench, "APPS", {"a": "a.mls", "b": "b.mls"}), \
                patch.object(bench, "WORKSHEET", "worksheet.mls"):
            for src in ("a.mls", "worksheet.mls"):
                Path(tmp, src).write_text('import "./lib.mjs"')
            Path(tmp, "lib.mls").write_text('import "./dep.mls"')
            Path(tmp, "dep.mls").write_text("one")
            Path(tmp, "b.mls").write_text("other")
            steps = [(bench.jvm_warm, "a"), (bench.run, "a"), (bench.js_worksheet, None), (bench.jvm_warm, "b")]
            old = [bench.workload_id(*step, bench.iterations(False)) for step in steps]
            Path(tmp, "dep.mls").write_text("two")
            self.assertEqual([bench.workload_id(*step, bench.iterations(False)) != tag for step, tag in zip(steps, old)],
                             [True, True, True, False])

    def test_node_steps_track_the_js_driver_and_pattern_runs_track_the_runtime(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(bench, "ROOT", tmp), \
                patch.object(bench, "APPS", {"app": "app.mls"}), patch.object(bench, "WORKSHEET", "worksheet.mls"), \
                patch.object(bench, "RUN_JS", os.path.join(tmp, "driver.mjs")):
            runtime = Path(tmp, bench.RUNTIME)
            runtime.parent.mkdir(parents=True)
            stack = runtime.with_name("Stack.mls")
            for path in ("app.mls", "worksheet.mls", "driver.mjs", runtime, stack):
                Path(tmp, path).write_text("one")
            steps = [(bench.jvm_cold, "app"), (bench.js_compile, "app"), (bench.js_retain, "app"), (bench.run, "app"),
                     (bench.jvm_worksheet, None), (bench.js_worksheet, None),
                     (bench.jvm_warm, "compiled"), (bench.run_patterns, "compiled"), (bench.run_large_patterns, "compiled")]

            def changed(path):
                old = [bench.workload_id(*step, bench.iterations(False)) for step in steps]
                Path(tmp, path).write_text("two")
                return [bench.workload_id(*step, bench.iterations(False)) != tag for step, tag in zip(steps, old)]

            self.assertEqual(changed("driver.mjs"), [False, True, True, True, False, True, False, False, False])
            # ShiftReduce imports std/Stack.mls. Only execution also depends on the runtime.
            self.assertEqual(changed(stack), [False] * 6 + [True, True, True])
            self.assertEqual(changed(runtime), [False] * 7 + [True, True])

    def test_a_run_tags_the_time_and_memory_metrics_of_each_step_and_keeps_their_descriptions(self):
        steps = [(bench.jvm_cold, "parsing", []), (bench.run, "parsing", [])]

        def run_step(checkout, results, step, app, n):
            results.ms(step.__name__ + " time", [1], "described")
            results.mb(step.__name__ + " memory", [bench.MB])
            return []

        with patch.object(bench, "steps", return_value=steps), patch.object(bench, "run_step", side_effect=run_step), \
                patch.object(bench, "log"):
            results = bench.measure(bench.Checkout(), bench.iterations(False))
        cold, run = (bench.workload_id(step, app, bench.iterations(False)) for step, app, _ in steps)
        self.assertNotEqual(cold, run)
        self.assertEqual([b["extra"] for b in results.time], [cold + " described", run + " described"])
        self.assertEqual([b["extra"] for b in results.memory], [cold, run])


class ResultsTests(unittest.TestCase):
    def test_output_counts_only_emitted_modules_in_the_measured_checkout(self):
        with tempfile.TemporaryDirectory() as tmp:
            # A previous run left another module in the same directory.
            Path(tmp, "driver.mls").write_text('import "./lib.mjs"')
            Path(tmp, "lib.mls").write_text('import "./helper.mjs"')
            Path(tmp, "helper.mjs").write_text("export const x = 1")
            Path(tmp, "driver.mjs").write_bytes(b"1234")
            Path(tmp, "lib.mjs").write_text("λ", encoding="utf-8")
            Path(tmp, "stale.mjs").write_bytes(b"x" * 1000)
            result = bench.Results()
            result.js_output(tmp, "parsing", ["driver.mls", "lib.mls", "lib.mls"])
            bench.write(result, tmp, bench.iterations(True))
            saved = pr_page.validate(compare.load_results(tmp))
            digest = saved["size"][0]["extra"]
            self.assertRegex(digest, "^sha256:[0-9a-f]{64}$")
            self.assertEqual(saved["size"], [{"name": "parsing / JS output size", "unit": "B", "value": 6,
                                               "extra": digest}])
            result.js_output(tmp, "parsing", ["lib.mls", "driver.mls"])
            self.assertEqual(result.size[-1]["extra"], digest)
            Path(tmp, "helper.mjs").write_text("export const x = 2")
            result.js_output(tmp, "parsing", ["lib.mls", "driver.mls"])
            self.assertNotEqual(result.size[-1]["extra"], digest)
            self.assertFalse(saved["time"] or saved["memory"])
            self.assertEqual(json.loads(Path(tmp, "raw.json").read_text())["js_bytes"],
                             {"parsing": {"driver.mjs": 4, "lib.mjs": 2}})
            self.assertIn("| parsing | `lib.mjs` | 2 |", Path(tmp, "size.md").read_text())
            with self.assertRaises(FileNotFoundError):
                result.js_output(tmp, "parsing", ["missing.mls"])

    def test_new_measurement_invalidates_previous_comparison(self):
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "confirm.json").write_text(json.dumps({"base": "a" * 40, "rounds": 1, "metrics": []}))
            Path(tmp, "pr-base.json").write_text(json.dumps({"sha": "a" * 40}))
            Path(tmp, "checkout.sha").write_text("a" * 40)
            bench.write(bench.Results(), tmp, bench.iterations(True))
            self.assertIsNone(pr_page.load_confirmation(tmp))
            self.assertFalse(Path(tmp, "pr-base.json").exists())
            self.assertFalse(Path(tmp, "checkout.sha").exists())


class ArtifactTests(unittest.TestCase):
    def test_aggregate_samples_must_come_from_the_recorded_batches(self):
        n = bench.iterations(False)
        cases = {case: [1] * n["pattern_run"] for case in patterns.CASES}
        groups = strings.GROUPS["typical"]
        processes = [{case: [1] * n["pattern_run"] for cases in groups.values() for case in cases}]
        name = patterns.run_name("compiled", patterns.LARGE)
        samples = {strings.run_name("typical", group): [1] for group in groups}
        samples[name] = [1]
        raw = {"samples": samples, "pattern_runs_us": {name: [{"8192": cases}]},
               "string_runs_us": {"typical": processes}}
        for step, app, case, data in ((bench.run_large_patterns, "compiled", "cbv", cases),
                                      (bench.run_strings, "typical", "route", processes[0])):
            names = next(names for s, a, names in bench.steps() if s is step and a == app)
            verify.check_batches(step, app, names, raw, n)
            data[case] = [2] * n["pattern_run"]
            with self.assertRaisesRegex(ValueError, "scores"):
                verify.check_batches(step, app, names, raw, n)

    def test_verification_rejects_plausible_but_inconsistent_results(self):
        app = "finger-tree-stress"
        step, _, names = next(s for s in bench.steps() if s[1] == app)
        n = bench.iterations(False)
        curves = [list(range(1, 51)) for _ in range(n["jvm_warm_procs"])]
        files = bench.step_files(bench.ROOT, step, app)
        module = str(Path(files[0]).with_suffix(".mjs"))
        tag = bench.workload_id(step, app, n)
        size = "sha256:" + bench.source_digest(bench.ROOT, files).hexdigest()
        measured = bench.Results()
        measured.ms(names[0], [t for curve in curves for t in curve[40:]], tag)
        measured.mb(names[1], [bench.MB] * (len(curves) * 10), tag)
        measured.add(bench.size_name(app), "B", [20], size)
        raw = {"samples": measured.samples, "meta": {"iterations": n},
               "jvm_times_ms": {app: curves}, "js_bytes": {app: {module: 20}}}
        with patch.object(bench, "steps", return_value=[(step, app, names)]):
            verify.verify(measured.series(), raw)
            for fields, key, wrong in (
                (measured.time[0], "value", 44.5),
                (measured.time[0], "range", "1 .. 50"),
                (measured.time[0], "unit", "us"),
                (measured.memory[0], "extra", "sha256:other"),
                (measured.samples, names[1], [1]),
                (raw["jvm_times_ms"], app, [curve[::-1] for curve in curves]),
                (raw["js_bytes"], app, {"leftover.mjs": 20}),
                (raw["js_bytes"], app, {module: 19}),
                (raw["meta"], "iterations", bench.iterations(True)),
            ):
                with self.subTest(key=key), patch.dict(fields, {key: wrong}), self.assertRaises(ValueError):
                    verify.verify(measured.series(), raw)


class TimingPrecisionTests(unittest.TestCase):
    def test_sub_microsecond_measurements_survive_publication_and_comparison(self):
        results = bench.Results()
        results.add("token", "us", [0.061, 0.064, 0.065])
        [entry] = pr_page.validate(results.series())["time"]
        self.assertEqual(entry["value"], 0.064)
        self.assertEqual(entry["range"], "0.061 .. 0.065")
        self.assertEqual(compare.display(entry["value"], "us", 1), "0.064 us")


class WarmWindowTests(unittest.TestCase):
    @patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request")
    def test_finger_tree_compiles_only_the_fixture_and_shares_one_jvm_for_both_metrics(self):
        app = "finger-tree-stress"
        fixture = "hkmc2/shared/src/test/mlscript-compile/FingerTreeList_StressTest.mls"
        self.assertTrue(Path(bench.ROOT, fixture).is_file())
        checkout = Mock(java=["java"])
        times = list(range(1, 51))
        checkout.measure.return_value = (0, 0, {"times_ms": times, "allocated_bytes": [t * bench.MB for t in times]})
        [(step, _, names)] = [s for s in bench.steps() if s[1] == app]
        with tempfile.TemporaryDirectory() as root:
            checkout.root = root
            output = Path(root, fixture).with_suffix(".mjs")
            output.parent.mkdir(parents=True)
            output.write_bytes(b"123")
            Path(root, fixture).write_text("val n = 1")
            with patch.object(bench, "steps", return_value=[(step, app, names)]):
                results = bench.measure(checkout, bench.iterations(False))
        checkout.measure.assert_called_once_with(["java", "compile", "50", fixture])
        self.assertEqual(results.jvm_times_ms[app], [times])
        expected = {f"{app} / compile / JVM {metric} (40 warm-ups)": times[40:] for metric in ("warm", "allocated")}
        self.assertEqual(results.samples, {**expected, f"{app} / JS output size": [3]})
        self.assertCountEqual(names, expected)

    @patch.dict(os.environ, GITHUB_EVENT_NAME="push")
    def test_both_windows_use_the_same_two_baseline_processes_and_keep_their_boundaries(self):
        checkout = Mock(java=["java"])
        curves = [list(range(offset + 1, offset + 51)) for offset in (0, 100)]
        checkout.measure.side_effect = [
            (0, bench.MB, {"times_ms": times, "allocated_bytes": [t * bench.MB for t in times]})
            for times in curves]
        results = bench.Results()
        bench.jvm_warm(checkout, results, "parsing", [], bench.iterations(False))
        self.assertEqual(checkout.measure.call_count, 2)
        checkout.measure.assert_called_with(["java", "compile", "50"])
        self.assertEqual(results.jvm_times_ms["parsing"], curves)
        for metric in ("JVM warm", "JVM allocated"):
            name = "parsing / compile / " + metric
            self.assertEqual(results.samples[name], [v for times in curves for v in times[3:11]])
            self.assertEqual(results.samples[name + " (40 warm-ups)"], [v for times in curves for v in times[40:]])
        self.assertEqual(results.samples["parsing / compile / JVM warm peak RSS"], [1, 1])
        self.assertEqual(results.time[1]["range"], "41 .. 150")

    @patch.dict(os.environ, GITHUB_EVENT_NAME="pull_request")
    def test_pr_times_one_jvm_and_excludes_warmup_from_median_and_range(self):
        checkout = Mock(java=["java"])
        checkout.measure.return_value = (0, bench.MB, {"times_ms": [9999] * 40 + list(range(1, 11))})
        results = bench.Results()
        bench.jvm_warm(checkout, results, "nofib", [], bench.iterations(False))
        checkout.measure.assert_called_once_with(["java", "compile", "50"])
        late = next(b for b in results.time if b["name"] == "nofib / compile / JVM warm (40 warm-ups)")
        self.assertEqual((late["value"], late["range"]), (5.5, "1 .. 10"))

    def test_quick_run_without_allocations_does_not_claim_a_long_warmup(self):
        checkout = Mock(java=["java"])
        checkout.measure.return_value = (0, bench.MB, {"times_ms": [100, 2, 3]})
        results = bench.Results()
        bench.jvm_warm(checkout, results, "nofib", [], bench.iterations(True))
        checkout.measure.assert_called_once_with(["java", "compile", "3"])
        self.assertEqual(results.samples, {"nofib / compile / JVM warm": [2, 3],
                                          "nofib / compile / JVM warm peak RSS": [1]})


class CompilationSampleTests(unittest.TestCase):
    def test_jvm_compile_does_not_request_garbage_collection(self):
        # GC causes are deterministic even when ordinary allocation triggers a collection.
        with tempfile.TemporaryDirectory() as tmp:
            gc_log = Path(tmp) / "gc.log"
            proc = subprocess.run(
                ["java", "-Xss8M", f"-Xlog:gc:file={gc_log}", "-cp", bench.jvm_classpath(),
                 "hkmc2.perf.PerfMain", "compile", "1", "hkmc2Perf/bench/Worksheet.mls"],
                cwd=bench.ROOT, check=True, capture_output=True, text=True)
            self.assertEqual(len(json.loads(proc.stdout.splitlines()[-1])["times_ms"]), 1)
            self.assertNotIn("System.gc()", gc_log.read_text())
