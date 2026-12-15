import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import Mock

import bench
import pr_page


class CheckoutTests(unittest.TestCase):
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


class ResultsTests(unittest.TestCase):
    def test_new_measurement_invalidates_previous_confirmation(self):
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "confirm.json").write_text(json.dumps({"base": "a" * 40, "rounds": 1, "metrics": []}))
            bench.write(bench.Results(), tmp, bench.iterations(True))
            self.assertIsNone(pr_page.load_confirmation(tmp))


class WarmWindowTests(unittest.TestCase):
    def test_both_windows_use_the_same_three_processes_and_keep_their_boundaries(self):
        checkout = Mock(java=["java"])
        curves = [list(range(offset + 1, offset + 17)) for offset in (0, 100, 200)]
        checkout.measure.side_effect = [
            (0, bench.MB, {"times_ms": times, "allocated_bytes": [t * bench.MB for t in times]})
            for times in curves]
        results = bench.Results()
        bench.jvm_warm(checkout, results, "parsing", [], bench.iterations(False))
        self.assertEqual(checkout.measure.call_count, 3)
        checkout.measure.assert_called_with(["java", "compile", "16"])
        self.assertEqual(results.jvm_times_ms["parsing"], curves)
        for metric in ("JVM warm", "JVM allocated"):
            name = "parsing / compile / " + metric
            self.assertEqual(results.samples[name], [v for times in curves for v in times[3:11]])
            self.assertEqual(results.samples[name + " (12 warm-ups)"], [v for times in curves for v in times[12:]])
        self.assertEqual(results.samples["parsing / compile / JVM warm peak RSS"], [1, 1, 1])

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
