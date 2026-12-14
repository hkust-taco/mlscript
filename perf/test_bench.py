import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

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
