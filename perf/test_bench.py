import json
from pathlib import Path
import subprocess
import tempfile
import unittest

import bench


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
