import os
from pathlib import Path
import subprocess
import tempfile
import unittest


class DownloadResultsTests(unittest.TestCase):
    def test_only_skip_after_a_successful_empty_lookup(self):
        script = Path(__file__).with_name("download_pr_results.sh")
        for lookup_status, ids, download_status, expected_status in (
            (23, "", 0, 23), (23, "123", 0, 23), (0, "", 0, 0),
            (0, "123", 0, 0), (0, "123", 42, 42),
        ):
            with self.subTest(lookup=lookup_status, ids=ids, download=download_status), \
                    tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                gh = root / "gh"
                gh.write_text("""#!/bin/sh
case "$1" in
  api) echo "$ARTIFACT_IDS"; exit "$LOOKUP_STATUS" ;;
  run) touch "$RUNNER_TEMP/download"; exit "$DOWNLOAD_STATUS" ;;
  *) exit 99 ;;
esac
""")
                gh.chmod(0o755)
                output = root / "output"
                output.touch()
                env = {**os.environ, "PATH": tmp + os.pathsep + os.environ["PATH"],
                       "RUNNER_TEMP": tmp, "GITHUB_OUTPUT": str(output), "GITHUB_REPOSITORY": "org/repo", "RUN_ID": "1",
                       "LOOKUP_STATUS": str(lookup_status), "ARTIFACT_IDS": ids, "DOWNLOAD_STATUS": str(download_status)}
                proc = subprocess.run(["bash", script], env=env, capture_output=True, text=True)
                self.assertEqual(proc.returncode, expected_status, proc.stderr)
                self.assertEqual((root / "download").exists(), bool(ids) and lookup_status == 0)
                self.assertEqual(output.read_text(), "found=true\n" if ids and expected_status == 0 else "")
