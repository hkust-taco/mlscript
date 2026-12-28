import contextlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import bench
import compare_jvm


class ComparisonTests(unittest.TestCase):
    def test_manual_comparison_stages_current_imports_and_rejects_shadowing(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(bench, "ROOT", tmp), \
                patch.object(bench, "APPS", {"app": "app.mls"}):
            base = Path(tmp, "base")
            base.mkdir()
            (base / "app.mls").write_text("old benchmark")
            Path(tmp, "app.mls").write_text('import "./lib.mls"')
            Path(tmp, "lib.mls").write_text('import "./external.mjs"')
            Path(tmp, "external.mjs").write_text("export default 1")
            compare_jvm.stage_applications(base)
            for name in ("app.mls", "lib.mls", "external.mjs"):
                self.assertEqual((base / name).read_bytes(), Path(tmp, name).read_bytes())
            (base / "external.mls").write_text("old module")
            with self.assertRaisesRegex(SystemExit, "different benchmark inputs"):
                compare_jvm.stage_applications(base)

    def test_window_changes_compare_neighbors_before_taking_the_median(self):
        # Large differences between pairs make a ratio of pooled medians give a different answer.
        calls = []
        samples = iter([(100, 100), (100, 102), (300, 270), (300, 300)])

        def run_step(side, results, step, app, n):
            calls.append(side)
            self.assertIs(step, bench.jvm_warm)
            self.assertEqual(n["jvm_warm_procs"], 1)
            early, late = next(samples)
            results.jvm_times_ms[app] = [[999] * 3 + [early] * 8 + [999] * 29 + [late] * 10]

        output = io.StringIO()
        with patch.object(bench, "APPS", {"parsing": "app"}), patch.object(compare_jvm.confirm, "PAIRS", 2), \
                patch.object(bench, "run_step", side_effect=run_step), contextlib.redirect_stdout(output):
            curves = compare_jvm.measure({"base": "base", "head": "head"})
            compare_jvm.report("abcdef12", "12345678", curves)
        self.assertEqual(calls, ["base", "head", "head", "base"])
        self.assertIn("| parsing | 4–11 | +0.00% | +0.00% | +0.00% |", output.getvalue())
        self.assertIn("| parsing | 41–50 | -4.00% | +2.00% | -10.00% |", output.getvalue())

    def test_missing_measurement_stops_the_comparison(self):
        with patch.object(bench, "run_step", side_effect=SystemExit("failed")):
            with self.assertRaisesRegex(SystemExit, "Missing JVM measurement"):
                compare_jvm.measure({"base": "base", "head": "head"})

    def test_only_an_ancestor_can_be_built(self):
        with patch.object(compare_jvm.confirm, "checkout_base") as checkout:
            for base, message in (("HEAD", "full lowercase commit SHA"), ("0" * 40, "ancestor of HEAD")):
                err = io.StringIO()
                with self.subTest(base=base), patch("sys.argv", ["compare_jvm", base]), contextlib.redirect_stderr(err):
                    with self.assertRaises(SystemExit):
                        compare_jvm.main()
                    self.assertIn(message, err.getvalue())
            checkout.assert_not_called()
