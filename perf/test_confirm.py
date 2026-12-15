import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import bench
import compare
import confirm


class CheckoutBaseTests(unittest.TestCase):
    def test_only_reuses_the_dedicated_baseline(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve() / "head"
            root.mkdir()
            with patch.object(bench, "ROOT", str(root)):
                confirm.git("init")
                for message in ("first", "second"):
                    confirm.git("-c", "user.name=Test", "-c", "user.email=test@example.org",
                                "commit", "--allow-empty", "-m", message)
                head = confirm.git("rev-parse", "HEAD").strip()
                base = confirm.git("rev-parse", "HEAD^").strip()
                directory = root.parent / "baseline"
                confirm.checkout_base(base, directory)
                confirm.checkout_base(head, directory)
                self.assertEqual(confirm.git("-C", directory, "rev-parse", "HEAD").strip(), head)

                unrelated = root.parent / "notes"
                unrelated.mkdir()
                another = root.parent / "other-worktree"
                confirm.git("worktree", "add", "--detach", another, head)
                for occupied in (unrelated, another, root):
                    with self.subTest(path=occupied):
                        note = occupied / "local.txt"
                        note.write_text("keep")
                        with self.assertRaises(subprocess.CalledProcessError):
                            confirm.checkout_base(base, occupied)
                        self.assertEqual(note.read_text(), "keep")
                self.assertEqual(confirm.git("-C", another, "rev-parse", "HEAD").strip(), head)
                self.assertEqual(confirm.git("rev-parse", "HEAD").strip(), head)

                directory.rename(root.parent / "moved-baseline")
                another.rename(directory)
                with self.assertRaises(SystemExit):
                    confirm.checkout_base(base, directory)
                self.assertEqual((directory / "local.txt").read_text(), "keep")

    def test_adopts_the_unlocked_baseline_of_the_first_version(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve() / "head"
            root.mkdir()
            with patch.object(bench, "ROOT", str(root)):
                confirm.git("init")
                for message in ("first", "second"):
                    confirm.git("-c", "user.name=Test", "-c", "user.email=test@example.org",
                                "commit", "--allow-empty", "-m", message)
                head = confirm.git("rev-parse", "HEAD").strip()
                base = confirm.git("rev-parse", "HEAD^").strip()
                (root / "node_modules").mkdir()
                directory = root.parent / "perf-base"
                # What the first version left: an unlocked detached worktree linking to the head's modules.
                confirm.git("worktree", "add", "--detach", directory, head)
                os.symlink(os.path.join(bench.ROOT, "node_modules"), directory / "node_modules")
                (directory / "target").mkdir()
                confirm.checkout_base(base, directory)
                self.assertEqual(confirm.git("-C", directory, "rev-parse", "HEAD").strip(), base)
                self.assertTrue((directory / "target").is_dir())
                self.assertIn(f"locked {confirm.REASON}", confirm.git("worktree", "list", "--porcelain"))

    def test_fetching_a_missing_baseline_preserves_full_history(self):
        with tempfile.TemporaryDirectory() as tmp:
            upstream = Path(tmp) / "upstream"
            upstream.mkdir()
            commit = ["-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "--allow-empty"]
            head = Path(tmp) / "head"
            with patch.object(bench, "ROOT", str(upstream)):
                confirm.git("init")
                confirm.git(*commit, "-m", "parent")
                confirm.git("clone", "--no-local", upstream, head)
                confirm.git(*commit, "-m", "baseline")
                base = confirm.git("rev-parse", "HEAD").strip()
            with patch.object(bench, "ROOT", str(head)):
                confirm.checkout_base(base, Path(tmp) / "baseline")
                self.assertEqual(confirm.git("rev-list", "--count", base).strip(), "2")
                self.assertEqual(confirm.git("rev-parse", "--is-shallow-repository").strip(), "false")


class DependencyTests(unittest.TestCase):
    def test_baseline_installs_its_own_locked_dependencies(self):
        with tempfile.TemporaryDirectory() as tmp:
            base, head_modules = Path(tmp, "base"), Path(tmp, "head", "node_modules")
            base.mkdir()
            head_modules.mkdir(parents=True)
            (head_modules / "head-only").write_text("keep")
            (base / "node_modules").symlink_to(head_modules, target_is_directory=True)
            package = {"name": "fixture", "version": "1.0.0"}
            (base / "vendor").mkdir()
            (base / "vendor/package.json").write_text(json.dumps(package))
            manifest = {"name": "app", "version": "1.0.0", "dependencies": {"fixture": "file:vendor"}}
            (base / "package.json").write_text(json.dumps(manifest))
            (base / "package-lock.json").write_text(json.dumps({"lockfileVersion": 3, "packages": {
                "": manifest, "vendor": package, "node_modules/fixture": {"resolved": "vendor", "link": True}}}))
            with patch.dict(os.environ, {"npm_config_offline": "true", "npm_config_cache": tmp}):
                confirm.install_base_dependencies(base)
            self.assertEqual(json.loads((base / "node_modules/fixture/package.json").read_text()), package)
            self.assertEqual((head_modules / "head-only").read_text(), "keep")
            self.assertFalse((head_modules / "fixture").exists())


class MeasureAgainTests(unittest.TestCase):
    def test_alternates_the_checkouts_and_runs_only_the_needed_steps(self):
        calls = []

        def run_step(checkout, results, step, app, n):
            calls.append((checkout, step.__name__, app))
            for _, a, names in bench.steps():
                if a == app:
                    for name in names:
                        results.samples.setdefault(name, [1.0 if checkout == "base" else 2.0])

        names = ["nofib / compile / JVM warm", "nofib / compile / JVM allocated"]
        plan = confirm.selected_steps(names)
        with patch.object(bench, "run_step", side_effect=run_step):
            samples = confirm.measure_again(names, plan, {"base": "base", "head": "head"}, 3)
        self.assertEqual(calls, [("base", "jvm_warm", "nofib"), ("head", "jvm_warm", "nofib"),
                                 ("head", "jvm_warm", "nofib"), ("base", "jvm_warm", "nofib"),
                                 ("base", "jvm_warm", "nofib"), ("head", "jvm_warm", "nofib")])
        self.assertEqual(samples["base"], {name: [1.0] * 3 for name in names})
        self.assertEqual(samples["head"], {name: [2.0] * 3 for name in names})


class ConfirmationPlanTests(unittest.TestCase):
    def run_confirmation(self, names):
        # Exercise the default confirmation command and capture the actual build tasks
        # and processes. A JVM-only worksheet must work without a linked JS bundle.
        commands = []

        def measure(checkout, cmd):
            commands.append((Path(checkout.root).name, cmd))
            return 1, 1, {"times_ms": list(range(1, 51)), "time_ms": 1, "allocated_bytes": [1] * 50,
                          "retained_heap_bytes": 1, "session_heap_bytes": 1, "worksheet_heap_bytes": 1,
                          "worksheet_rss_bytes": 1, "session_ms": 1, "load_ms": 1}

        with tempfile.TemporaryDirectory() as tmp, \
                patch("sys.argv", ["confirm", "--base-dir", "baseline", "--results", tmp]), \
                patch.object(compare, "load_results"), patch.object(compare, "fetch_data"), \
                patch.object(confirm, "flagged_metrics", return_value=(
                    dict.fromkeys(names, 0.1), {"id": "a" * 40}, dict.fromkeys(names, "ms"))), \
                patch.object(confirm, "checkout_base"), patch.object(confirm, "install_base_dependencies"), \
                patch.object(bench, "closure", return_value=["app.mls"]), \
                patch.object(bench.Checkout, "java", ["java"]), \
                patch.object(bench.Checkout, "measure", measure), patch.object(subprocess, "run") as build:
            confirm.main()
            report = json.loads(Path(tmp, "confirm.json").read_text())
            self.assertEqual(report["rounds"], 4)
            self.assertCountEqual([m["name"] for m in report["metrics"]], names)
            build.assert_called_once()
            return build.call_args.args[0], commands

    def test_jvm_flags_only_build_jvm_and_use_one_process_per_step_per_side(self):
        tasks, cmds = self.run_confirmation([
            "parsing / compile / JVM cold", "parsing / compile / JVM warm (40 warm-ups)",
            "parsing / compile / JVM allocated (40 warm-ups)", "parsing / compile / JVM retained heap",
            "worksheet / load / JVM"])
        self.assertEqual(tasks, ["sbt", "-batch", "hkmc2PerfJVM/compile"])
        head = Path(bench.ROOT).name
        order = ["baseline", head, head, "baseline"] * 2
        steps = [["java", "compile", "1", "app.mls"], ["java", "compile", "50", "app.mls"],
                 ["java", "retain", "app.mls"], ["java", "worksheet"]]
        self.assertEqual(cmds, [(side, step) for side in order for step in steps])

    def test_mixed_worksheet_flags_link_the_js_bundle(self):
        tasks, cmds = self.run_confirmation(["worksheet / load / JVM", "worksheet / load / JS"])
        self.assertIn("hkmc2PerfJS/fullLinkJS", tasks)
        self.assertEqual(sum(cmd[0] == "java" for _, cmd in cmds), 8)
        self.assertEqual(sum(cmd[0] == "node" for _, cmd in cmds), 24)


class FlaggedTests(unittest.TestCase):
    def test_flags_only_changes_beyond_the_recent_range(self):
        def entry(commit, t, m):
            return {"commit": {"id": commit}, "benches": [{"name": "t", "value": t}, {"name": "m", "value": m}]}

        history = [entry("a", 100, 100), entry("b", 100, 120), entry("c", 100, 100)]
        data = {"entries": {"Time": history, "Memory": history}}
        results = {"time": [{"name": "t", "unit": "ms", "value": 110}], "memory": [{"name": "m", "unit": "MB", "value": 115}]}
        changes, commit, _ = confirm.flagged_metrics(results, data)
        self.assertEqual((changes, commit["id"]), ({"t": 0.1}, "c"))


class CompleteMetricsTests(unittest.TestCase):
    def test_drops_metrics_missing_a_round(self):
        samples = {"base": {"a": [1, 1], "b": [1]}, "head": {"a": [2, 2], "b": [2, 2]}}
        self.assertEqual(confirm.complete_metrics(["a", "b"], {"a": "ms", "b": "ms"}, samples, 2),
                         [{"name": "a", "unit": "ms", "base": [1, 1], "head": [2, 2]}])
