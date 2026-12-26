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
import patterns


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
    def test_baseline_build_uses_the_current_measurement_drivers(self):
        with tempfile.TemporaryDirectory() as root, patch.object(confirm, "checkout_base"), \
                patch.object(confirm, "install_base_dependencies"), patch.object(bench, "build") as build:
            paths = (bench.PERF_CORE, bench.PERF_JVM, bench.PERF_JS)
            for path in paths:
                Path(root, path).parent.mkdir(parents=True)
                Path(root, path).write_text("incompatible driver")

            def check_sources(directory, *, scala_js):
                for path in paths:
                    self.assertEqual(Path(directory, path).read_bytes(), Path(bench.ROOT, path).read_bytes())

            build.side_effect = check_sources
            confirm.build_base("a" * 40, root, scala_js=False)
            build.assert_called_once()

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
    def setUp(self):
        stage = patch.object(confirm, "stage_plan")
        stage.start()
        self.addCleanup(stage.stop)

    def test_only_the_flag_keeps_a_shared_step_running(self):
        time = "finger-tree-stress / compile / JVM warm (40 warm-ups)"
        allocation = "finger-tree-stress / compile / JVM allocated (40 warm-ups)"
        old = {"commit": {"id": "base"}, "benches": [{"name": name, "unit": unit, "value": 100}
                                                        for name, unit in ((time, "ms"), (allocation, "MB"))]}
        data = {"entries": {"Time": [old], "Memory": [old]}}
        results = {"time": [{"name": time, "unit": "ms", "value": 95.4}],
                   "memory": [{"name": allocation, "unit": "MB", "value": 90}]}
        flags, _, candidates, _ = confirm.recheck_plan(results, data, regressions_only=False, confirmed=set())
        self.assertEqual(flags, [allocation])

        def run_step(side, results, step, app, n):
            self.assertIs(step, bench.jvm_warm)
            self.assertEqual(app, "finger-tree-stress")
            results.samples[allocation] = [100 if side == "base" else allocated]
            if run.call_count != missing:
                results.samples[time] = [100 if side == "base" else elapsed]

        for allocated, elapsed, missing, calls, expected in [
            (90, 94, None, 8, [allocation, time]),  # A 4.6% initial speedup reaches 6%.
            (90, 95, None, 8, [allocation]),        # Exactly 5%.
            (90, 110, None, 8, [allocation]),       # Reversed.
            (90, 94, 6, 8, [allocation]),           # One missing sample.
            (100, 94, None, 4, [allocation]),       # Allocation ties after two pairs.
        ]:
            with self.subTest(allocated=allocated, elapsed=elapsed, missing=missing), \
                    patch.object(bench, "run_step", side_effect=run_step) as run:
                metrics = confirm.measure_again(flags, candidates, {"base": "base", "head": "head"}, 4)
                self.assertEqual(run.call_count, calls)
                self.assertEqual([m["name"] for m in metrics], expected)

    def test_alternates_the_checkouts_and_runs_only_the_needed_steps(self):
        calls = []

        def run_step(checkout, results, step, app, n):
            calls.append((checkout, step.__name__, app))
            for _, a, names in bench.steps():
                if a == app:
                    for name in names:
                        results.samples.setdefault(name, [1.0 if checkout == "base" else 2.0])

        names = ["nofib / compile / JVM warm (40 warm-ups)", "nofib / compile / JVM allocated (40 warm-ups)"]
        with patch.object(bench, "run_step", side_effect=run_step):
            metrics = confirm.measure_again(names, dict.fromkeys(names, (0.1, "ms")),
                                            {"base": "base", "head": "head"}, 3)
        self.assertEqual(calls, [("base", "jvm_warm", "nofib"), ("head", "jvm_warm", "nofib"),
                                 ("head", "jvm_warm", "nofib"), ("base", "jvm_warm", "nofib"),
                                 ("base", "jvm_warm", "nofib"), ("head", "jvm_warm", "nofib")])
        self.assertEqual(metrics, [{"name": name, "unit": "ms", "base": [1.0] * 3, "head": [2.0] * 3}
                                   for name in names])

    def test_only_impossible_changes_stop_after_two_balanced_pairs(self):
        cold = "parsing / compile / JS cold"
        warm = "parsing / compile / JS warm"
        calls = []
        # The cold speedup starts below 5%, then exceeds it. Both warm
        # pairs slow down, but the two sets of medians overlap.
        cold_times = iter([100, 98, 98, 100, 100, 85, 85, 100])
        warm_times = iter([100, 110, 130, 120])

        def run_step(side, results, step, app, n):
            calls.append((side, n["js_compile"]))
            results.samples[cold] = [next(cold_times)]
            if n["js_compile"] > 1:
                results.samples[warm] = [next(warm_times)]

        candidates = {cold: (-0.10, "ms"), warm: (0.10, "ms")}
        with patch.object(bench, "run_step", side_effect=run_step):
            metrics = confirm.measure_again([cold, warm], candidates,
                                            {"base": "base", "head": "head"}, 4)
        order = ["base", "head", "head", "base"]
        self.assertEqual(calls, [(side, n) for n in (4, 1) for side in order])
        by_name = {m["name"]: m for m in metrics}
        self.assertEqual(by_name[warm], {"name": warm, "unit": "ms", "base": [100, 120],
                                         "head": [110, 130], "stopped_early": True})
        self.assertTrue(compare.remeasured(by_name[cold], -0.10)[1])

    def test_ties_and_reversed_speedups_stop_even_when_they_share_a_step(self):
        time = "nofib / compile / JVM warm (40 warm-ups)"
        allocation = "nofib / compile / JVM allocated (40 warm-ups)"

        def run_step(side, results, step, app, n):
            results.samples[time] = [100]
            results.samples[allocation] = [100 if side == "base" else 130]

        with patch.object(bench, "run_step", side_effect=run_step) as run:
            metrics = confirm.measure_again([time, allocation], {time: (0.1, "ms"), allocation: (-0.1, "MB")},
                                            {"base": "base", "head": "head"}, 4)
        self.assertEqual(run.call_count, 4)
        self.assertEqual(len(metrics), 2)
        for metric in metrics:
            self.assertTrue(metric["stopped_early"])
            self.assertEqual(len(metric["base"]), 2)
            self.assertEqual(len(metric["head"]), 2)

    def test_missing_round_is_never_an_early_stop(self):
        name = "parsing / compile / JVM cold"
        for missing in (1, 6):
            def run_step(side, results, step, app, n):
                if run.call_count == missing:
                    raise SystemExit("unavailable")
                results.samples[name] = [1 if side == "base" else 2]

            with self.subTest(missing=missing), patch.object(bench, "run_step", side_effect=run_step) as run:
                self.assertEqual(confirm.measure_again([name], {name: (1, "ms")},
                                                       {"base": "base", "head": "head"}, 4), [])


class ConfirmationPlanTests(unittest.TestCase):
    def run_confirmation(self, names):
        # Exercise the default confirmation command and capture the actual build tasks
        # and processes. A JVM-only worksheet must work without a linked JS bundle.
        commands = []
        # An eligible warm JS timing must neither trigger linking nor extend a cold-only step.
        candidates = dict.fromkeys(names, (0.1, "ms"))
        candidates["parsing / compile / JS warm"] = (0.02, "ms")

        def measure(checkout, cmd):
            side = Path(checkout.root).name
            if bench.RUN_JS in cmd:
                # A Scala.js compiler process can run in an isolated input directory.
                bundle = Path(cmd[cmd.index(bench.RUN_JS) + 2])
                side = bundle.parents[len(Path(bench.JS_BUNDLE).parts) - 1].name
            commands.append((side, cmd))
            value = 1 if side == "baseline" else 2
            count = int(cmd[-2]) if "compile" in cmd else 1
            return 1, 1, {"times_ms": [value] * count, "time_ms": value, "allocated_bytes": [value] * count,
                          "retained_heap_bytes": value, "session_heap_bytes": value, "worksheet_heap_bytes": value,
                          "worksheet_rss_bytes": value, "session_ms": value, "load_ms": value}

        with tempfile.TemporaryDirectory() as tmp, \
                patch("sys.argv", ["confirm", "--base-dir", "baseline", "--results", tmp]), \
                patch.object(compare, "load_results"), patch.object(compare, "fetch_data", return_value=None), \
                patch.object(confirm, "recheck_plan", return_value=(names, {"id": "a" * 40}, candidates, {})), \
                patch.object(confirm, "checkout_base"), patch.object(confirm, "install_base_dependencies"), \
                patch.object(bench, "copy_inputs"), patch.object(bench, "stage_inputs"), \
                patch.object(bench, "closure", return_value=["app.mls"]), \
                patch.object(bench.Results, "js_output"), \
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

    def test_finger_tree_flags_share_one_jvm_per_side_and_pair(self):
        tasks, cmds = self.run_confirmation([
            "finger-tree-stress / compile / JVM warm (40 warm-ups)",
            "finger-tree-stress / compile / JVM allocated (40 warm-ups)"])
        self.assertEqual(tasks, ["sbt", "-batch", "hkmc2PerfJVM/compile"])
        self.assertEqual([cmd for _, cmd in cmds], [
            ["java", "compile", "50", "hkmc2/shared/src/test/mlscript-compile/FingerTreeList_StressTest.mls"]
        ] * (2 * confirm.PAIRS))

    def test_sizes_never_schedule_or_join_rechecks(self):
        size = "compiled / patterns / JS output size"
        warm = "compiled / patterns / compile / JVM warm (40 warm-ups)"
        old = {"commit": {"id": "base"}, "benches": [{"name": warm, "unit": "ms", "value": 100}]}
        data = {"entries": {"Time": [old], "Memory": [old],
                            "Size": [dict(old, benches=[{"name": size, "unit": "B", "value": 100}])]}}
        results = {"time": [{"name": warm, "unit": "ms", "value": 110}], "memory": [],
                   "size": [{"name": size, "unit": "B", "value": 200}]}
        flags, _, candidates, _ = confirm.recheck_plan(results, data, regressions_only=False, confirmed=set())
        self.assertEqual(flags, [warm])
        self.assertEqual(set(candidates), {warm})
        self.assertEqual(confirm.selected_steps([size], initial=False), [])

    def test_mixed_worksheet_flags_link_the_js_bundle(self):
        tasks, cmds = self.run_confirmation(["worksheet / load / JVM", "worksheet / load / JS"])
        self.assertIn("hkmc2PerfJS/fullLinkJS", tasks)
        self.assertEqual(sum(cmd[0] == "java" for _, cmd in cmds), 8)
        self.assertEqual(sum(cmd[0] == "node" for _, cmd in cmds), 24)

    def test_js_compilation_counts_are_specific_to_each_application(self):
        tasks, cmds = self.run_confirmation(["parsing / compile / JS cold", "nofib / compile / JS warm"])
        self.assertIn("hkmc2PerfJS/fullLinkJS", tasks)
        # Each side keeps three independent Node processes for each application.
        self.assertEqual([cmd[-2] for _, cmd in cmds], (["1"] * 3 + ["4"] * 3) * 8)


class FlaggedTests(unittest.TestCase):
    def test_early_window_alone_never_schedules_a_recheck(self):
        time = "nofib / compile / JVM warm"
        memory = "parsing / compile / JVM allocated"
        commit = {"id": "base"}
        data = {"entries": {"Time": [{"commit": commit, "benches": [{"name": time, "unit": "ms", "value": 100}]}],
                            "Memory": [{"commit": commit, "benches": [{"name": memory, "unit": "MB", "value": 100}]}]}}
        results = {"time": [{"name": time, "unit": "ms", "value": 80}],
                   "memory": [{"name": memory, "unit": "MB", "value": 120}]}
        flags, _, candidates, _ = confirm.recheck_plan(results, data, regressions_only=False, confirmed=set())
        self.assertEqual(flags, [])
        self.assertEqual(candidates, {})
        self.assertEqual(compare.geomean_changes(results, {time: 100, memory: 100}),
                         {"time": None, "memory": None, "size": None})

    def test_flags_only_changes_beyond_the_recent_range(self):
        def entry(commit, t, m):
            return {"commit": {"id": commit}, "benches": [{"name": "t", "unit": "ms", "value": t},
                                                            {"name": "m", "unit": "MB", "value": m}]}

        history = [entry("a", 100, 100), entry("b", 100, 120), entry("c", 100, 100)]
        data = {"entries": {"Time": history, "Memory": history}}
        results = {"time": [{"name": "t", "unit": "ms", "value": 110}], "memory": [{"name": "m", "unit": "MB", "value": 115}]}
        flags, commit, candidates, _ = confirm.recheck_plan(results, data, regressions_only=False, confirmed=set())
        self.assertEqual((flags, commit["id"]), (["t"], "c"))
        self.assertEqual(candidates, {"t": (0.1, "ms"), "m": (0.15, "MB")})

    def test_rechecks_only_regressions_before_limiting_the_number_of_metrics(self):
        known = {str(i) for i in range(compare.MAX_FLAGS)}
        names = [*known, "speedup", "new"]
        old = {"commit": {"id": "base"}, "benches": [{"name": k, "unit": "ms", "value": 100} for k in names]}
        data = {"entries": {"Time": [old], "Memory": [old]}}
        results = {"time": [{"name": k, "unit": "ms", "value": {"speedup": 50, "new": 110}.get(k, 120)}
                            for k in names], "memory": []}
        flags, _, candidates, _ = confirm.recheck_plan(results, data, regressions_only=True, confirmed=known)
        self.assertEqual(flags, ["new"])
        self.assertEqual(candidates, {"new": (0.1, "ms")})
        flags, _, _, _ = confirm.recheck_plan(results, data, regressions_only=True, confirmed=set())
        self.assertEqual(set(flags), known)
        flags, _, _, _ = confirm.recheck_plan(results, data, regressions_only=False, confirmed=set())
        self.assertIn("speedup", flags)


class IsolatedCompilationTests(unittest.TestCase):
    def test_isolated_copy_emits_the_same_bytes_as_the_checkout(self):
        # Runs the built compiler, which the mocked tests of compile_sizes cannot stand for.
        # compile_sizes names the sources that the compiler reads without an import. A source
        # missing from the copy fails every comparison of changed inputs with only a warning in
        # the job log, and output that depended on its directory would bias those comparisons.
        # The finger tree fixture imports the standard library. The parser uses a std/ import.
        apps = ("finger-tree-stress", "ordinary")
        files = {app: bench.step_files(bench.ROOT, bench.jvm_warm, app) for app in apps}
        checkout = bench.Checkout()
        checkout.measure(checkout.java + ["compile", "1"] + [f for app in apps for f in files[app]])
        emitted = bench.Results()
        for app in apps:
            emitted.js_output(bench.ROOT, app, files[app])
        for size in emitted.size:
            self.assertGreater(size["value"], 0)
            # One workload per copy. Together, the imports of the fixture would bring the runtime to the patterns.
            self.assertEqual(confirm.compile_sizes(checkout, {size["name"]}), {size["name"]: size})


class PRBaselineTests(unittest.TestCase):
    SHA = "a" * 40
    TIME = {"name": "compiled / patterns / run / JS (4 to 256)", "unit": "us", "value": 46.7}
    MEMORY = {"name": "nofib / compile / JS retained heap", "unit": "MB", "value": 344}

    def test_recheck_without_a_refresh_stages_the_current_imports_before_the_first_pair(self):
        name = "parsing / compile / JVM cold"

        def measure(checkout, cmd):
            self.assertEqual(cmd, ["java", "compile", "1", "app.mls", "lib.mls"])
            self.assertEqual(Path(checkout.root, "lib.mls").read_text(), "current library")
            return 1, bench.MB, {"times_ms": [1]}

        with tempfile.TemporaryDirectory() as head, tempfile.TemporaryDirectory() as base, \
                patch.object(bench, "ROOT", head), patch.object(bench, "APPS", {"parsing": "app.mls"}), \
                patch.object(bench.Checkout, "java", ["java"]), patch.object(bench.Checkout, "measure", measure):
            Path(head, "app.mls").write_text('import "./lib.mjs"')
            Path(head, "lib.mls").write_text("current library")
            Path(base, "app.mls").write_text("old app")
            Path(base, "lib.mls").write_text("old library")
            checkouts = {"base": bench.Checkout(base), "head": bench.Checkout(head)}
            metric, = confirm.measure_again([name], {name: (0.1, "ms")}, checkouts, 2)
            self.assertEqual(metric["base"], [1, 1])
            self.assertEqual(metric["head"], [1, 1])

    def test_depth_one_merge_pins_the_tested_target_for_rechecks_and_publication(self):
        identity = ("-c", "user.name=Test", "-c", "user.email=test@example.org")
        with tempfile.TemporaryDirectory() as tmp:
            upstream, checkout = Path(tmp, "upstream"), Path(tmp, "checkout")
            upstream.mkdir()
            with patch.object(bench, "ROOT", str(upstream)):
                confirm.git("init", "-b", "target")
                confirm.git(*identity, "commit", "--allow-empty", "-m", "branch point")
                confirm.git("checkout", "-b", "feature")
                confirm.git(*identity, "commit", "--allow-empty", "-m", "PR head")
                head = confirm.git("rev-parse", "HEAD").strip()
                with self.assertRaises(SystemExit):
                    confirm.tested_base(head)
                confirm.git("checkout", "target")
                confirm.git(*identity, "commit", "--allow-empty", "-m", "unrelated optimization")
                base = confirm.git("rev-parse", "HEAD").strip()
                confirm.git(*identity, "merge", "feature", "-m", f"test merge\n\nparent {self.SHA}")
                confirm.git("clone", "--depth=1", "--no-local", upstream, checkout)

            results = {"time": [self.TIME], "memory": []}
            history = compare.measured_history({"id": base}, {"time": [dict(self.TIME, value=60)], "memory": []})
            with patch.object(bench, "ROOT", str(checkout)), \
                    patch("sys.argv", ["confirm", "--results", tmp, "--pr-head", head]), \
                    patch.object(compare, "load_results", return_value=results), \
                    patch.object(compare, "fetch_data", return_value=history), patch.object(confirm, "build_base") as build, \
                    patch.object(confirm, "measure_again", return_value=[]):
                with self.assertRaises(SystemExit):
                    confirm.tested_base(base)
                confirm.main()
                self.assertEqual(build.call_args.args[0], base)
                self.assertEqual(json.loads(Path(tmp, "pr-base.json").read_text()), {"sha": base})
                self.assertEqual(json.loads(Path(tmp, "confirm.json").read_text())["base"], base)

    def test_changed_sources_compile_once_on_the_base_even_with_no_initial_size_delta(self):
        apps = {"one": "one.mls", "two": "two.mls", "same": "same.mls"}
        with tempfile.TemporaryDirectory() as tmp, patch.object(bench, "ROOT", tmp), patch.object(bench, "APPS", apps):
            for path in (bench.PRELUDE, bench.RUNTIME):
                Path(tmp, path).parent.mkdir(parents=True)
                Path(tmp, path).touch()
            Path(tmp, "shared.mls").write_text('import "./external.mjs"')
            Path(tmp, "external.mjs").write_text("export const x = 1")
            Path(tmp, "shared.mjs").write_bytes(b"1234")
            results = bench.Results()
            for app, path in apps.items():
                Path(tmp, path).write_text('import "./shared.mls"' if app != "same" else "")
                Path(tmp, path).with_suffix(".mjs").write_bytes(b"1234")
                results.js_output(tmp, app, bench.closure([path], tmp))
            history = compare.measured_history({"id": self.SHA}, results.series())
            history["entries"]["Size"][0]["benches"] = [dict(b, extra="older") for b in results.size[:2]] + results.size[2:]
            bench.write(results, tmp, {})

            def emit(staged, cmd):
                self.assertEqual(cmd[:3], ["base-java", "compile", "1"])
                self.assertCountEqual(cmd[3:], ["one.mls", "two.mls", "shared.mls"])
                self.assertNotEqual(staged.root, tmp)
                self.assertEqual(Path(staged.root, "external.mjs").read_text(), "export const x = 1")
                for path in cmd[3:]:
                    Path(staged.root, path).with_suffix(".mjs").write_bytes(b"123")

            with patch("sys.argv", ["confirm", "--results", tmp, "--pr-base", self.SHA]), \
                    patch.object(compare, "fetch_data", return_value=history), \
                    patch.object(confirm, "build_base") as build, patch.object(confirm, "measure_again") as recheck, \
                    patch.object(bench.Checkout, "measure", autospec=True, side_effect=emit) as compile_once:
                build.return_value.java = ["base-java"]
                build.return_value.root = tmp
                confirm.main()
                build.assert_called_once()
                self.assertFalse(build.call_args.kwargs["scala_js"])
                compile_once.assert_called_once()
                recheck.assert_not_called()
            current = compare.load_results(tmp)
            self.assertEqual(compare.baseline(history, current)[0],
                             {bench.size_name(app): 4 if app == "same" else 6 for app in apps})
            self.assertEqual([b["value"] for b in current["size"]], [8, 8, 4])
            self.assertEqual(Path(tmp, "shared.mjs").read_bytes(), b"1234")
            self.assertFalse(Path(tmp, "confirm.json").exists())

    def test_a_rejected_module_cannot_hide_other_sizes_or_leave_partial_output(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(bench, "ROOT", tmp), \
                patch.object(bench, "APPS", {"good": "good.mls", "bad": "bad.mls"}):
            for path in ("good.mls", "bad.mls", bench.PRELUDE, bench.RUNTIME):
                Path(tmp, path).parent.mkdir(parents=True, exist_ok=True)
                Path(tmp, path).touch()

            def emit(checkout, cmd):
                for source in cmd[3:]:
                    output = Path(checkout.root, source).with_suffix(".mjs")
                    self.assertFalse(output.exists())
                    output.write_bytes(b"123")
                if "bad.mls" in cmd:
                    raise SystemExit("unsupported syntax")

            with patch.object(bench.Checkout, "java", ["java"]), \
                    patch.object(bench.Checkout, "measure", autospec=True, side_effect=emit) as compile_js:
                sizes = confirm.compile_sizes(bench.Checkout(tmp), {bench.size_name(app) for app in bench.APPS})
            self.assertEqual(compile_js.call_count, 3)
            self.assertEqual({name: b["value"] for name, b in sizes.items()}, {bench.size_name("good"): 3})

    def test_the_isolated_size_compilation_reads_what_the_base_compiler_supplies_itself(self):
        # The compiler reads the Prelude and the runtime even when no workload imports them. In its
        # worktree, where `refresh` measures time and memory, the base compiler finds its own unless
        # a staged workload imports them. It can reject the declarations of a later revision.
        apps = {"plain": "plain.mls", "importing": "importing.mls"}
        with tempfile.TemporaryDirectory() as head, tempfile.TemporaryDirectory() as base, \
                patch.object(bench, "ROOT", head), patch.object(bench, "APPS", apps):
            for root, revision in ((head, "head"), (base, "base")):
                for path in (bench.PRELUDE, bench.RUNTIME):
                    Path(root, path).parent.mkdir(parents=True)
                    Path(root, path).write_text(revision)
            Path(head, "plain.mls").touch()
            Path(head, "importing.mls").write_text(f'import "./{bench.RUNTIME}"')
            staged = []

            def emit(checkout, cmd):
                staged.append([Path(checkout.root, path).read_text() for path in (bench.PRELUDE, bench.RUNTIME)])
                for source in cmd[3:]:
                    Path(checkout.root, source).with_suffix(".mjs").write_bytes(b"123")

            with patch.object(bench.Checkout, "java", ["java"]), \
                    patch.object(bench.Checkout, "measure", autospec=True, side_effect=emit):
                for app in apps:
                    self.assertEqual(list(confirm.compile_sizes(bench.Checkout(base), {bench.size_name(app)})),
                                     [bench.size_name(app)])
            self.assertEqual(staged, [["base", "base"], ["base", "head"]])

    def test_unavailable_baseline_preserves_the_tested_commit_for_the_warning(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(confirm, "build_base", side_effect=SystemExit):
            with patch("sys.argv", ["confirm", "--results", tmp, "--pr-base", self.SHA]), \
                    patch.object(compare, "load_results", return_value={"time": [self.TIME], "memory": []}), \
                    patch.object(compare, "fetch_data", return_value=None), self.assertRaises(SystemExit):
                confirm.main()
            self.assertEqual(json.loads(Path(tmp, "pr-base.json").read_text()), {"sha": self.SHA})

    def test_incompatible_sources_drop_the_size_comparison_but_keep_timing_rechecks(self):
        name = bench.size_name("compiled")
        size = {"name": name, "unit": "B", "value": 100, "extra": "old"}
        results = {"time": [self.TIME], "memory": [], "size": [size]}
        history = compare.measured_history({"id": self.SHA}, results)
        head = dict(results, time=[dict(self.TIME, value=60)], size=[dict(size, value=200, extra="new")])
        with tempfile.TemporaryDirectory() as tmp, \
                patch("sys.argv", ["confirm", "--results", tmp, "--pr-base", self.SHA]), \
                patch.object(compare, "load_results", return_value=head), patch.object(compare, "fetch_data", return_value=history), \
                patch.object(confirm, "build_base") as build, patch.object(confirm, "compile_sizes", side_effect=SystemExit), \
                patch.object(confirm, "measure_again", return_value=[]) as recheck:
            confirm.main()
            build.assert_called_once()
            self.assertEqual(recheck.call_args.args[0], [self.TIME["name"]])
            self.assertIsNone(compare.baseline(history, head)[0][name])

    def test_pins_published_base_even_without_flags(self):
        results = {"time": [self.TIME], "memory": [self.MEMORY]}
        base, latest = {"id": self.SHA}, {"id": "b" * 40}
        data = {"entries": {"Time": [{"commit": base, "benches": results["time"]},
                                     {"commit": latest, "benches": [dict(self.TIME, value=38)]}],
                            "Memory": [{"commit": c, "benches": results["memory"]} for c in (base, latest)]}}
        with tempfile.TemporaryDirectory() as tmp, \
                patch("sys.argv", ["confirm", "--results", tmp, "--pr-base", self.SHA]), \
                patch.object(compare, "load_results", return_value=results), \
                patch.object(compare, "fetch_data", return_value=data), patch.object(confirm, "build_base") as build:
            confirm.main()
            build.assert_not_called()
            self.assertEqual(json.loads(Path(tmp, "pr-base.json").read_text()), {"sha": self.SHA})
            self.assertFalse(Path(tmp, "confirm.json").exists())

    def test_unpublished_base_is_measured_once_and_reused_for_confirmation(self):
        results = {"time": [dict(self.TIME, value=60)], "memory": [self.MEMORY]}
        measured = {b["name"]: b for b in (self.TIME, self.MEMORY)}
        with tempfile.TemporaryDirectory() as tmp, \
                patch("sys.argv", ["confirm", "--results", tmp, "--pr-base", self.SHA, "--base-dir", "base"]), \
                patch.object(compare, "load_results", return_value=results), \
                patch.object(compare, "fetch_data", return_value=None), patch.object(confirm, "build_base") as build, \
                patch.object(confirm, "refresh", return_value=measured) as measure, \
                patch.object(confirm, "measure_again", return_value=[]) as recheck:
            confirm.main()
            build.assert_called_once_with(self.SHA, "base", scala_js=True)
            measure.assert_called_once_with(build.return_value, confirm.selected_steps(measured, initial=True))
            self.assertEqual(recheck.call_args.args[0], [self.TIME["name"]])
            self.assertIs(recheck.call_args.args[2]["base"], build.return_value)
            record = json.loads(Path(tmp, "pr-base.json").read_text())
            self.assertEqual(record["sha"], self.SHA)
            self.assertEqual(record["results"]["time"][0]["value"], self.TIME["value"])
            self.assertEqual(json.loads(Path(tmp, "confirm.json").read_text())["base"], self.SHA)

    def test_unpublished_base_values_take_the_fingerprints_of_the_inputs_they_were_measured_on(self):
        tag = "sha256:" + "b" * 64
        results = {"time": [dict(self.TIME, value=60, extra=tag + " timing")], "memory": [dict(self.MEMORY, extra=tag)]}
        # A step run by `refresh` describes its samples. Only a whole run of the suite adds fingerprints.
        measured = {b["name"]: b for b in (dict(self.TIME, extra="timing"), self.MEMORY)}
        with tempfile.TemporaryDirectory() as tmp, \
                patch("sys.argv", ["confirm", "--results", tmp, "--pr-base", self.SHA]), \
                patch.object(compare, "load_results", return_value=results), \
                patch.object(compare, "fetch_data", return_value=None), patch.object(confirm, "build_base"), \
                patch.object(confirm, "refresh", return_value=measured), \
                patch.object(confirm, "measure_again", return_value=[]) as recheck:
            confirm.main()
            self.assertEqual(recheck.call_args.args[0], [self.TIME["name"]])
            record = json.loads(Path(tmp, "pr-base.json").read_text())
            history = compare.measured_history({"id": self.SHA}, record["results"])
            self.assertEqual(compare.baseline(history, results)[0],
                             {self.TIME["name"]: self.TIME["value"], self.MEMORY["name"]: self.MEMORY["value"]})

    def test_a_recheck_links_the_js_bundle_that_the_refresh_left_out(self):
        old, new = "sha256:" + "a" * 64, "sha256:" + "b" * 64
        cold = {"name": "parsing / compile / JVM cold", "unit": "ms", "value": 100, "extra": new}
        js = {"name": "parsing / compile / JS warm", "unit": "ms", "value": 100, "extra": old}
        results = {"time": [cold, dict(js, value=150)], "memory": []}
        published = {"commit": {"id": self.SHA}, "benches": [dict(cold, extra=old), js]}
        data = {"entries": {"Time": [published], "Memory": [dict(published, benches=[])]}}
        with tempfile.TemporaryDirectory() as tmp, \
                patch("sys.argv", ["confirm", "--results", tmp, "--pr-base", self.SHA]), \
                patch.object(compare, "load_results", return_value=results), \
                patch.object(compare, "fetch_data", return_value=data), patch.object(confirm, "build_base") as build, \
                patch.object(confirm, "refresh", return_value={cold["name"]: cold}), \
                patch.object(bench, "build") as link, patch.object(confirm, "measure_again", return_value=[]) as recheck:
            confirm.main()
            # The base worktree keeps its build directories between jobs. A bundle found there
            # can come from the base of an earlier job.
            self.assertFalse(build.call_args.kwargs["scala_js"])
            link.assert_called_once_with(build.return_value.root, scala_js=True)
            self.assertEqual(recheck.call_args.args[0], [js["name"]])
            self.assertIs(recheck.call_args.args[2]["base"], build.return_value)

    def test_refreshes_only_changed_runtime_and_keeps_matching_published_metrics(self):
        old, new = "sha256:" + "a" * 64, "sha256:" + "b" * 64
        run = dict(self.TIME, extra=new + " times", value=22.4)
        warm = {"name": "compiled / patterns / compile / JVM warm (40 warm-ups)", "unit": "ms",
                "value": 42, "extra": old}
        results = {"time": [run, warm], "memory": [dict(self.MEMORY, extra=old)]}
        for partial in (False, True):
            def entry(benches):
                return {"commit": {"id": self.SHA}, "benches": benches}

            data = {"entries": {"Time": [entry([dict(run, value=103.3, extra=old), warm])],
                                "Memory": [] if partial else [entry(results["memory"])]}}
            with self.subTest(partial=partial), tempfile.TemporaryDirectory() as tmp, \
                    patch("sys.argv", ["confirm", "--results", tmp, "--pr-base", self.SHA]), \
                    patch.object(compare, "fetch_data", return_value=data), patch.object(confirm, "build_base") as build, \
                    patch.object(confirm, "refresh", return_value={run["name"]: dict(run, value=29.0)}) as refresh, \
                    patch.object(confirm, "measure_again", return_value=[]) as recheck:
                for kind, series in results.items():
                    Path(tmp, kind + ".json").write_text(json.dumps(series))
                confirm.main()
                expected = [run["name"]] + ([self.MEMORY["name"]] if partial else [])
                refresh.assert_called_once_with(build.return_value, confirm.selected_steps(expected, initial=True))
                self.assertEqual(build.call_args.kwargs["scala_js"], partial)
                self.assertEqual(recheck.call_args.args[0], [run["name"]])
                self.assertAlmostEqual(recheck.call_args.args[1][run["name"]][0], 22.4 / 29 - 1)
                baseline, _ = compare.baseline(compare.history_at(data, self.SHA), compare.load_results(tmp))
                self.assertEqual(baseline[run["name"]], 29.0)
                self.assertEqual(baseline[warm["name"]], 42)
                self.assertEqual(baseline[self.MEMORY["name"]], None if partial else 344)

    def test_changed_application_uses_current_imports_and_shares_the_compilation_with_size_and_run(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(bench, "ROOT", tmp), \
                patch.object(bench, "APPS", {"app": "driver.mls", "other": "other.mls"}):
            Path(tmp, "driver.mls").write_text('import "./new.mls"')
            Path(tmp, "new.mls").write_text("new inputs")
            Path(tmp, "other.mls").write_text("unrelated")
            checkout = bench.Checkout(Path(tmp, "base"))
            Path(checkout.root).mkdir()
            Path(checkout.root, "driver.mls").write_text("old inputs")
            names = ["app / compile / JVM warm (40 warm-ups)", "app / compile / JVM allocated (40 warm-ups)",
                     "app / run / JS", bench.size_name("app")]
            plan = confirm.selected_steps(names, initial=True)

            def measure(cmd):
                if cmd[0] == "java":
                    self.assertEqual(cmd[3:], ["driver.mls", "new.mls"])
                    self.assertEqual(Path(checkout.root, "new.mls").read_text(), "new inputs")
                    for path in cmd[3:]:
                        Path(checkout.root, path).with_suffix(".mjs").write_bytes(b"123")
                    return 1, 1, {"times_ms": [1] * 50, "allocated_bytes": [bench.MB] * 50}
                self.assertEqual(cmd[0], "node")
                return 1, 1, {"times_ms": [2]}

            with patch.object(bench.Checkout, "java", ["java"]), \
                    patch.object(checkout, "measure", side_effect=measure) as run:
                measured = confirm.refresh(checkout, plan)
            self.assertFalse(Path(checkout.root, "other.mls").exists())
            self.assertEqual([measured[name]["value"] for name in names], [1, 1, 2, 6])
            n = bench.iterations(False)
            self.assertEqual(run.call_count, n["jvm_warm_procs"] + n["run_procs"])

    def test_failed_workload_does_not_discard_other_steps_or_run_partial_output(self):
        names = [patterns.run_name(mode, patterns.SHARED) for mode in patterns.MODES]
        names.append(patterns.run_name("compiled", patterns.LARGE))
        warm = [f"finger-tree-stress / compile / JVM {kind} (40 warm-ups)" for kind in ("warm", "allocated")]
        plan = confirm.selected_steps(names + warm, initial=True)
        steps = []

        def run_step(checkout, results, step, app, n):
            self.assertEqual(n, bench.iterations(False))
            steps.append((step, app))

        def compile_for_run(checkout, mode):
            if mode == "ordinary":
                raise SystemExit("unsupported input")

        with patch.object(bench, "stage_inputs"), patch.object(bench.Results, "js_output"), \
                patch.object(bench, "run_step", side_effect=run_step), \
                patch.object(confirm, "compile_for_run", side_effect=compile_for_run) as compile_run:
            confirm.refresh(bench.Checkout(), plan)
        self.assertEqual(compile_run.call_count, len(patterns.MODES))
        self.assertEqual(steps.count((bench.jvm_warm, "finger-tree-stress")), 1)
        self.assertNotIn((bench.run_patterns, "ordinary"), steps)
        self.assertIn((bench.run_large_patterns, "compiled"), steps)

    def test_pattern_runs_compile_the_runtime_unless_an_application_emitted_it(self):
        names = ["compiled / patterns / compile / JVM warm (40 warm-ups)",
                 patterns.run_name("compiled", patterns.SHARED), patterns.run_name("compiled", patterns.LARGE)]
        app = "parsing / compile / JVM warm (40 warm-ups)"
        runs = [bench.run_patterns, bench.run_large_patterns]
        # The JVM step of a pattern mode emits only its four modules. The base worktree can
        # hold a `Runtime.mjs` that an earlier job compiled from other sources.
        for first, expected in (([], [bench.jvm_warm, ["java", "compile", "1", "Runtime.mls"], *runs]),
                                ([app], [bench.jvm_warm, bench.jvm_warm, *runs])):
            events = []
            with self.subTest(first=first), patch.object(bench, "stage_inputs"), \
                    patch.object(bench.Results, "js_output"), \
                    patch.object(bench, "run_step", side_effect=lambda c, r, step, mode, n: events.append(step)), \
                    patch.object(bench, "closure", return_value=["Runtime.mls"]), \
                    patch.object(bench.Checkout, "java", ["java"]), \
                    patch.object(bench.Checkout, "measure", autospec=True,
                                 side_effect=lambda c, cmd: events.append(cmd)):
                confirm.refresh(bench.Checkout(), confirm.selected_steps(first + names, initial=True))
            self.assertEqual(events, expected)


class PushRecheckTests(unittest.TestCase):
    HEAD = "a" * 40

    def test_unchanged_sources_alert_directly_without_building_either_revision(self):
        old = {"name": bench.size_name("parsing"), "unit": "B", "value": 100, "extra": "inputs"}
        results = {"time": [], "memory": [], "size": [dict(old, value=111)]}
        base = compare.measured_history({"id": "b" * 40}, dict(results, size=[old]))
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, PR_CONFIRMATIONS="[]"), \
                patch("sys.argv", ["confirm", "--results", tmp, "--regressions-only"]), \
                patch.object(compare, "load_results", return_value=results), \
                patch.object(compare, "fetch_data", return_value=base), \
                patch.object(confirm, "git", return_value=self.HEAD), patch.object(confirm, "build_base") as build, \
                patch.object(confirm, "measure_again") as recheck:
            confirm.main()
            build.assert_not_called()
            recheck.assert_not_called()
            self.assertEqual(json.loads(Path(tmp, "confirm.json").read_text())["metrics"],
                             [{"name": old["name"], "unit": "B", "base": [100], "head": [111]}])

    def run_push(self, data):
        # The measurement is 20% slower than the published value, so it is flagged as a regression.
        results = {"time": [{"name": "t", "unit": "ms", "value": 120}], "memory": []}
        with tempfile.TemporaryDirectory() as tmp, \
                patch("sys.argv", ["confirm", "--results", tmp, "--regressions-only"]), \
                patch.object(compare, "load_results", return_value=results), \
                patch.object(compare, "fetch_data", return_value=data), \
                patch.object(confirm, "git", return_value=self.HEAD + "\n"), \
                patch.object(confirm, "checkout_base") as checkout:
            confirm.main()
            checkout.assert_not_called()
            self.assertFalse(Path(tmp, "confirm.json").exists())

    def test_a_push_without_a_published_baseline_fails(self):
        with self.assertRaises(SystemExit):
            self.run_push(None)

    def test_a_rerun_after_publication_never_compares_the_commit_with_itself(self):
        entry = {"commit": {"id": self.HEAD}, "benches": [{"name": "t", "value": 100}]}
        self.run_push({"entries": {"Time": [entry], "Memory": [entry]}})
