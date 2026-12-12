import unittest
from unittest.mock import patch

import bench
import confirm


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
        with patch.object(bench, "run_step", side_effect=run_step):
            samples = confirm.measure_again(names, {"base": "base", "head": "head"}, 3, bench.iterations(True))
        self.assertEqual(calls, [("base", "jvm_warm", "nofib"), ("head", "jvm_warm", "nofib"),
                                 ("head", "jvm_warm", "nofib"), ("base", "jvm_warm", "nofib"),
                                 ("base", "jvm_warm", "nofib"), ("head", "jvm_warm", "nofib")])
        self.assertEqual(samples["base"], {name: [1.0] * 3 for name in names})
        self.assertEqual(samples["head"], {name: [2.0] * 3 for name in names})


class FlaggedTests(unittest.TestCase):
    def test_flags_only_changes_beyond_the_recent_range(self):
        def entry(commit, t, m):
            return {"commit": {"id": commit}, "benches": [{"name": "t", "value": t}, {"name": "m", "value": m}]}

        history = [entry("a", 100, 100), entry("b", 100, 120), entry("c", 100, 100)]
        data = {"entries": {"Time": history, "Memory": history}}
        results = {"time": [{"name": "t", "unit": "ms", "value": 110}], "memory": [{"name": "m", "unit": "MB", "value": 115}]}
        names, commit, _ = confirm.flagged_metrics(results, data)
        self.assertEqual((names, commit["id"]), (["t"], "c"))


class CompleteMetricsTests(unittest.TestCase):
    def test_drops_metrics_missing_a_round(self):
        samples = {"base": {"a": [1, 1], "b": [1]}, "head": {"a": [2, 2], "b": [2, 2]}}
        self.assertEqual(confirm.complete_metrics(["a", "b"], {"a": "ms", "b": "ms"}, samples, 2),
                         [{"name": "a", "unit": "ms", "base": [1, 1], "head": [2, 2]}])
