import io
import json
import unittest
from unittest.mock import patch

import compare


class BaselineTests(unittest.TestCase):
    def test_size_must_come_from_the_tested_commit_and_can_be_absent_in_older_history(self):
        name = "parsing / JS output size"
        old = {"commit": {"id": "old"}, "benches": []}
        new = {"commit": {"id": "new"}, "benches": []}
        data = {"entries": {"Time": [old, new], "Memory": [old, new],
                            "Size": [dict(new, benches=[{"name": name, "value": 100}])]}}
        results = {"size": [{"name": name, "value": 120}]}
        self.assertEqual(compare.baseline(data, results)[0], {name: 100})
        self.assertEqual(compare.baseline(compare.history_at(data, "old"), results), ({name: None}, old["commit"]))
        data["entries"]["Size"][0]["commit"] = old["commit"]
        self.assertEqual(compare.baseline(data, results), ({name: None}, new["commit"]))

    def test_size_comparisons_require_matching_inputs_or_a_fresh_count_for_the_exact_base(self):
        name = "parsing / JS output size"
        base = {"commit": {"id": "base"}, "benches": [{"name": name, "value": 100, "extra": "old parent:50"}]}
        for extra, expected in [("old", 100), ("new", None), ("new other:101", None),
                                ("new base:102", 102), ("new base:-1", None)]:
            with self.subTest(extra=extra):
                self.assertEqual(compare.matching_values(base, [{"name": name, "extra": extra}]), {name: expected})

    def test_a_value_measured_for_this_run_takes_precedence_over_a_later_publication_of_the_base(self):
        tag = "sha256:" + "a" * 64
        published = {"commit": {"id": "base"}, "benches": [{"name": "run", "unit": "ms", "value": 100, "extra": tag}]}
        current = {"name": "run", "unit": "ms", "value": 120, "extra": tag + " base:90.5 description"}
        # The worker chose its rechecks against 90.5 while the series of the base was missing.
        self.assertEqual(compare.matching_values(published, [current]), {"run": 90.5})
        self.assertEqual(compare.matching_values(published, [dict(current, extra=tag + " description")]), {"run": 100})

    def test_partial_publish_uses_last_complete_commit(self):
        def entry(commit, name, value):
            return {"commit": {"id": commit}, "benches": [{"name": name, "value": value}]}

        entries = {"Time": [entry("a", "latency", 8), entry("b", "latency", 4)],
                   "Memory": [entry("a", "rss", 20)]}
        data = ("window.BENCHMARK_DATA = " + json.dumps({"entries": entries}) + ";").encode()
        with patch("urllib.request.urlopen", return_value=io.BytesIO(data)):
            results = {"time": entries["Time"][0]["benches"], "memory": entries["Memory"][0]["benches"]}
            self.assertEqual(compare.baseline(compare.fetch_data(), results), ({"latency": 8, "rss": 20}, {"id": "a"}))


class NoiseTests(unittest.TestCase):
    def test_output_size_flags_ignore_noise_and_never_schedule_rechecks(self):
        name = "compiled / patterns / JS output size"
        for value, flagged in ((89, True), (90, False), (106, False), (110, False), (111, True)):
            self.assertEqual(compare.significant(name, value, 100, None), flagged)
            self.assertEqual(compare.significant(name, value, 100, (85, 112)), flagged)
            self.assertFalse(compare.confirmable(name, value - 100))
        self.assertTrue(compare.significant("parsing / compile / JVM cold", 106, 100, None))

    def test_ranges_cover_the_window_up_to_the_baseline(self):
        def entry(commit, value):
            return {"commit": {"id": commit}, "benches": [{"name": "t", "value": value}]}

        series = [entry(str(i), i) for i in range(30)]
        data = {"entries": {"Time": series, "Memory": [], "Size": [entry("25", 1000)]}}
        results = {"time": [{"name": "t"}], "memory": []}
        self.assertEqual(compare.noise_ranges(data, {"id": "25"}, results), {"t": (6, 25)})
        self.assertEqual(compare.noise_ranges(data, {"id": "missing"}, results), {})

    def test_only_current_inputs_contribute_to_ranges_and_flags(self):
        def point(sha, value, tag, unit="us"):
            return {"commit": {"id": sha}, "benches": [{"name": "run", "unit": unit, "value": value, "extra": tag}]}

        a, b = "sha256:" + "a" * 64, "sha256:" + "b" * 64
        base = "c" * 40
        history = [point("legacy", 800, "old description"), point("different", 900, b),
                   point("wrong-unit", 500, a, "ms"), point("match", 24, a + " description"),
                   point(base, 103.3, b), point("future", 400, a)]
        data = {"entries": {"Time": history, "Memory": [{"commit": {"id": base}, "benches": []}]}}
        results = {"time": point("pr", 22.4, a + " " + base + ":29.0 run")["benches"], "memory": []}
        values, commit = compare.baseline(data, results)
        self.assertEqual(values, {"run": 29.0})
        ranges = compare.noise_ranges(data, commit, results)
        self.assertEqual(ranges, {"run": (24, 24)})
        [(_, old, change, flagged)] = compare.changes(results, values, ranges)
        self.assertEqual(old, 29.0)
        self.assertAlmostEqual(change, 22.4 / 29 - 1)
        self.assertTrue(flagged)
        for extra in [a, a + " other:103", a + " " + base + ":NaN"]:
            results["time"][0]["extra"] = extra
            values, _ = compare.baseline(data, results)
            self.assertIsNone(values["run"])
            self.assertIsNone(compare.geomean_changes(results, values)["time"])

    def test_significance(self):
        self.assertTrue(compare.significant("t", 110, 100, None))
        self.assertFalse(compare.significant("t", 104, 100, None))
        self.assertFalse(compare.significant("t", 110, 100, (95, 112)))
        self.assertTrue(compare.significant("t", 90, 100, (95, 112)))
        self.assertFalse(compare.significant("nofib / run / peak RSS", 143, 100, None))

    def test_remeasured_requires_separated_samples(self):
        change, confirmed = compare.remeasured({"base": [100, 100], "head": [110, 111]}, 0.10)
        self.assertAlmostEqual(change, 0.105)
        self.assertTrue(confirmed)
        self.assertFalse(compare.remeasured({"base": [100, 112], "head": [110, 111]}, 0.10)[1])
        self.assertFalse(compare.remeasured({"base": [100], "head": [102]}, 0.10)[1])

    def test_exactly_five_percent_is_within_the_threshold(self):
        for old, new in [(100, 105), (100, 95), (1.4, 1.47)]:
            self.assertFalse(compare.significant("t", new, old, None))
            self.assertFalse(compare.remeasured({"base": [old], "head": [new]}, new - old)[1])
