import io
import json
import unittest
from unittest.mock import patch

import compare


class BaselineTests(unittest.TestCase):
    def test_partial_publish_uses_last_complete_commit(self):
        def entry(commit, name, value):
            return {"commit": {"id": commit}, "benches": [{"name": name, "value": value}]}

        entries = {"Time": [entry("a", "latency", 8), entry("b", "latency", 4)],
                   "Memory": [entry("a", "rss", 20)]}
        data = ("window.BENCHMARK_DATA = " + json.dumps({"entries": entries}) + ";").encode()
        with patch("urllib.request.urlopen", return_value=io.BytesIO(data)):
            self.assertEqual(compare.baseline(compare.fetch_data()), ({"latency": 8, "rss": 20}, {"id": "a"}))


class NoiseTests(unittest.TestCase):
    def test_ranges_cover_the_window_up_to_the_baseline(self):
        def entry(commit, value):
            return {"commit": {"id": commit}, "benches": [{"name": "t", "value": value}]}

        series = [entry(str(i), i) for i in range(30)]
        data = {"entries": {"Time": series, "Memory": []}}
        self.assertEqual(compare.noise_ranges(data, {"id": "25"}), {"t": (6, 25)})
        self.assertEqual(compare.noise_ranges(data, {"id": "missing"}), {})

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
