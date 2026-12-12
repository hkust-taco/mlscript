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
