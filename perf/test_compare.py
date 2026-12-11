import io
import json
import os
import unittest
from unittest.mock import mock_open, patch

import compare


class BaselineTests(unittest.TestCase):
    def test_partial_publish_uses_last_complete_commit(self):
        def entry(commit, name, value):
            return {"commit": {"id": commit}, "benches": [{"name": name, "value": value}]}

        entries = {"Time": [entry("a", "latency", 8), entry("b", "latency", 4)],
                   "Memory": [entry("a", "rss", 20)]}
        data = ("window.BENCHMARK_DATA = " + json.dumps({"entries": entries}) + ";").encode()
        with patch("urllib.request.urlopen", return_value=io.BytesIO(data)):
            self.assertEqual(compare.baseline(), ({"latency": 8, "rss": 20}, {"id": "a"}))


class CommentTests(unittest.TestCase):
    def test_update_only_the_actions_performance_report(self):
        report = compare.MARKER + "\n### Performance"
        comments = [
            {"id": 0, "user": None, "body": report},
            {"id": 1, "user": {"login": "contributor"}, "body": report},
            {"id": 2, "user": {"login": "github-actions[bot]"}, "body": "Quoted:\n" + report},
            {"id": 3, "user": {"login": "github-actions[bot]"}, "body": report},
        ]
        with patch.dict(os.environ, GITHUB_REPOSITORY="example/repo"), \
                patch("builtins.open", mock_open(read_data=report)), \
                patch.object(compare, "api", side_effect=[comments, {}]) as api:
            compare.post("42", "comparison.md")
        api.assert_called_with("PATCH", "/repos/example/repo/issues/comments/3", {"body": report})
