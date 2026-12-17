import unittest
from unittest.mock import patch

import confirm
import pr_page
import report_main


BASE = "a" * 40
HEAD = "b" * 40
REPO = "example/mlscript"
PATH = "/repos/" + REPO


def result():
    return {"base": BASE, "rounds": 4, "metrics": [
        {"name": "parsing / run / JS", "unit": "ms", "base": [162, 162, 164, 164], "head": [198] * 4},
    ]}


def pull(author):
    return {"number": 693, "base": {"ref": "hkmc2"}, "merge_commit_sha": HEAD,
            "merged_at": "today", "user": {"login": author, "type": "User"}}


class MainReportTests(unittest.TestCase):
    def test_rechecks_only_regressions_before_limiting_the_number_of_metrics(self):
        names = [str(i) for i in range(confirm.MAX_METRICS)] + ["parsing / run / JS"]
        old = {"commit": {"id": BASE}, "benches": [{"name": k, "value": 100} for k in names]}
        data = {"entries": {"Time": [old], "Memory": [old]}}
        results = {"time": [{"name": k, "unit": "ms", "value": 110 if k == names[-1] else 50}
                            for k in names], "memory": []}
        flags, _, _ = confirm.flagged_metrics(results, data, regressions_only=True)
        self.assertEqual(flags, {names[-1]: 0.1})
        self.assertEqual(set(confirm.flagged_metrics(results, data)[0]), set(names[:-1]))

    def test_no_notification_for_inconclusive_results_or_speedups(self):
        with patch.object(pr_page, "api") as api:
            report_main.report_push(None, REPO, HEAD, 1)
            for metric in [dict(head=[165] * 4), dict(head=[130] * 4), dict(head=[164, 198, 198, 198]),
                           dict(stopped_early=True, base=[160, 161], head=[190, 191]),
                           dict(name="parsing / compile / JVM warm"), dict(name="nofib / run / peak RSS")]:
                report = result()
                report["metrics"][0].update(metric)
                report_main.report_push(report, REPO, HEAD, 1)
            api.assert_not_called()

    def send(self, pulls, previous, status):
        posts = []

        def api(path, *, post=None):
            if post is not None:
                posts.append((path, post))
                return {"html_url": "report"}
            if path.startswith(f"{PATH}/compare/{BASE}...{HEAD}?"):
                return {"status": status}
            if path.startswith(f"{PATH}/commits/{HEAD}/pulls?"):
                return pulls
            self.assertTrue(path.startswith(f"{PATH}/issues"))
            return previous

        with patch.object(pr_page, "api", side_effect=api), patch("builtins.print"):
            report_main.report_push(pr_page.validate_confirmation(result()), REPO, HEAD, 1)
        return posts

    def test_reports_one_table_on_the_merged_pr(self):
        for author in ("LPTK", "contributor"):
            (target, payload), = self.send([pull(author)], [], "ahead")
            self.assertEqual(target, PATH + "/issues/693/comments")
            self.assertNotIn("title", payload)
            self.assertEqual(payload["body"].count("@LPTK"), 1)
            self.assertIn("@" + author, payload["body"])
            self.assertIn("| parsing / run / JS | 163.00 ms | 198.00 ms | +21.5% |", payload["body"])

    def test_issue_when_no_unique_merge_matches(self):
        for pulls in ([], [dict(pull("a"), merge_commit_sha=BASE)], [pull("a"), pull("b")]):
            (target, payload), = self.send(pulls, [], "ahead")
            self.assertEqual(target, PATH + "/issues")
            self.assertIn(HEAD[:8], payload["title"])
            self.assertIn("@LPTK", payload["body"])

    def test_skips_retries_and_reversed_comparisons(self):
        for pulls in ([], [pull("contributor")]):
            (_, payload), = self.send(pulls, [], "ahead")
            previous = [{"body": payload["body"], "user": {"login": "github-actions[bot]"}, "html_url": "url"}]
            self.assertEqual(self.send(pulls, previous, "ahead"), [])
            self.assertEqual(self.send(pulls, [], "behind"), [])
