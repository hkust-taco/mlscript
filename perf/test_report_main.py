import json
import os
import unittest
from unittest.mock import patch

import compare
import confirm
import pr_page
import report_main


BASE = "a" * 40
HEAD = "b" * 40
PR_HEAD = "c" * 40
REPO = "example/mlscript"
PATH = "/repos/" + REPO


def result():
    return {"base": BASE, "rounds": 4, "metrics": [
        {"name": "parsing / run / JS", "unit": "ms", "base": [162, 162, 164, 164], "head": [198] * 4},
    ]}


def pull(author):
    return {"number": 693, "base": {"ref": "hkmc2"}, "merge_commit_sha": HEAD,
            "head": {"sha": PR_HEAD},
            "merged_at": "today", "user": {"login": author, "type": "User"}}


def pr_comment(sha, confirmation):
    commit = {"id": sha, "url": f"https://github.com/{REPO}/pull/693/commits/{sha}"}
    values = {"parsing / run / JS": 120, "speedup": 80, "noise": 110, "unchecked": 110}
    results = {"time": [{"name": k, "unit": "ms", "value": v} for k, v in values.items()], "memory": []}
    body = pr_page.comment(results, dict.fromkeys(values, 100), {"id": BASE, "url": "base"}, {},
                           confirmation, commit, "page", "run")
    return {"body": body, "user": {"login": "github-actions[bot]"}}


class MainReportTests(unittest.TestCase):
    def test_rechecks_only_regressions_before_limiting_the_number_of_metrics(self):
        known = {str(i) for i in range(confirm.MAX_METRICS)}
        names = [*known, "speedup", "new"]
        old = {"commit": {"id": BASE}, "benches": [{"name": k, "value": 100} for k in names]}
        data = {"entries": {"Time": [old], "Memory": [old]}}
        results = {"time": [{"name": k, "unit": "ms", "value": {"speedup": 50, "new": 110}.get(k, 120)}
                            for k in names], "memory": []}
        flags, _, _ = confirm.flagged_metrics(results, data, regressions_only=True, confirmed=known)
        self.assertEqual(flags, {"new": 0.1})
        flags, _, _ = confirm.flagged_metrics(results, data, regressions_only=True, confirmed=set())
        self.assertEqual(set(flags), known)
        flags, _, _ = confirm.flagged_metrics(results, data, regressions_only=False, confirmed=set())
        self.assertIn("speedup", flags)

    def test_only_confirmed_slowdowns_on_the_final_pr_commit_count(self):
        report = result()
        report["metrics"] += [
            {"name": "speedup", "unit": "ms", "base": [100] * 4, "head": [80] * 4},
            {"name": "noise", "unit": "ms", "base": [100, 101], "head": [101, 120], "stopped_early": True}]
        final = pr_comment(PR_HEAD, report)
        ignored = [pr_comment(PR_HEAD[:8] + "d" * 32, report), pr_comment(HEAD, report),
                   dict(final, user={"login": "contributor"}), pr_comment(PR_HEAD, None)]
        for comments, expected in [(ignored, set()), (ignored + [final], {"parsing / run / JS"})]:
            with patch.object(pr_page, "api", side_effect=[[pull("a")], comments]):
                self.assertEqual(report_main.pr_confirmations(REPO, HEAD), expected)

    def test_no_baseline_checkout_when_all_regressions_were_confirmed(self):
        with patch.object(pr_page, "api", side_effect=[[pull("a")], [pr_comment(PR_HEAD, result())]]):
            known = report_main.pr_confirmations(REPO, HEAD)
        metric = {"name": "parsing / run / JS", "unit": "ms", "value": 100}
        old = {"commit": {"id": BASE}, "benches": [metric]}
        data = {"entries": {"Time": [old], "Memory": [old]}}
        results = {"time": [dict(metric, value=120)], "memory": []}
        with patch.dict(os.environ, PR_CONFIRMATIONS=json.dumps(sorted(known))), \
                patch("sys.argv", ["confirm", "--results", "results", "--regressions-only"]), \
                patch.object(compare, "load_results", return_value=results), \
                patch.object(compare, "fetch_data", return_value=data), patch.object(confirm, "git", return_value=HEAD), \
                patch.object(confirm, "checkout_base", side_effect=AssertionError("unexpected checkout")):
            confirm.main()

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

    def send(self, pulls, previous, status, *extra_metrics):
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
            report = result()
            report["metrics"].extend(extra_metrics)
            report_main.report_push(pr_page.validate_confirmation(report), REPO, HEAD, 1)
        return posts

    def test_late_pr_report_suppresses_only_previously_confirmed_rows(self):
        previous = [pr_comment(PR_HEAD, result())]
        self.assertEqual(self.send([pull("a")], previous, "ahead"), [])
        extra = dict(result()["metrics"][0], name="nofib / run / JS")
        (_, payload), = self.send([pull("a")], previous, "ahead", extra)
        self.assertNotIn("parsing / run / JS", payload["body"])
        self.assertIn("nofib / run / JS", payload["body"])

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
            with patch.object(pr_page, "api", side_effect=[pulls]):
                self.assertEqual(report_main.pr_confirmations(REPO, HEAD), set())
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
