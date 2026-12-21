import json
import os
import unittest
from unittest.mock import patch
import urllib.parse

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


def commit(sha, *parents, message="Change"):
    return {"sha": sha, "parents": [{"sha": p} for p in parents], "commit": {"message": message}}


def linear_history(count):
    shas = [f"{i:040x}" for i in range(1, count)] + [HEAD]
    return [commit(sha, parent) for sha, parent in zip(shas, [BASE] + shas[:-1])]


def pull(author):
    return {"number": 693, "base": {"ref": "hkmc2"}, "merge_commit_sha": HEAD,
            "head": {"sha": PR_HEAD},
            "merged_at": "today", "user": {"login": author, "type": "User"}}


def pr_comment(sha, confirmation):
    commit = {"id": sha, "url": f"https://github.com/{REPO}/pull/693/commits/{sha}"}
    values = {"parsing / run / JS": 120, "speedup": 80, "noise": 110, "unchecked": 110, "incidental": 102}
    results = {"time": [{"name": k, "unit": "ms", "value": v} for k, v in values.items()], "memory": []}
    body = pr_page.comment(results, dict.fromkeys(values, 100), {"id": BASE, "url": "base"}, {},
                           confirmation, commit, "page", "run", "")
    return {"body": body, "user": {"login": "github-actions[bot]"}}


class MainReportTests(unittest.TestCase):
    def test_size_regressions_use_the_higher_threshold_on_push(self):
        name = "nofib / JS output size"
        metric = {"name": name, "unit": "B", "base": [1000], "head": [1100]}
        report = {"base": BASE, "rounds": 4, "metrics": [metric]}
        for value in (890, 1100):
            metric["head"] = [value]
            self.assertFalse(report_main.regressions(pr_page.validate_confirmation(report)))
        metric["head"] = [1101]
        self.assertEqual(report_main.regressions(pr_page.validate_confirmation(report))[name],
                         f"| {name} | 1,000 B | 1,101 B | +10.1% |")
        metric["head"] = [1101.5]
        with self.assertRaises(ValueError):
            pr_page.validate_confirmation(report)

    def test_size_alert_on_the_final_pr_commit_suppresses_only_the_increase(self):
        names = ["nofib / JS output size", "parsing / JS output size"]
        commit = {"id": PR_HEAD, "url": f"https://github.com/{REPO}/pull/693/commits/{PR_HEAD}"}
        sizes = [{"name": name, "unit": "B", "value": v} for name, v in zip(names, (125, 75))]
        body = pr_page.comment({"time": [], "memory": [], "size": sizes}, dict.fromkeys(names, 100),
                               {"id": BASE, "url": "base"}, {}, None, commit, "page", "run", "")
        self.assertEqual(pr_page.confirmed_regressions(REPO, pull("a"), body), {names[0]})

    def test_size_only_push_never_claims_to_have_run_pairs(self):
        metric = {"name": "nofib / JS output size", "unit": "B", "base": [100], "head": [120]}
        previous = [pr_comment(PR_HEAD, result())]
        (_, payload), = self.send([pull("a")], previous, "ahead", metric)
        self.assertIn("one byte count per revision", payload["body"])
        self.assertNotIn("pairs", payload["body"])

    def test_incidental_slowdown_is_reported_once(self):
        report = result()
        report["metrics"].append({"name": "incidental", "unit": "ms", "base": [100] * 4, "head": [107] * 4})
        with patch.object(pr_page, "api", side_effect=[[pull("a")], [pr_comment(PR_HEAD, report)]]):
            self.assertEqual(report_main.pr_confirmations(REPO, HEAD), {"parsing / run / JS", "incidental"})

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

    def send(self, pulls, previous, status, *extra_metrics, history=(commit(HEAD, BASE),), timeout_page=None):
        """Report on HEAD the regressions of `result()` and `extra_metrics`, where `history` lists
        the commits of BASE...HEAD in chronological order. A timeout can interrupt one comparison page."""
        posts = []
        self.pages = []

        def api(path, *, post=None):
            if post is not None:
                posts.append((path, post))
                return {"html_url": "report"}
            if path.startswith(f"{PATH}/compare/{BASE}...{HEAD}?"):
                query = urllib.parse.parse_qs(path.split("?", 1)[1])
                page, size = int(query["page"][0]), int(query["per_page"][0])
                self.pages.append(page)
                if page == timeout_page:
                    raise TimeoutError("comparison request timed out")
                return {"status": status, "total_commits": len(history),
                        "commits": list(history[(page - 1) * size:page * size])}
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
            self.assertIn(f"[`{BASE[:8]}…{HEAD[:8]}`](https://github.com/{REPO}/compare/{BASE}...{HEAD}), "
                          "contains no other change.", payload["body"])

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

    def test_lists_the_commits_of_hkmc2_that_were_measured_together(self):
        # HEAD merges a PR commit into an earlier direct push. hkmc2 received only the
        # direct push and the merge; the PR's commit stays out of the list.
        direct, branch = "1" * 40, "2" * 40
        history = (commit(branch, BASE), commit(direct, BASE, message="Use `@noInline` in tests\n\nDetails"),
                   commit(HEAD, direct, branch, message="Merge a PR (#693)"))
        (_, payload), = self.send([pull("contributor")], [], "ahead", history=history)
        body = payload["body"]
        self.assertIn("contains 2 commits of `hkmc2`, measured together:\n\n"
                      f"- [`{direct[:8]}`](https://github.com/{REPO}/commit/{direct}) ``Use `@noInline` in tests``\n"
                      f"- [`{HEAD[:8]}`](https://github.com/{REPO}/commit/{HEAD}) `Merge a PR (#693)`\n\n", body)
        self.assertNotIn(branch[:8], body)

    def test_lists_part_of_a_long_range_from_every_page(self):
        history = linear_history(150)
        (_, payload), = self.send([], [], "ahead", history=history)
        self.assertEqual(self.pages, [1, 2])
        self.assertIn("contains 150 commits of `hkmc2`", payload["body"])
        self.assertEqual(payload["body"].count("\n- ["), report_main.LISTED_COMMITS)
        self.assertIn(f"/commit/{history[report_main.LISTED_COMMITS - 1]['sha']})", payload["body"])
        self.assertIn("\n- … and 130 more, up to the measured commit\n", payload["body"])

    def test_counts_the_commits_when_the_first_parent_line_misses_the_baseline(self):
        # hkmc2 fast-forwarded to a merge whose first parent comes from a branch that forked before BASE.
        side = "1" * 40
        history = (commit(side, "3" * 40), commit(HEAD, side, BASE))
        (_, payload), = self.send([], [], "ahead", history=history)
        self.assertIn(f"/compare/{BASE}...{HEAD}), contains 2 commits.\n", payload["body"])
        self.assertNotIn("\n- [", payload["body"])

    def test_first_page_failure_cannot_establish_ancestry(self):
        with self.assertRaises(TimeoutError):
            self.send([pull("a")], [], "ahead", timeout_page=1)

    def test_later_page_failure_preserves_the_alert_and_commit_count(self):
        history = linear_history(101)
        (target, payload), = self.send([pull("a")], [], "ahead", history=history, timeout_page=2)
        self.assertEqual(target, PATH + "/issues/693/comments")
        self.assertIn(f"/compare/{BASE}...{HEAD}), contains 101 commits.", payload["body"])
        self.assertIn("| parsing / run / JS |", payload["body"])
        self.assertNotIn("\n- [", payload["body"])

        previous = [pr_comment(PR_HEAD, result())]
        self.assertEqual(self.send([pull("a")], previous, "ahead", history=history, timeout_page=2), [])

    def test_code_spans_keep_backticks_verbatim(self):
        self.assertEqual(report_main.code("plain @user"), "`plain @user`")
        self.assertEqual(report_main.code("a ``b`` c"), "```a ``b`` c```")
        self.assertEqual(report_main.code("`x` y"), "`` `x` y ``")
