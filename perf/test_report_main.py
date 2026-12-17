import unittest
from unittest.mock import patch
import urllib.parse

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


def commit(sha, *parents, message="Change"):
    return {"sha": sha, "parents": [{"sha": p} for p in parents], "commit": {"message": message}}


def pull(author):
    return {"number": 693, "base": {"ref": "hkmc2"}, "merge_commit_sha": HEAD,
            "merged_at": "today", "user": {"login": author, "type": "User"}}


class MainReportTests(unittest.TestCase):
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

    def send(self, pulls, previous, status, history=(commit(HEAD, BASE),)):
        """Report on HEAD, where `history` lists the commits of BASE...HEAD in chronological order."""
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
                return {"status": status, "total_commits": len(history),
                        "commits": list(history[(page - 1) * size:page * size])}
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
            self.assertIn(f"[`{BASE[:8]}…{HEAD[:8]}`](https://github.com/{REPO}/compare/{BASE}...{HEAD}), "
                          "contains no other change.", payload["body"])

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

    def test_lists_the_commits_of_hkmc2_that_were_measured_together(self):
        # HEAD merges a PR commit into an earlier direct push. hkmc2 received only the
        # direct push and the merge; the PR's commit stays out of the list.
        direct, branch = "c" * 40, "d" * 40
        history = (commit(branch, BASE), commit(direct, BASE, message="Use `@noInline` in tests\n\nDetails"),
                   commit(HEAD, direct, branch, message="Merge a PR (#693)"))
        (_, payload), = self.send([pull("contributor")], [], "ahead", history)
        body = payload["body"]
        self.assertIn("contains 2 commits of `hkmc2`, measured together:\n\n"
                      f"- [`{direct[:8]}`](https://github.com/{REPO}/commit/{direct}) ``Use `@noInline` in tests``\n"
                      f"- [`{HEAD[:8]}`](https://github.com/{REPO}/commit/{HEAD}) `Merge a PR (#693)`\n\n", body)
        self.assertNotIn(branch[:8], body)

    def test_lists_part_of_a_long_range_from_every_page(self):
        shas = [f"{i:040x}" for i in range(1, 150)] + [HEAD]
        history = [commit(sha, parent) for sha, parent in zip(shas, [BASE] + shas)]
        (_, payload), = self.send([], [], "ahead", history)
        self.assertEqual(self.pages, [1, 2])
        self.assertIn("contains 150 commits of `hkmc2`", payload["body"])
        self.assertEqual(payload["body"].count("\n- ["), report_main.LISTED_COMMITS)
        self.assertIn(f"/commit/{shas[report_main.LISTED_COMMITS - 1]})", payload["body"])
        self.assertIn("\n- … and 130 more, up to the measured commit\n", payload["body"])

    def test_counts_the_commits_when_the_first_parent_line_misses_the_baseline(self):
        # hkmc2 fast-forwarded to a merge whose first parent comes from a branch that forked before BASE.
        side = "c" * 40
        history = (commit(side, "e" * 40), commit(HEAD, side, BASE))
        (_, payload), = self.send([], [], "ahead", history)
        self.assertIn(f"/compare/{BASE}...{HEAD}), contains 2 commits.\n", payload["body"])
        self.assertNotIn("\n- [", payload["body"])

    def test_code_spans_keep_backticks_verbatim(self):
        self.assertEqual(report_main.code("plain @user"), "`plain @user`")
        self.assertEqual(report_main.code("a ``b`` c"), "```a ``b`` c```")
        self.assertEqual(report_main.code("`x` y"), "`` `x` y ``")
