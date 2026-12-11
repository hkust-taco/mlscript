import unittest

import pr_page


def bench(name, value, unit="ms", **extra):
    return {"name": name, "unit": unit, "value": value, **extra}


class ValidateTests(unittest.TestCase):
    def test_keeps_the_fields_of_the_dashboard_only(self):
        results = {"time": [bench("parsing / run / JS", 1.5, range="1.2 .. 1.9", extra="x", other="y")],
                   "memory": []}
        self.assertEqual(pr_page.validate(results),
                         {"time": [bench("parsing / run / JS", 1.5, range="1.2 .. 1.9", extra="x")], "memory": []})

    def test_rejects_names_that_could_inject_markup(self):
        for name in ("a | b", "<img src=x>", "[x](http://y)", ""):
            with self.assertRaises(ValueError, msg=name):
                pr_page.validate({"time": [bench(name, 1)], "memory": []})

    def test_rejects_values_that_are_not_finite_numbers(self):
        for value in ("1", True, float("nan"), float("inf"), -1):
            with self.assertRaises(ValueError, msg=repr(value)):
                pr_page.validate({"time": [bench("t", value)], "memory": []})

    def test_drops_a_malformed_range(self):
        results = {"time": [bench("t", 1, range="<b>")], "memory": []}
        self.assertEqual(pr_page.validate(results), {"time": [bench("t", 1)], "memory": []})


class FindPRTests(unittest.TestCase):
    def pr(self, number, sha, state="open", repo="o/r"):
        return {"number": number, "state": state, "head": {"sha": sha}, "base": {"repo": {"full_name": repo}}}

    def test_prefers_the_pr_whose_head_is_the_commit(self):
        pulls = [self.pr(1, "b"), self.pr(2, "a", "closed")]
        self.assertEqual(pr_page.find_pr(pulls, "o/r", "a")["number"], 2)

    def test_falls_back_to_the_open_pr(self):
        pulls = [self.pr(1, "b", "closed"), self.pr(2, "c")]
        self.assertEqual(pr_page.find_pr(pulls, "o/r", "a")["number"], 2)

    def test_ignores_prs_into_other_repositories(self):
        self.assertIsNone(pr_page.find_pr([self.pr(1, "a", repo="x/y")], "o/r", "a"))


class CommentTests(unittest.TestCase):
    commit = {"id": "0123456789abcdef", "url": "https://example.com/c"}
    base_commit = {"id": "fedcba9876543210", "url": "https://example.com/b"}

    def comment(self, results, base):
        return pr_page.comment(results, base, self.base_commit, self.commit, "https://example.com/page", "https://example.com/run")

    def test_lists_the_largest_changes_over_the_threshold(self):
        results = {"time": [bench(f"t{i}", 100 + 10 * i) for i in range(8)], "memory": [bench("m", 100, "MB")]}
        base = {**{f"t{i}": 100 for i in range(8)}, "m": 100}
        text = self.comment(results, base)
        self.assertIn("7 metrics changed by more than 5%; the 5 largest:", text)
        self.assertIn("| t7 | 100.0 ms | 170.0 ms | +70.0% ⚠️ |", text)
        self.assertNotIn("| t2 |", text)
        self.assertIn("memory +0.0%", text)
        self.assertIn("[Dashboard of this run](https://example.com/page)", text)

    def test_says_when_nothing_changed(self):
        text = self.comment({"time": [bench("t", 101)], "memory": []}, {"t": 100})
        self.assertIn("No metric changed by more than 5%.", text)
        self.assertNotIn("memory", text)

    def test_without_baseline(self):
        text = pr_page.comment({"time": [bench("t", 1)], "memory": []}, {}, None, self.commit, "p", "r")
        self.assertIn("No `hkmc2` results are available to compare with yet.", text)


class DataTests(unittest.TestCase):
    def test_keeps_the_latest_history_then_the_runs(self):
        history = {"entries": {"Time": [{"commit": {"id": str(i)}, "benches": []} for i in range(pr_page.HISTORY + 5)],
                               "Memory": []}}
        runs = [{"commit": {"id": "p"}, "date": 1, "benches": {"time": [bench("t", 1)], "memory": []}}]
        pr = {"number": 7, "title": "T", "html_url": "u"}
        data = pr_page.pr_data(history, runs, pr, {"id": "x"})
        time = data["entries"]["Time"]
        self.assertEqual(len(time), pr_page.HISTORY + 1)
        self.assertEqual(time[0]["commit"]["id"], "5")
        self.assertEqual(time[-1], {"commit": {"id": "p"}, "date": 1, "pr": True, "benches": [bench("t", 1)]})
        self.assertEqual(data["entries"]["Memory"][-1]["benches"], [])
        self.assertEqual(data["pr"]["base"], "x")
