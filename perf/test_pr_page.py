import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import pr_page


def bench(name, value, unit="ms", **extra):
    return {"name": name, "unit": unit, "value": value, **extra}


class ValidateTests(unittest.TestCase):
    def test_rejects_ambiguous_names_and_units_across_series(self):
        for results in ({"time": [bench("t", 1), bench("t", 2)], "memory": []},
                        {"time": [bench("t", 1)], "memory": [bench("t", 2, "MB")]},
                        {"time": [bench("t", 1, "MB")], "memory": []},
                        {"time": [bench("app / JS output size", 1)], "memory": []}):
            with self.subTest(results=results), self.assertRaises(ValueError):
                pr_page.validate(results)

    def test_size_requires_a_named_byte_count(self):
        name = "parsing / JS output size"
        for entry in (bench(name, 4, "ms"), bench(name, 1.5, "B"), bench("latency", 2, "B")):
            with self.assertRaises(ValueError):
                pr_page.validate({"time": [], "memory": [], "size": [entry]})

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
    def setUp(self):
        self.run = {"repository": {"id": 1, "full_name": "upstream/repo"}, "pull_requests": [],
                    "head_repository": {"id": 2, "owner": {"login": "fork"}},
                    "head_branch": "feature", "head_sha": "abc", "created_at": "2026-12-10T12:00:00Z"}
        self.pr = {"number": 42, "base": {"repo": {"id": 1}, "ref": "main"},
                   "head": {"repo": {"id": 2}, "ref": "feature", "sha": "abc"},
                   "created_at": "2026-12-09T12:00:00Z", "closed_at": None}
        api_patch = patch.object(pr_page, "api")
        self.api = api_patch.start()
        self.addCleanup(api_patch.stop)

    def test_recorded_pr_survives_branch_changes(self):
        self.run["pull_requests"] = [{"number": 42, "base": {"repo": {"id": 1}}}]
        self.pr["head"]["sha"] = "later"
        self.api.return_value = self.pr
        self.assertEqual(pr_page.find_pr(self.run), self.pr)
        self.api.assert_called_once_with("/repos/upstream/repo/pulls/42")

    def test_fork_without_recorded_pr(self):
        self.api.return_value = [self.pr]
        self.assertEqual(pr_page.find_pr(self.run), self.pr)
        self.assertIn("head=fork%3Afeature&state=all", self.api.call_args.args[0])

    def test_same_head_on_two_base_branches_is_ambiguous(self):
        other = {**self.pr, "number": 43, "base": {"repo": {"id": 1}, "ref": "release"}}
        self.api.return_value = [self.pr, other]
        self.assertIsNone(pr_page.find_pr(self.run))
        self.run["pull_requests"] = [self.pr, other]
        self.assertIsNone(pr_page.find_pr(self.run))

    def test_advanced_fork_head_requires_commit_association(self):
        self.pr["head"]["sha"] = "later"
        for associations, expected in [([{"number": 42}], self.pr), ([{"number": 43}], None)]:
            self.api.side_effect = [[self.pr], associations]
            self.assertEqual(pr_page.find_pr(self.run), expected)

    def test_pr_created_after_the_run_cannot_receive_its_report(self):
        self.pr["created_at"] = "2026-12-11T12:00:00Z"
        self.api.return_value = [self.pr]
        self.assertIsNone(pr_page.find_pr(self.run))

    def test_reused_fork_branch_with_older_closed_prs(self):
        old = {**self.pr, "number": 1, "closed_at": "2026-12-09T13:00:00Z"}
        self.api.side_effect = [[old] * 100, [self.pr]]
        self.assertEqual(pr_page.find_pr(self.run), self.pr)


class CommentTests(unittest.TestCase):
    commit = {"id": "0123456789abcdef", "url": "https://example.com/c"}
    base_commit = {"id": "fedcba9876543210" * 2 + "fedcba98", "url": "https://example.com/b"}

    UNFILTERED = ("For {} compared, the last 20 `hkmc2` commits hold no value on matching inputs "
                  "besides the baseline, so the 5% threshold alone applies.")

    def comment(self, results, base, ranges=None, confirmation=None):
        return pr_page.comment(results, base, self.base_commit, ranges or {}, confirmation, self.commit,
                               "https://example.com/page", "https://example.com/run", "")

    def test_lists_the_largest_changes_over_the_threshold(self):
        results = {"time": [bench(f"t{i}", 100 + 10 * i) for i in range(8)], "memory": [bench("m", 100, "MB")]}
        base = {**{f"t{i}": 100 for i in range(8)}, "m": 100}
        text = self.comment(results, base)
        self.assertIn("7 metrics changed by more than 5%; the 5 largest:", text)
        self.assertIn(self.UNFILTERED.format("every time and memory metric"), text)
        self.assertIn("| t7 | 100.0 ms | 170.0 ms | +70.0% ⚠️ |", text)
        self.assertNotIn("| t2 |", text)
        self.assertIn("memory +0.0%", text)
        self.assertIn("[Dashboard of this run](https://example.com/page)", text)

    def test_size_has_its_own_mean_and_direct_alert_even_without_rechecks(self):
        name = "compiled / patterns / JS output size"
        results = {"time": [bench("time", 100)], "memory": [bench("heap", 100, "MB")],
                   "size": [bench(name, 12000, "B")]}
        base = {"time": 100, "heap": 100, name: 10000}
        text = self.comment(results, base, {name: (9000, 13000)})
        self.assertIn("times +0.0%, memory +0.0%, JS output size +20.0%", text)
        self.assertIn("JS output size changes over 10%", text)
        self.assertIn(f"| {name} | 10,000 B | 12,000 B | +20.0% ⚠️ |", text)
        self.assertIn("No timing or memory metric changed by more than 5%", text)
        self.assertNotIn("measured again", text.lower())
        self.assertNotIn("reproduced", text)
        results["time"] = [bench(f"t{i}", 110) for i in range(5)]
        base.update({f"t{i}": 100 for i in range(5)})
        text = self.comment(results, base)
        self.assertEqual(text.count("+10.0% ⚠️"), 5)
        self.assertIn("+20.0% ⚠️", text)

    def test_says_when_nothing_changed(self):
        text = self.comment({"time": [bench("t", 101)], "memory": []}, {"t": 100})
        self.assertIn("No metric changed by more than 5%.", text)
        self.assertIn("— times +1.0%. Lower is better.", text)

    def test_missing_timings_are_not_reported_as_unchanged(self):
        name = "parsing / JS output size"
        results = {"time": [bench("t", 120)], "memory": [bench("peak RSS", 130, "MB")],
                   "size": [bench(name, 110, "B")]}
        text = self.comment(results, {"t": None, "peak RSS": 100, name: 100})
        self.assertIn("No eligible timing or memory metric had a matching baseline.", text)
        self.assertNotIn("changed by more than 5%", text)
        self.assertIn("JS output size +10.0%", text)

    def test_states_the_noise_rule_only_when_a_range_filtered_some_metric(self):
        rss = "nofib / run / peak RSS"
        results = {"time": [bench(f"t{i}", 110) for i in range(3)],
                   "memory": [bench(rss, 313, "MB"), bench("heap", 110, "MB")]}
        base = {**{f"t{i}": 100 for i in range(3)}, rss: 218, "heap": 100}
        clause = " and beyond its range on matching inputs in the last 20 `hkmc2` commits"
        # A report that names the noise rule claims a filter. The window of t0 holds another value.
        # That of t1 holds the baseline alone, as on the first comparison with a base that published
        # changed inputs. t2 and the heap have no matching history, as after a change to their
        # sources. RSS is never flagged, so the count leaves it out.
        text = self.comment(results, base, {"t0": (95, 105), "t1": (100, 100), rss: (200, 320)})
        self.assertIn(f"4 metrics changed by more than 5%{clause}:", text)
        self.assertIn(self.UNFILTERED.format("3 of the 4 time and memory metrics"), text)
        text = self.comment(results, base, {name: (95, 105) for name in ("t0", "t1", "t2", "heap")})
        self.assertIn(f"4 metrics changed by more than 5%{clause}:", text)
        self.assertNotIn("threshold alone", text)
        text = self.comment(results, base, {"t1": (100, 100)})
        self.assertIn("4 metrics changed by more than 5%:", text)
        self.assertIn(self.UNFILTERED.format("every time and memory metric"), text)

    def test_size_notes_distinguish_a_fresh_baseline_from_an_incompatible_one(self):
        name = "parsing / JS output size"
        size = bench(name, 120, "B", extra=f"inputs {self.base_commit['id']}:100")
        results = {"time": [], "memory": [], "size": [size]}
        self.assertIn("compiling this run's sources once", self.comment(results, {name: 100}))
        size["extra"] = "inputs"
        text = self.comment(results, {name: None})
        self.assertIn("no matching baseline", text)
        self.assertNotIn("JS output size +", text)

    def test_ignores_changes_within_the_recent_range_and_rss(self):
        results = {"time": [bench("t", 110)], "memory": [bench("nofib / run / peak RSS", 313, "MB")]}
        text = self.comment(results, {"t": 100, "nofib / run / peak RSS": 218}, {"t": (95, 112)})
        self.assertIn("No metric changed", text)
        # RSS is left out of the geometric mean of memory, which then has no metric.
        self.assertNotIn("memory", text)

    def test_early_jvm_time_and_allocation_do_not_affect_means_or_flags(self):
        time = "parsing / compile / JVM warm"
        memory = "nofib / compile / JVM allocated"
        late = " (40 warm-ups)"
        results = {"time": [bench(time, 200), bench(time + late, 110)],
                   "memory": [bench(memory, 50, "MB"), bench(memory + late, 90, "MB")]}
        base = dict.fromkeys([time, memory, time + late, memory + late], 100)
        text = self.comment(results, base)
        self.assertIn("times +10.0%, memory -10.0%", text)
        self.assertIn("2 metrics changed", text)
        self.assertNotIn(f"| {time} |", text)
        self.assertNotIn(f"| {memory} |", text)

    def test_reports_the_alternating_measurements(self):
        results = {"time": [bench("t", 120), bench("u", 130)], "memory": []}
        confirmation = {"base": self.base_commit["id"], "rounds": 4, "metrics": [
            {"name": "t", "unit": "ms", "base": [100, 101, 99, 100], "head": [100, 102, 98, 100]},
            {"name": "u", "unit": "ms", "base": [100, 101, 99, 100], "head": [130, 129, 131, 130]}]}
        text = self.comment(results, {"t": 100, "u": 100}, confirmation=confirmation)
        self.assertIn("All were measured again 4 times, alternating with `hkmc2` in the same job. "
                      "1 of 2 reproduced the change.", text)
        self.assertIn("| t | 100.0 ms | 120.0 ms | +20.0% | +0.0% (not reproduced) |", text)
        self.assertIn("| u | 100.0 ms | 130.0 ms | +30.0% ⚠️ | +30.0% (reproduced) |", text)

    def test_counts_only_the_metrics_measured_again(self):
        # A sixth flag shares a step with one of the five that triggered the recheck.
        results = {"time": [bench(f"t{i}", 110 + i) for i in range(7)], "memory": []}
        confirmation = {"base": self.base_commit["id"], "rounds": 4, "metrics": [
            {"name": f"t{i}", "unit": "ms", "base": [100] * 4, "head": [120] * 4} for i in range(1, 7)]}
        text = self.comment(results, {f"t{i}": 100 for i in range(7)}, confirmation=confirmation)
        self.assertIn("7 metrics changed", text)
        self.assertIn("The 5 largest were measured again 4 times, alternating with `hkmc2` in the same job. "
                      "5 of 5 reproduced the change.", text)
        self.assertIn("| t1 |", text.split("Also confirmed")[1])
        self.assertNotIn("| t0 |", text)

    def test_pattern_recheck_shows_paired_medians_alongside_the_size_report(self):
        name = "ordinary / patterns / run / JS (4 to 256)"
        size = "ordinary / patterns / JS output size"
        timing = bench(name, 22.449, "us", extra=f"sha256:current {self.base_commit['id']}:29.0")
        results = {"time": [timing], "memory": [], "size": [bench(size, 12000, "B")]}
        confirmation = {"base": self.base_commit["id"], "rounds": 4, "metrics": [
            {"name": name, "unit": "us", "base": [29.08, 29, 29.05, 29.03], "head": [22.54, 22.42, 22.42, 22.48]}]}
        text = self.comment(results, {name: 29.0, size: 10000}, confirmation=confirmation)
        self.assertIn("-22.6%", text)
        self.assertIn("-22.7% (reproduced)", text)
        details, report = text.split("</details>")
        self.assertIn(f"| {name} | 4 | 29.04 us | 22.45 us |", details)
        self.assertIn(f"| {size} | 10,000 B | 12,000 B | +20.0% ⚠️ |", report)
        self.assertIn("using the current inputs", report)

    def test_lists_only_complete_confirmations_beside_the_selected_flags(self):
        values = {"flag": 90, "time": 95.4, "noise": 97, "unchanged": 100, "RSS": 90, "short": 97, "new": 90}
        results = {"time": [bench(k, v) for k, v in values.items()], "memory": []}
        base = {name: 100 for name in values if name != "new"}
        metrics = {k: {"name": k, "unit": "ms", "base": [100] * 4, "head": [94] * 4} for k in values}
        metrics["noise"]["head"][0] = 100
        metrics["short"].update(stopped_early=True, base=[100] * 2, head=[90] * 2)
        report = pr_page.validate_confirmation({"base": self.base_commit["id"], "rounds": 4,
                                                "metrics": list(metrics.values())})
        text = self.comment(results, base, confirmation=report)
        self.assertIn("1 of 1 reproduced", text)
        self.assertIn("Also confirmed in the same 4 pairs", text)
        self.assertIn("| time | 100.0 ms | 95.4 ms | -4.6% 🚀 | -6.0% (reproduced) |", text)
        self.assertEqual(text.count("(reproduced)"), 2)
        report["base"] = "0" * 40
        self.assertNotIn("Also confirmed", self.comment(results, base, confirmation=report))

    def test_reversed_changes_are_not_reproduced(self):
        results = {"time": [bench("t", 120), bench("u", 80)], "memory": []}
        confirmation = {"base": self.base_commit["id"], "rounds": 4, "metrics": [
            {"name": "t", "unit": "ms", "base": [100] * 4, "head": [80] * 4},
            {"name": "u", "unit": "ms", "base": [100] * 4, "head": [120] * 4}]}
        text = self.comment(results, {"t": 100, "u": 100}, confirmation=confirmation)
        self.assertIn("0 of 2 reproduced", text)
        self.assertIn("+20.0% | -20.0% (not reproduced)", text)
        self.assertIn("-20.0% | +20.0% (not reproduced)", text)

    def test_mixed_pair_counts_and_early_stops(self):
        results = {"time": [bench("t", 120), bench("u", 80)], "memory": []}
        confirmation = pr_page.validate_confirmation({"base": self.base_commit["id"], "rounds": 4, "metrics": [
            {"name": "t", "unit": "ms", "base": [100, 101], "head": [101, 120], "stopped_early": True},
            {"name": "u", "unit": "ms", "base": [100] * 4, "head": [80] * 4}]})
        text = self.comment(results, {"t": 100, "u": 100}, confirmation=confirmation)
        self.assertIn("1 of 2 reproduced", text)
        self.assertIn("+10.0% (not reproduced, stopped after 2 pairs)", text)
        self.assertIn("-20.0% (reproduced, 4 pairs)", text)
        self.assertNotIn("measured again 4 times", text)
        self.assertIn("| t | 2 | 100.5 ms | 110.5 ms |", text)
        self.assertIn("| u | 4 | 100 ms | 80 ms |", text)

    def test_short_run_with_separated_samples_cannot_confirm_a_flag(self):
        confirmation = pr_page.validate_confirmation({"base": self.base_commit["id"], "rounds": 4, "metrics": [
            {"name": "t", "unit": "ms", "base": [100, 100], "head": [120, 120], "stopped_early": True}]})
        text = self.comment({"time": [bench("t", 120)], "memory": []}, {"t": 100}, confirmation=confirmation)
        self.assertIn("+20.0% ⚠️", text)
        self.assertNotIn("measured again", text)

    def test_single_change_measured_again(self):
        confirmation = {"base": self.base_commit["id"], "rounds": 4, "metrics": [
            {"name": "t", "unit": "ms", "base": [1500] * 4, "head": [1495] * 4}]}
        text = self.comment({"time": [bench("t", 1498)], "memory": []}, {"t": 1417}, confirmation=confirmation)
        self.assertIn("It was measured again 4 times", text)
        self.assertIn("| t | 1417.0 ms | 1498.0 ms | +5.7% | -0.3% (not reproduced) |", text)

    def test_ignores_rechecks_with_a_different_baseline_unit_or_pair_count(self):
        for base, unit, pairs in (("0" * 40, "ms", 4), (self.base_commit["id"], "us", 4),
                                  (self.base_commit["id"], "ms", 2)):
            metric = {"name": "t", "unit": unit, "base": [100] * pairs, "head": [120] * pairs}
            report = pr_page.validate_confirmation({"base": base, "rounds": pairs, "metrics": [metric]})
            text = self.comment({"time": [bench("t", 120)], "memory": []}, {"t": 100}, confirmation=report)
            self.assertIn("| t | 100.0 ms | 120.0 ms | +20.0% ⚠️ |", text)
            self.assertNotIn("measured again", text)

    def test_without_baseline(self):
        text = pr_page.comment({"time": [bench("t", 1)], "memory": []}, {}, None, {}, None, self.commit, "p", "r", "")
        self.assertIn("No comparison was made.", text)


class ConfirmationTests(unittest.TestCase):
    valid = {"base": "a" * 40, "rounds": 1, "other": 1,
             "metrics": [{"name": "nofib / run / JS", "unit": "ms", "base": [1.5], "head": [2], "x": 0}]}

    def test_keeps_the_known_fields(self):
        self.assertEqual(pr_page.validate_confirmation(self.valid),
                         {"base": "a" * 40, "rounds": 1,
                          "metrics": [{"name": "nofib / run / JS", "unit": "ms", "base": [1.5], "head": [2]}]})

    def test_rejects_malformed_input(self):
        metric = self.valid["metrics"][0]
        short = {**metric, "base": [1, 2], "head": [2, 3]}
        for bad in ({**self.valid, "base": "<b>"}, {**self.valid, "rounds": True},
                    {**self.valid, "metrics": [metric, metric]},
                    {**self.valid, "metrics": [{**metric, "unit": "B"}]},
                    {**self.valid, "metrics": [{**metric, "name": "a | b"}]},
                    {**self.valid, "metrics": [{**metric, "head": []}]},
                    {**self.valid, "metrics": [{**metric, "base": [float("nan")]}]},
                    # Fewer samples than rounds, after a failed step.
                    {**self.valid, "rounds": 2},
                    {**self.valid, "rounds": 4, "metrics": [short]},
                    {**self.valid, "rounds": 4, "metrics": [{**short, "stopped_early": 1}]},
                    {**self.valid, "rounds": 4, "metrics": [{**metric, "stopped_early": True}]},
                    {**self.valid, "rounds": 4, "metrics": [{**short, "head": [2], "stopped_early": True}]}):
            with self.assertRaises(ValueError, msg=repr(bad)):
                pr_page.validate_confirmation(bad)


class DataTests(unittest.TestCase):
    def test_mixed_pr_history_publishes_sizes_only_for_commits_that_measured_them(self):
        old = {"time": [], "memory": []}
        new = dict(old, size=[bench("ordinary / patterns / JS output size", 12345, "B")])
        runs = [{"commit": {"id": str(i)}, "date": i, "benches": result} for i, result in enumerate([old, new])]
        history = pr_page.compare.measured_history({"id": "base"}, new)
        page = pr_page.pr_data(history, runs, {"number": 1, "title": "T", "html_url": "u"}, {"id": "base"}, {})
        self.assertEqual([e["commit"]["id"] for e in page["entries"]["Size"]], ["base", "1"])
        self.assertEqual(page["entries"]["Size"][-1]["benches"], new["size"])

    def test_page_retains_both_baseline_measurements_after_partial_publications(self):
        def entry(sha, metric, value):
            return {"commit": {"id": sha}, "benches": [bench(metric, value)]}

        timing = entry("base", "latency", 10)
        memory = entry("base", "heap", 30)
        recent = [entry(str(i), "latency", 20) for i in range(pr_page.HISTORY)]
        history = {"entries": {"Time": [entry("older", "latency", 15), timing, *recent], "Memory": [memory]}}
        results = {"time": timing["benches"], "memory": memory["benches"]}
        _, base = pr_page.compare.baseline(history, results)
        ranges = pr_page.compare.noise_ranges(history, base, results)
        page = pr_page.pr_data(history, [], {"number": 1, "title": "T", "html_url": "u"}, base, ranges)
        self.assertEqual(page["pr"]["noiseRanges"]["latency"], (10, 15))
        self.assertEqual(page["pr"]["base"], "base")
        self.assertEqual(page["entries"], {"Time": [timing, *recent], "Memory": [memory]})

    def test_keeps_the_latest_history_then_the_runs(self):
        history = {"entries": {"Time": [{"commit": {"id": str(i)}, "benches": []} for i in range(pr_page.HISTORY + 5)],
                               "Memory": []}}
        runs = [{"commit": {"id": "p"}, "date": 1, "benches": {"time": [bench("t", 1)], "memory": []}}]
        pr = {"number": 7, "title": "T", "html_url": "u"}
        data = pr_page.pr_data(history, runs, pr, None, {})
        time = data["entries"]["Time"]
        self.assertEqual(len(time), pr_page.HISTORY + 1)
        self.assertEqual(time[0]["commit"]["id"], "5")
        self.assertEqual(time[-1], {"commit": {"id": "p"}, "date": 1, "pr": True, "benches": [bench("t", 1)]})
        self.assertEqual(data["entries"]["Memory"][-1]["benches"], [])
        self.assertIsNone(data["pr"]["base"])


class PublishTests(unittest.TestCase):
    def test_publisher_checks_both_merge_parents_before_using_any_baseline(self):
        base, head, merge, stale = (x * 40 for x in "abcd")
        run = {"repository": {"full_name": "org/repo"}, "head_sha": head, "created_at": "today"}
        commit = {"sha": merge, "parents": [{"sha": base}, {"sha": head}]}
        with tempfile.TemporaryDirectory() as tmp, patch.object(pr_page, "api", return_value=commit) as api:
            path = Path(tmp, "pr-base.json")
            path.write_text(json.dumps({"sha": stale}))
            self.assertEqual(pr_page.comparison_history(tmp, run, tmp), (None, None))
            api.assert_not_called()
            Path(tmp, "checkout.sha").write_text(merge + "\n")
            for extra in ({}, {"results": {"time": [], "memory": []}}):
                path.write_text(json.dumps({"sha": stale, **extra}))
                with self.assertRaisesRegex(ValueError, "GitHub reports a merge into"):
                    pr_page.comparison_history(tmp, run, tmp)
            api.assert_called_with("/repos/org/repo/git/commits/" + merge)
            path.write_text(json.dumps({"sha": base}))
            self.assertEqual(pr_page.comparison_history(tmp, run, tmp), (base, None))
            with self.assertRaisesRegex(ValueError, "PR head"):
                pr_page.comparison_history(tmp, dict(run, head_sha=stale), tmp)
            Path(tmp, "checkout.sha").write_text("../commits")
            with self.assertRaisesRegex(ValueError, "checkout.sha"):
                pr_page.comparison_history(tmp, run, tmp)

    def test_warning_requires_two_distinct_commits_and_quotes_the_branch_name(self):
        ref = "stack/`topic`"
        with patch.object(pr_page, "api", return_value={"object": {"sha": "a" * 40}}) as api:
            self.assertIsNone(pr_page.base_change(None, ref, "org/repo"))
            api.assert_not_called()
            self.assertIsNone(pr_page.base_change("a" * 40, ref, "org/repo"))
            api.assert_called_once_with("/repos/org/repo/git/ref/heads/stack/%60topic%60")
            change = pr_page.base_change("b" * 40, ref, "org/repo")
            self.assertIn("`` stack/`topic` ``", pr_page.base_warning(change, "org/repo"))

    def test_failed_branch_lookup_cannot_establish_a_change(self):
        with patch.object(pr_page, "api", side_effect=OSError):
            self.assertIsNone(pr_page.base_change("a" * 40, "deleted", "org/repo"))

    @patch.object(pr_page, "verified_base", return_value="a" * 40)
    def test_changed_measurements_survive_publication_and_filter_history_by_input(self, verified):
        sha = "a" * 40
        run = {"repository": {"full_name": "org/repo"}, "html_url": "run"}
        pr = {"number": 730, "title": "Feature", "html_url": "pr", "base": {"ref": "hkmc2", "sha": "d" * 40}}
        commit = {"id": "b" * 40, "url": "head"}
        name = "ordinary / patterns / run / JS (4 to 256)"
        tag = "sha256:" + "c" * 64
        results = pr_page.validate({"time": [bench(name, 22.4, "us", extra=f"{tag} {sha}:29.0 timing")],
                                    "memory": []})
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            Path(root, "pr-base.json").write_text(json.dumps({"sha": sha}))
            old = {"commit": {"id": "old"}, "benches": [bench(name, 25, "us", extra=tag)]}
            base = {"commit": {"id": sha, "url": "base"}, "benches": [bench(name, 103.3, "us", extra="legacy")]}
            pr_page.write_page(root / "dev/bench", {"entries": {"Time": [old, base], "Memory": []}})
            # The PR reports an older branch point, but the tested target is the live tip.
            with patch.object(pr_page, "api", return_value={"object": {"sha": sha}}):
                pr_page.write_report(root, root / "report", results, None, run, pr, commit, root)
            data = pr_page.compare.parse_data((root / "pr/730/data.js").read_text())
            self.assertNotIn("baseChange", data["pr"])
            self.assertEqual(data["pr"]["noiseRanges"], {name: [25, 25]})
            for file in ("comment.md", "summary.md"):
                report = (root / "report" / file).read_text()
                self.assertNotIn("> [!WARNING]", report)
                self.assertIn("-22.8%", report)
                self.assertNotIn("103.3", report)
                # The range holds a value other than the fresh baseline, so the noise rule applied.
                self.assertIn("by more than 5% and beyond its range on matching inputs in the last 20", report)
                self.assertNotIn("threshold alone", report)

    @patch.object(pr_page, "verified_base", return_value="a" * 40)
    def test_unpublished_base_survives_retargeting_and_a_later_dashboard_update(self, verified):
        sha = "a" * 40
        run = {"repository": {"full_name": "org/repo"}, "created_at": "2026-12-19", "html_url": "run"}
        pr = {"number": 720, "title": "Feature", "html_url": "pr", "base": {"ref": "hkmc2", "sha": "b" * 40}}
        commit = {"id": "c" * 40, "url": "head"}
        measured = {"time": [bench("t", 100)], "memory": [bench("m", 20, "MB")]}
        results = {"time": [bench("t", 110)], "memory": measured["memory"]}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            other = {"commit": {"id": pr["base"]["sha"]}, "benches": results["time"]}
            pr_page.write_page(root / "dev/bench", {"entries": {"Time": [other], "Memory": [other]}})
            self.assertEqual(pr_page.comparison_history(root, run, root), (None, None))
            record = root / "pr-base.json"
            record.write_text(json.dumps({"sha": sha}))
            self.assertEqual(pr_page.comparison_history(root, run, root), (sha, None))
            record.write_text(json.dumps({"sha": sha, "results": measured, "url": "unsafe"}))
            with patch.object(pr_page, "api", return_value={"object": {"sha": pr["base"]["sha"]}}):
                pr_page.write_report(root, root / "report", results, None, run, pr, commit, root)
            data = pr_page.compare.parse_data((root / "pr/720/data.js").read_text())
            self.assertEqual(data["pr"]["base"], sha)
            self.assertEqual(data["pr"]["baseChange"], {"tested": sha, "ref": "hkmc2", "tip": "b" * 40})
            self.assertEqual(data["pr"]["noiseRanges"], {})
            self.assertEqual([e["commit"]["id"] for e in data["entries"]["Time"]], [sha, commit["id"]])
            for name in ("comment.md", "summary.md"):
                report = (root / "report" / name).read_text()
                self.assertIn("> [!WARNING]", report)
                self.assertIn(f"https://github.com/org/repo/commit/{sha}", report)
                self.assertIn(f"https://github.com/org/repo/commit/{pr['base']['sha']}", report)
                self.assertIn("+10.0%", report)
                self.assertNotIn("| Metric | hkmc2 |", report)
                self.assertNotIn("last 20", report)

    @patch.object(pr_page, "verified_base", return_value="a" * 40)
    def test_rejects_untrusted_baseline_fields(self, verified):
        with tempfile.TemporaryDirectory() as tmp:
            for record in ({"sha": "../path"}, {"sha": "a" * 40, "results": {"time": [bench("<b>", 1)]}}):
                Path(tmp, "pr-base.json").write_text(json.dumps(record))
                with self.assertRaises(ValueError):
                    pr_page.comparison_history(tmp, {"repository": {"full_name": "o/r"}, "created_at": ""}, tmp)

    def test_rejected_push_regenerates_pages_comment_and_summary(self):
        identity = {"GIT_AUTHOR_NAME": "Test", "GIT_COMMITTER_NAME": "Test",
                    "GIT_AUTHOR_EMAIL": "test@example.org", "GIT_COMMITTER_EMAIL": "test@example.org",
                    "GIT_CONFIG_GLOBAL": os.devnull}
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, identity):
            root = Path(tmp)
            pages, remote, out = root / "pages", root / "remote.git", root / "report"

            def git(cwd, *args):
                return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, text=True).stdout

            git(root, "init", "--bare", "-b", "gh-pages", remote)
            git(root, "clone", remote, pages)
            git(pages, "commit", "--allow-empty", "-m", "Initial dashboard")
            base = {"id": "a" * 40, "url": "https://example.org/base"}
            (root / "pr-base.json").write_text(json.dumps({"sha": base["id"]}))
            newer = {"id": "b" * 40, "url": "https://example.org/newer"}
            history = {"entries": {"Time": [{"commit": base, "benches": [bench("t", 10)]},
                                             {"commit": newer, "benches": [bench("t", 15)]}],
                                   "Memory": [{"commit": c, "benches": [bench("m", 20, "MB")]}
                                              for c in (base, newer)]}}
            pr_page.write_page(pages / "dev/bench", history)
            git(pages, "add", "dev")
            git(pages, "commit", "-m", "Publish hkmc2 measurements")
            git(pages, "push", "origin", "gh-pages")
            # The publisher checked out gh-pages before the hkmc2 measurements arrived.
            git(pages, "checkout", "--detach", "HEAD^")

            (root / "time.json").write_text(json.dumps([bench("t", 15)]))
            (root / "memory.json").write_text(json.dumps([bench("m", 20, "MB")]))
            pr = {"number": 7, "title": "Feature", "html_url": "https://example.org/pr/7",
                  "base": {"ref": "hkmc2", "sha": base["id"]}}
            # The target advances between attempts while the PR's base.sha stays fixed.
            initial = {"object": {"sha": base["id"]}}
            advanced = {"object": {"sha": newer["id"]}}
            commit = {"sha": "0123456789", "commit": {"message": "Feature", "committer": {"date": "2026-01-01"}}}
            run = {"head_sha": commit["sha"], "html_url": "https://example.org/run",
                   "repository": {"id": 1, "full_name": "org/repo"},
                   "pull_requests": [{"number": 7, "base": {"repo": {"id": 1}}}]}
            event = root / "event.json"
            event.write_text(json.dumps({"workflow_run": run}))
            argv = ["pr_page.py", "--publish", "--pages", str(pages), "--out", str(out),
                    "--event", str(event), "--results", str(root)]
            merge = {"sha": "c" * 40, "parents": [{"sha": base["id"]}, {"sha": commit["sha"]}]}
            (root / "checkout.sha").write_text(merge["sha"])
            replies = [pr, commit, merge, initial, pr, merge, advanced]
            with patch.object(sys, "argv", argv), patch.object(pr_page, "api", side_effect=replies), \
                    patch.object(pr_page.time, "sleep") as sleep:
                pr_page.main()
            sleep.assert_called_once()

            for path in ("pr/7/data.js", "pr/7/01234567/data.js"):
                data = pr_page.compare.parse_data(git(remote, "show", "gh-pages:" + path))
                self.assertEqual(data["pr"]["base"], base["id"])
                self.assertEqual(data["pr"]["baseChange"]["tip"], newer["id"])
                self.assertEqual([e["commit"]["id"] for e in data["entries"]["Time"]], [base["id"], commit["sha"]])
            for name in ("comment.md", "summary.md"):
                report = (out / name).read_text()
                self.assertIn(base["url"], report)
                self.assertIn("> [!WARNING]", report)
                self.assertIn(newer["id"], report)
                self.assertIn("+50.0%", report)
