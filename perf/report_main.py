#!/usr/bin/env python3
"""Reports the regressions that perf/confirm.py reproduced on a push to hkmc2.

    python3 perf/report_main.py <results dir>

Reads <results dir>/confirm.json, written by `perf/confirm.py --regressions-only`, and the pushed
commit, repository and workflow run from GITHUB_SHA, GITHUB_REPOSITORY and GITHUB_RUN_ID. If some
regressions were reproduced, it comments on the merged PR whose merge commit is the pushed commit,
or opens a tracking issue when there is no unique such PR, with GH_TOKEN. It prints the report for
the job summary.

Run on the trusted hkmc2 push only. The baseline comes from the paired measurements,
since the dashboard can already contain the new commit when this job runs.
"""

import itertools
import os
import re
import statistics
import sys

import compare
import confirm
import pr_page

# The report lists at most this many commits of the measured range; its compare link shows them all.
LISTED_COMMITS = 20


def regressions(report):
    """Return the metrics that passed every pair in the direction of a slowdown."""
    if not report or report["rounds"] != confirm.PAIRS:
        return []
    rows = []
    for metric in report["metrics"]:
        if metric.get("stopped_early") or compare.informational(metric["name"]):
            continue
        change, reproduced = compare.remeasured(metric, 1)
        if reproduced:
            old, new = (statistics.median(metric[key]) for key in ("base", "head"))
            rows.append(f"| {metric['name']} | {old:.2f} {metric['unit']} | "
                        f"{new:.2f} {metric['unit']} | {change:+.1%} |")
    return rows


def range_commits(path, base, sha):
    """The commits of `sha` that `base` lacks, in chronological order, and their total number,
    or None if `base` is not an ancestor of `sha`."""
    commits = []
    for page in itertools.count(1):
        comparison = pr_page.api(f"{path}/compare/{base}...{sha}?per_page=100&page={page}")
        if comparison["status"] != "ahead":
            return None
        commits += comparison["commits"]
        if len(commits) >= comparison["total_commits"] or not comparison["commits"]:
            return commits, comparison["total_commits"]


def first_parent_line(commits, base, sha):
    """The commits from `base` (excluded) to `sha` along first parents, oldest first, or None if
    that line leaves `commits` without reaching `base`.

    These are the commits that hkmc2 itself received: a merged PR adds one, whatever its own
    history, and a direct push adds each of its commits. The line misses `base` when hkmc2
    fast-forwards to a merge commit whose first parent comes from another branch."""
    by_sha = {c["sha"]: c for c in commits}
    line = []
    current = sha
    while current != base:
        commit = by_sha.get(current)
        if commit is None or not commit["parents"]:
            return None
        line.append(commit)
        current = commit["parents"][0]["sha"]
    return line[::-1]


def code(text):
    """`text` as a Markdown code span. Commit headlines name annotations such as `@noInline`,
    which GitHub would otherwise render as mentions and notify."""
    fence = "`" * (max((len(run) for run in re.findall("`+", text)), default=0) + 1)
    pad = " " if text.startswith("`") or text.endswith("`") else ""
    return f"{fence}{pad}{text}{pad}{fence}"


def scope(url, base, sha, commits, total):
    """Markdown lines that state which changes the measured range `base...sha` contains."""
    link = f"[`{base[:8]}…{sha[:8]}`]({url}/compare/{base}...{sha})"
    line = first_parent_line(commits, base, sha)
    if line is None:
        return [f"The measured range, {link}, contains {total} commit{'s' if total > 1 else ''}."]
    if len(line) == 1:
        return [f"The baseline is the parent of the measured commit on `hkmc2`, so the measured range, "
                f"{link}, contains no other change."]
    lines = [f"The measured range, {link}, contains {len(line)} commits of `hkmc2`, measured together:", ""]
    for commit in line[:LISTED_COMMITS]:
        headline = commit["commit"]["message"].split("\n", 1)[0].strip()
        lines.append(f"- [`{commit['sha'][:8]}`]({url}/commit/{commit['sha']})"
                     + (f" {code(headline)}" if headline else ""))
    if len(line) > LISTED_COMMITS:
        lines.append(f"- … and {len(line) - LISTED_COMMITS} more, up to the measured commit")
    return lines


def report_push(report, repo, sha, run_id):
    """Post at most once per measured commit, including on workflow retries."""
    rows = regressions(report)
    if not rows:
        return
    base = report["base"]
    path = f"/repos/{repo}"
    # An old workflow run may be retried after a newer measurement was published.
    measured = None if base == sha else range_commits(path, base, sha)
    if measured is None:
        print("Skipping a comparison against a baseline that is not an ancestor.")
        return

    pulls = [p for p in pr_page.api_pages(f"{path}/commits/{sha}/pulls", {})
             if p["merged_at"] and p["base"]["ref"] == "hkmc2" and p["merge_commit_sha"] == sha]
    marker = f"<!-- hkmc2-perf-regression:{sha} -->"
    mentions = ["@LPTK"]
    if len(pulls) == 1:
        pr = pulls[0]
        target = f"{path}/issues/{pr['number']}/comments"
        query = {}
        author = pr["user"]["login"]
        if author.lower() != "lptk" and pr["user"]["type"] == "User":
            mentions.append("@" + author)
    else:
        target = f"{path}/issues"
        query = {"creator": "github-actions[bot]", "state": "all"}

    for item in pr_page.api_pages(target, query):
        if item["user"]["login"] == "github-actions[bot]" and marker in (item["body"] or ""):
            print(f"Already reported in [this run's report]({item['html_url']}).")
            return

    url = f"https://github.com/{repo}"
    body = "\n".join([
        "### Confirmed performance regression on `hkmc2`", "",
        f"{' '.join(mentions)} The worker reproduced the following regressions in "
        f"{report['rounds']} alternating pairs.", "",
        *scope(url, base, sha, *measured), "",
        "| Metric | Baseline | Head | Change |", "|---|---:|---:|---:|", *rows, "",
        "The table shows medians across pairs. Every head measurement exceeded every baseline "
        f"measurement, and the medians differed by more than {compare.THRESHOLD:.0%}.", "",
        f"[Measurement run]({url}/actions/runs/{run_id}) · [Dashboard]({compare.DASHBOARD_URL})",
        "", marker,
    ])
    payload = {"body": body}
    if len(pulls) != 1:
        payload["title"] = f"Performance regression on hkmc2 at {sha[:8]}"
    posted = pr_page.api(target, post=payload)
    print(f"{body}\n\n[GitHub report]({posted['html_url']})")


if __name__ == "__main__":
    report_push(pr_page.load_confirmation(sys.argv[1]), os.environ["GITHUB_REPOSITORY"],
                os.environ["GITHUB_SHA"], os.environ["GITHUB_RUN_ID"])
