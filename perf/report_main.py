#!/usr/bin/env python3
"""Reports timing and memory regressions and JS output growth on a push to hkmc2.

    python3 perf/report_main.py --pr-confirmations
    python3 perf/report_main.py --results <results dir>

Both modes read the pushed commit and the repository from GITHUB_SHA and GITHUB_REPOSITORY, and
call the GitHub API with GH_TOKEN. The PR merged at the pushed commit is the unique merged PR whose
merge commit it is, if any.

With --pr-confirmations, it prints `confirmed=<JSON list>` for GITHUB_OUTPUT: the reproduced
slowdowns and direct size alerts the bot reported on that PR's final commit, which
`perf/confirm.py --regressions-only` then skips.

With --results, it reads <results dir>/confirm.json, written by `perf/confirm.py --regressions-only`,
and the workflow run from GITHUB_RUN_ID. If that file shows reproduced regressions that the PR's
report has not confirmed, it comments on that PR, or opens a tracking issue when there is no such
PR, and prints the report for the job summary.

Run on the trusted hkmc2 push only. The worker records the comparison baseline,
since the dashboard can already contain the new commit when this job runs.
"""

import argparse
from http.client import HTTPException
import json
import os
import re
import statistics
import sys

import compare
import confirm
import pr_page

# The report lists at most this many commits of the measured range; its compare link shows them all.
LISTED_COMMITS = 20


def merged_pr(repo, sha):
    """Identify a unique PR merged into hkmc2 at the tip of this push."""
    pulls = [p for p in pr_page.api_pages(f"/repos/{repo}/commits/{sha}/pulls", {})
             if p["merged_at"] and p["base"]["ref"] == "hkmc2" and p["merge_commit_sha"] == sha]
    return pulls[0] if len(pulls) == 1 else None


def push_marker(sha):
    return f"<!-- hkmc2-perf-regression:{sha} -->"


def previous_reports(repo, sha, pr):
    """Find prior PR confirmations and any notification for this push in one pass."""
    target = f"/repos/{repo}/issues"
    if pr:
        target += f"/{pr['number']}/comments"
        query = {}
    else:
        query = {"creator": "github-actions[bot]", "state": "all"}

    confirmed = set()
    posted = None
    for item in pr_page.api_pages(target, query):
        if (item["user"] or {}).get("login") != "github-actions[bot]":
            continue
        body = item["body"] or ""
        if push_marker(sha) in body:
            posted = item["html_url"]
            if not pr:
                break
        if pr:
            confirmed.update(pr_page.confirmed_regressions(repo, pr, body))
    return target, confirmed, posted


def pr_confirmations(repo, sha):
    """List metrics the worker can omit from this push's rechecks."""
    pr = merged_pr(repo, sha)
    if not pr:
        return set()
    _, confirmed, _ = previous_reports(repo, sha, pr)
    return confirmed


def regressions(report):
    """Return direct size regressions and slowdowns that passed every alternating pair."""
    if not report:
        return {}
    rows = {}
    for metric in report["metrics"]:
        if metric.get("stopped_early") or compare.informational(metric["name"]):
            continue
        if compare.js_size(metric["name"]):
            old, new = metric["base"][0], metric["head"][0]
            if new <= old or not compare.significant(metric["name"], new, old, None):
                continue
            change = (new - old) / old
        else:
            change, reproduced = compare.remeasured(metric, 1)
            if report["rounds"] != confirm.PAIRS or not reproduced:
                continue
            old, new = (statistics.median(metric[key]) for key in ("base", "head"))
        unit = metric["unit"]
        rows[metric["name"]] = (f"| {metric['name']} | {compare.display(old, unit, 2)} | "
                                f"{compare.display(new, unit, 2)} | {change:+.1%} |")
    return rows


def range_commits(path, base, sha):
    """Return the chronological commits and total for an ancestor comparison, or None for
    other comparisons. If pagination fails, return an empty list and the verified total."""
    url = f"{path}/compare/{base}...{sha}?per_page=100"
    first = pr_page.api(f"{url}&page=1")
    if first["status"] != "ahead":
        return None

    # The first page establishes ancestry for these two SHAs. Later pages only
    # supply the first-parent list, so a failure there need not block the alert.
    total = first["total_commits"]
    commits = first["commits"]
    page = 1
    while len(commits) < total:
        page += 1
        try:
            more = pr_page.api(f"{url}&page={page}")
        except (OSError, HTTPException, ValueError) as error:
            print(f"Could not read comparison page {page} ({type(error).__name__}). "
                  "Reporting the total commit count.", file=sys.stderr)
            return [], total
        if not isinstance(more, dict) or more.get("status") != "ahead" or not more.get("commits"):
            return [], total
        commits.extend(more["commits"])
    return commits, total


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

    # The PR publisher can finish while the worker is measuring the merge.
    pr = merged_pr(repo, sha)
    target, confirmed, posted = previous_reports(repo, sha, pr)
    if posted:
        print(f"Already reported in [this run's report]({posted}).")
        return
    for name in confirmed:
        rows.pop(name, None)
    if not rows:
        print("The PR report already confirmed all of these regressions.")
        return

    mentions = ["@LPTK"]
    if pr:
        author = pr["user"]["login"]
        if author.lower() != "lptk" and pr["user"]["type"] == "User":
            mentions.append("@" + author)

    url = f"https://github.com/{repo}"
    notes = []
    if any(not compare.js_size(name) for name in rows):
        notes.append(f"Time and memory show medians across {report['rounds']} alternating pairs. "
                     "Every head measurement exceeded every baseline measurement, and the medians "
                     f"differed by more than {compare.THRESHOLD:.0%}.")
    if any(compare.js_size(name) for name in rows):
        notes.append(f"JS output grew by more than {compare.SIZE_THRESHOLD:.0%} on identical benchmark inputs. "
                     "Sizes use one byte count per revision.")
    body = "\n".join([
        "### Confirmed performance regression on `hkmc2`", "",
        f"{' '.join(mentions)} The worker found the following regressions.", "",
        *scope(url, base, sha, *measured), "",
        "| Metric | Baseline | Head | Change |", "|---|---:|---:|---:|", *rows.values(), "",
        *notes, "",
        f"[Measurement run]({url}/actions/runs/{run_id}) · [Dashboard]({compare.DASHBOARD_URL})",
        "", push_marker(sha),
    ])
    payload = {"body": body}
    if not pr:
        payload["title"] = f"Performance regression on hkmc2 at {sha[:8]}"
    posted = pr_page.api(target, post=payload)
    print(f"{body}\n\n[GitHub report]({posted['html_url']})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--pr-confirmations", action="store_true", help="List known PR regressions for GitHub Actions.")
    mode.add_argument("--results", help="Report new regressions from this results directory.")
    args = parser.parse_args()
    repo, sha = os.environ["GITHUB_REPOSITORY"], os.environ["GITHUB_SHA"]
    if args.pr_confirmations:
        print("confirmed=" + json.dumps(sorted(pr_confirmations(repo, sha))))
    else:
        report_push(pr_page.load_confirmation(args.results), repo, sha, os.environ["GITHUB_RUN_ID"])
