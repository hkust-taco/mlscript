"""Report a push's confirmed regressions on its merged PR, or in one tracking issue.

Run on the trusted hkmc2 push only. The baseline comes from the paired measurements,
since the dashboard can already contain the new commit when this job runs.
"""

import argparse
import json
import os
import statistics

import compare
import confirm
import pr_page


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
    """Return the metrics that passed every pair in the direction of a slowdown."""
    if not report or report["rounds"] != confirm.PAIRS:
        return {}
    rows = {}
    for metric in report["metrics"]:
        if metric.get("stopped_early") or compare.informational(metric["name"]):
            continue
        change, reproduced = compare.remeasured(metric, 1)
        if reproduced:
            old, new = (statistics.median(metric[key]) for key in ("base", "head"))
            rows[metric["name"]] = (f"| {metric['name']} | {old:.2f} {metric['unit']} | "
                                    f"{new:.2f} {metric['unit']} | {change:+.1%} |")
    return rows


def report_push(report, repo, sha, run_id):
    """Post at most once per measured commit, including on workflow retries."""
    rows = regressions(report)
    if not rows:
        return
    base = report["base"]
    path = f"/repos/{repo}"
    # An old workflow run may be retried after a newer measurement was published.
    if base == sha or pr_page.api(f"{path}/compare/{base}...{sha}?per_page=1")["status"] != "ahead":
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
    body = "\n".join([
        "### Confirmed performance regression on `hkmc2`", "",
        f"{' '.join(mentions)} The worker reproduced the following regressions in "
        f"{report['rounds']} alternating pairs. The comparison covers "
        f"[{base[:8]}…{sha[:8]}]({url}/compare/{base}...{sha}) and may include multiple changes.", "",
        "| Metric | Baseline | Head | Change |", "|---|---:|---:|---:|", *rows.values(), "",
        "The table shows medians across pairs. Every head measurement exceeded every baseline "
        "measurement, and the medians differed by more than 5%.", "",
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
