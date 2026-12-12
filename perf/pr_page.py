#!/usr/bin/env python3
"""Publishes the results of a PR's performance run as a dashboard page, and writes its PR comment.

    python3 perf/pr_page.py --pages <gh-pages checkout> --results <results dir>
        --event <workflow_run event JSON> --out <dir> [--publish]

Finds the PR of the run with the GitHub API (needs GH_TOKEN), then writes, in the checkout of the
`gh-pages` branch of mlscript-perf:

    pr/<PR>/runs.json           the results of every measured commit of the PR
    pr/<PR>/<commit>/           the dashboard of this run: the latest hkmc2 history, then the PR's
                                runs up to this one; it stays as it is after later runs
    pr/<PR>/                    the same dashboard, updated by every run of the PR

and, in <out>, `pr` (the PR number), `comment.md` (a summary linking the page of this run) and
`summary.md` (every metric, for the job summary). The pages of a PR are kept after it closes, as a
record of how its commits performed.

With --publish, use a dedicated gh-pages checkout with a Git committer identity and push access
to origin. A rejected push retries the report against the updated dashboard history.

The results come from a run of the PR's code, which may come from a fork, so they are validated
here and only ever handled as data.
"""

import argparse
import itertools
import json
import math
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.parse
import urllib.request

import compare

# The number of recent hkmc2 results copied into each page, plus the baseline if it is older.
# Every run writes a page that is kept, so this bounds the growth of the gh-pages branch;
# it matches the number of commits the dashboard shows by default.
HISTORY = 50
# The number of changes over the threshold listed in the PR comment; the page lists all of them.
COMMENT_CHANGES = 5
DASHBOARD = os.path.join(os.path.dirname(os.path.abspath(__file__)), "dashboard", "index.html")

NAME = re.compile(r"[A-Za-z0-9 ./()_-]{1,120}")
UNIT = re.compile(r"[A-Za-z%]{1,8}")
RANGE = re.compile(r"[0-9.]{1,20} \.\. [0-9.]{1,20}")


def validate(results):
    """Checks that `results` (from compare.load_results) has the shape bench.py writes, with names,
    units and ranges that are safe to show in Markdown and HTML, and drops any other field."""
    clean = {}
    for kind in ("time", "memory"):
        benches = results.get(kind)
        if not isinstance(benches, list) or len(benches) > 500:
            raise ValueError(f"{kind}: expected a list of at most 500 benches")
        clean[kind] = []
        for b in benches:
            if not isinstance(b, dict):
                raise ValueError(f"{kind}: expected objects")
            value = b.get("value")
            if not (isinstance(b.get("name"), str) and NAME.fullmatch(b["name"])
                    and isinstance(b.get("unit"), str) and UNIT.fullmatch(b["unit"])
                    and isinstance(value, (int, float)) and not isinstance(value, bool)
                    and math.isfinite(value) and value >= 0):
                raise ValueError(f"{kind}: invalid bench {str(b)[:200]!r}")
            entry = {"name": b["name"], "unit": b["unit"], "value": value}
            if isinstance(b.get("range"), str) and RANGE.fullmatch(b["range"]):
                entry["range"] = b["range"]
            if isinstance(b.get("extra"), str):
                entry["extra"] = b["extra"][:200]
            clean[kind].append(entry)
    return clean


def api(path):
    req = urllib.request.Request(
        "https://api.github.com" + path,
        headers={"Authorization": f"Bearer {os.environ['GH_TOKEN']}", "Accept": "application/vnd.github+json"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode())


def api_pages(path, params):
    """Yield all results of a paginated GitHub list endpoint."""
    for page in itertools.count(1):
        query = urllib.parse.urlencode({**params, "per_page": 100, "page": page})
        items = api(f"{path}?{query}")
        yield from items
        if len(items) < 100:
            return


def find_pr(run):
    """Return the PR identified by GitHub's workflow run, or None if its destination is uncertain."""
    repo = run["repository"]
    path = f"/repos/{repo['full_name']}"
    if run["pull_requests"]:
        associated = [p for p in run["pull_requests"] if p["base"]["repo"]["id"] == repo["id"]]
        if len(associated) == 1:
            return api(f"{path}/pulls/{associated[0]['number']}")
        return None

    # GitHub can omit the association for forks. Include closed PRs: the same branch can be
    # reused or target several bases, and the run can finish after its original PR closes.
    source = run["head_repository"]
    if not source:
        return None
    head = f"{source['owner']['login']}:{run['head_branch']}"
    pulls = api_pages(f"{path}/pulls", {"head": head, "state": "all", "sort": "created", "direction": "asc"})
    pr = None
    for candidate in pulls:
        if candidate["created_at"] > run["created_at"]:
            break
        if candidate["closed_at"] and candidate["closed_at"] < run["created_at"]:
            continue
        if (candidate["head"]["repo"] or {}).get("id") != source["id"] or candidate["head"]["ref"] != run["head_branch"]:
            continue
        if pr is not None:
            return None
        pr = candidate
    if pr is None:
        return None
    if pr["head"]["sha"] == run["head_sha"]:
        return pr
    # A push can advance the head while the benchmark runs. Require independent confirmation
    # that the measured commit belongs to this PR before writing its page and comment.
    commit_pulls = api_pages(f"{path}/commits/{run['head_sha']}/pulls", {})
    if any(p["number"] == pr["number"] for p in commit_pulls):
        return pr
    return None


def pr_data(history, runs, pr, base_commit):
    """Build the dashboard data with recent hkmc2 history and the comparison baseline, followed
    by the PR's runs marked with `"pr": true`."""
    entries = {}
    for name, kind in (("Time", "time"), ("Memory", "memory")):
        series = (history or {}).get("entries", {}).get(name, [])
        hk = series[-HISTORY:]
        # After a stretch of partial publications the baseline can lie outside one series' window.
        if base_commit and len(series) > HISTORY and not any(e["commit"]["id"] == base_commit["id"] for e in hk):
            for entry in reversed(series):
                if entry["commit"]["id"] == base_commit["id"]:
                    hk.insert(0, entry)
                    break
        entries[name] = hk + [{"commit": r["commit"], "date": r["date"], "pr": True, "benches": r["benches"][kind]}
                              for r in runs]
    return {"lastUpdate": int(time.time() * 1000), "entries": entries,
            "pr": {"number": pr["number"], "title": pr["title"], "url": pr["html_url"],
                   "base": base_commit and base_commit["id"], "home": compare.DASHBOARD_URL}}


def write_page(directory, data):
    os.makedirs(directory, exist_ok=True)
    shutil.copyfile(DASHBOARD, os.path.join(directory, "index.html"))
    with open(os.path.join(directory, "data.js"), "w") as f:
        f.write("window.BENCHMARK_DATA = " + json.dumps(data, separators=(",", ":"), ensure_ascii=False) + ";\n")


def comment(results, base, base_commit, commit, page_url, run_url):
    """A short Markdown summary of the run, linking its page."""
    lines = [f"### Performance of [`{commit['id'][:8]}`]({commit['url']})", ""]
    if not base_commit:
        lines.append("No `hkmc2` results are available to compare with yet.")
    else:
        means = compare.geomean_changes(results, base)
        parts = [f"{label} {means[kind]:+.1%}{compare.mark(means[kind])}"
                 for kind, label in (("time", "times"), ("memory", "memory")) if means[kind] is not None]
        lines.append(f"Compared with `hkmc2` at [`{base_commit['id'][:8]}`]({base_commit['url']}): "
                     + ", ".join(parts) + " (geometric means; lower is better).")
        big = sorted((c for c in compare.changes(results, base) if c[2] is not None and abs(c[2]) > compare.THRESHOLD),
                     key=lambda c: -abs(c[2]))
        lines.append("")
        if not big:
            lines.append(f"No metric changed by more than {compare.THRESHOLD:.0%}.")
        else:
            shown = big[:COMMENT_CHANGES]
            lines.append(f"{len(big)} metric{'s' if len(big) > 1 else ''} changed by more than {compare.THRESHOLD:.0%}"
                         + (f"; the {len(shown)} largest:" if len(big) > len(shown) else ":"))
            lines += ["", "| Metric | hkmc2 | This PR | Change |", "|---|---:|---:|---:|"]
            for bench, old, change in shown:
                u = bench["unit"]
                lines.append(f"| {bench['name']} | {old:.1f} {u} | {bench['value']:.1f} {u} | {change:+.1%}{compare.mark(change)} |")
    lines += ["", f"**[Dashboard of this run]({page_url})** · [Measurement run]({run_url})"]
    return "\n".join(lines) + "\n"


def write_report(pages, out, results, run, pr, commit):
    """Write the PR pages, comment and summary against the history in this gh-pages checkout."""
    data_js = os.path.join(pages, "dev", "bench", "data.js")
    history = None
    if os.path.exists(data_js):
        with open(data_js) as f:
            history = compare.parse_data(f.read())
    base, base_commit = compare.baseline(history)

    pr_dir = os.path.join(pages, "pr", str(pr["number"]))
    runs_json = os.path.join(pr_dir, "runs.json")
    runs = []
    if os.path.exists(runs_json):
        with open(runs_json) as f:
            runs = json.load(f)
    # A run of a commit measured before (a rerun) replaces its earlier results.
    runs = [r for r in runs if r["commit"]["id"] != commit["id"]]
    runs.append({"commit": commit, "date": int(time.time() * 1000), "benches": results})
    os.makedirs(pr_dir, exist_ok=True)
    with open(runs_json, "w") as f:
        json.dump(runs, f, separators=(",", ":"), ensure_ascii=False)

    data = pr_data(history, runs, pr, base_commit)
    run_dir = commit["id"][:8]
    write_page(os.path.join(pr_dir, run_dir), data)
    write_page(pr_dir, data)

    page_url = f"{compare.PAGES_URL}pr/{pr['number']}/{run_dir}/"
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "pr"), "w") as f:
        f.write(str(pr["number"]))
    with open(os.path.join(out, "comment.md"), "w") as f:
        f.write(comment(results, base, base_commit, commit, page_url, run["html_url"]))
    with open(os.path.join(out, "summary.md"), "w") as f:
        f.write(f"### Performance of PR #{pr['number']} at `{commit['id'][:8]}`\n\n[Dashboard of this run]({page_url})\n\n"
                + compare.table(results, base, base_commit))


def main():
    p = argparse.ArgumentParser()
    for a in ("pages", "results", "event", "out"):
        p.add_argument("--" + a, required=True)
    p.add_argument("--publish", action="store_true", help="commit and push the pages to origin/gh-pages")
    args = p.parse_args()

    results = validate(compare.load_results(args.results))
    with open(args.event) as f:
        run = json.load(f)["workflow_run"]
    pr = find_pr(run)
    if pr is None:
        sys.exit(f"Cannot identify a unique PR for {run['html_url']}.")
    repo = run["repository"]["full_name"]
    c = api(f"/repos/{repo}/commits/{run['head_sha']}")
    commit = {"id": c["sha"], "message": c["commit"]["message"], "timestamp": c["commit"]["committer"]["date"],
              "url": f"https://github.com/{repo}/pull/{pr['number']}/commits/{c['sha']}"}

    git = ["git", "-C", args.pages]
    for attempt in range(5):
        if attempt:
            # perf.yml can publish a new hkmc2 baseline between our checkout and push. Build the
            # next report on the remote tip so its pages, comment and summary all use that history.
            time.sleep(attempt * 5)
            subprocess.run([*git, "fetch", "origin", "refs/heads/gh-pages"], check=True)
            subprocess.run([*git, "checkout", "--detach", "FETCH_HEAD"], check=True)
        write_report(args.pages, args.out, results, run, pr, commit)
        if not args.publish:
            return
        subprocess.run([*git, "add", "pr"], check=True)
        subprocess.run([*git, "commit", "-m", f"Add the results of PR #{pr['number']} at {commit['id']}"], check=True)
        push = subprocess.run([*git, "push", "origin", "HEAD:refs/heads/gh-pages"])
        if push.returncode == 0:
            return
    sys.exit("Could not push the PR report to gh-pages after five attempts.")


if __name__ == "__main__":
    main()
