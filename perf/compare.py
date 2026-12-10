#!/usr/bin/env python3
"""Compares the results of a PR with the latest results of hkmc2 on the dashboard.

    python3 perf/compare.py <results dir>            prints a Markdown report
    python3 perf/compare.py --post <PR> <report.md>  posts it on the PR, or updates the earlier one
                                                     (needs GH_TOKEN and GITHUB_REPOSITORY)
"""

import json
import os
import sys
import urllib.request

DATA_URL = "https://hkust-taco.github.io/mlscript-perf/dev/bench/data.js"
DASHBOARD_URL = "https://hkust-taco.github.io/mlscript-perf/dev/bench/"
MARKER = "<!-- mlscript-perf-report -->"
# Changes smaller than this are within the usual noise of the machine.
THRESHOLD = 0.05


def baseline():
    """The latest results of hkmc2, by benchmark name, and the commit they belong to."""
    try:
        with urllib.request.urlopen(DATA_URL, timeout=30) as resp:
            text = resp.read().decode()
    except Exception as e:  # The dashboard may not exist yet.
        print(f"Could not fetch the baseline: {e}", file=sys.stderr)
        return {}, None
    data = json.loads(text[text.index("{"):].rstrip().rstrip(";"))
    values, commit = {}, None
    for entries in data["entries"].values():
        if not entries:
            continue
        latest = entries[-1]
        commit = latest["commit"]
        for bench in latest["benches"]:
            values[bench["name"]] = bench["value"]
    return values, commit


def report(results_dir):
    base, commit = baseline()
    lines = [MARKER, "### Performance", ""]
    if commit:
        lines.append(f"Compared with [`{commit['id'][:8]}`]({commit['url']}), the latest measured commit of `hkmc2`. "
                     f"Lower is better. Changes over {THRESHOLD:.0%} are marked. [Dashboard]({DASHBOARD_URL})")
    else:
        lines.append("No baseline is available yet.")
    lines += ["", "| Benchmark | hkmc2 | This PR | Change |", "|---|---:|---:|---:|"]
    for kind in ("time", "memory"):
        with open(os.path.join(results_dir, f"{kind}.json")) as f:
            for bench in json.load(f):
                name, value, unit = bench["name"], bench["value"], bench["unit"]
                old = base.get(name)
                if old:
                    change = (value - old) / old
                    mark = " ⚠️" if change > THRESHOLD else (" 🚀" if change < -THRESHOLD else "")
                    lines.append(f"| {name} | {old:.1f} {unit} | {value:.1f} {unit} | {change:+.1%}{mark} |")
                else:
                    lines.append(f"| {name} | | {value:.1f} {unit} | |")
    return "\n".join(lines) + "\n"


def api(method, path, body=None):
    req = urllib.request.Request(
        "https://api.github.com" + path, method=method,
        data=json.dumps(body).encode() if body is not None else None,
        headers={"Authorization": f"Bearer {os.environ['GH_TOKEN']}",
                 "Accept": "application/vnd.github+json"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode() or "null")


def post(pr, report_file):
    repo = os.environ["GITHUB_REPOSITORY"]
    with open(report_file) as f:
        body = f.read()
    page = 1
    while True:
        comments = api("GET", f"/repos/{repo}/issues/{pr}/comments?per_page=100&page={page}")
        for c in comments:
            if MARKER in (c.get("body") or ""):
                api("PATCH", f"/repos/{repo}/issues/comments/{c['id']}", {"body": body})
                return
        if len(comments) < 100:
            break
        page += 1
    api("POST", f"/repos/{repo}/issues/{pr}/comments", {"body": body})


if __name__ == "__main__":
    if sys.argv[1] == "--post":
        post(sys.argv[2], sys.argv[3])
    else:
        sys.stdout.write(report(sys.argv[1]))
