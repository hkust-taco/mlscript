#!/usr/bin/env python3
"""Publishes the results of a PR's performance run as a dashboard page, and writes its PR comment.

    python3 perf/pr_page.py --pages <gh-pages checkout> --results <results dir>
        --event <workflow_run event JSON> --out <dir> [--publish]

Finds the PR of the run with the GitHub API (needs GH_TOKEN), then writes, in the checkout of the
`gh-pages` branch of mlscript-perf:

    pr/<PR>/runs.json           the results of every measured commit of the PR
    pr/<PR>/<commit>/           the dashboard of this run: the tested base's history, then the PR's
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
from http.client import HTTPException
import itertools
import json
import math
import os
from pathlib import Path
import re
import shutil
from statistics import median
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
DASHBOARD = os.path.join(os.path.dirname(os.path.abspath(__file__)), "dashboard", "index.html")

NAME = re.compile(r"[A-Za-z0-9 ./()_-]{1,120}")
UNITS = {"time": ("ms", "us"), "memory": ("MB",), "size": ("B",)}
RANGE = re.compile(r"[0-9.]{1,20} \.\. [0-9.]{1,20}")


def validate(results):
    """Checks that `results` (from compare.load_results) has the shape bench.py writes, with names,
    units and ranges that are safe to show in Markdown and HTML, and drops any other field."""
    if not isinstance(results, dict):
        raise ValueError("Expected an object with time and memory measurements")
    clean = {}
    # Comparisons key all three series by name. A duplicate could silently
    # substitute another metric's baseline, even across measurement kinds.
    names = set()
    for kind in compare.KINDS:
        if kind == "size" and kind not in results:
            continue
        benches = results.get(kind)
        if not isinstance(benches, list) or len(benches) > 500:
            raise ValueError(f"{kind}: expected a list of at most 500 benches")
        clean[kind] = []
        for b in benches:
            if not isinstance(b, dict):
                raise ValueError(f"{kind}: expected objects")
            value = b.get("value")
            if not (isinstance(b.get("name"), str) and NAME.fullmatch(b["name"])
                    and b["name"] not in names and b.get("unit") in UNITS[kind]
                    and compare.js_size(b["name"]) == (kind == "size")
                    and isinstance(value, (int, float)) and not isinstance(value, bool)
                    and math.isfinite(value) and value >= 0):
                raise ValueError(f"{kind}: invalid bench {str(b)[:200]!r}")
            names.add(b["name"])
            entry = {"name": b["name"], "unit": b["unit"], "value": value}
            if kind == "size" and not isinstance(value, int):
                raise ValueError("size: expected a JS output size in whole bytes")
            if isinstance(b.get("range"), str) and RANGE.fullmatch(b["range"]):
                entry["range"] = b["range"]
            if isinstance(b.get("extra"), str):
                entry["extra"] = b["extra"][:200]
            clean[kind].append(entry)
    return clean


SHA = re.compile(r"[0-9a-f]{40}")


def verified_base(run, results_dir):
    """Look up the measured merge independently of the worker's choice of baseline."""
    path = Path(results_dir, "checkout.sha")
    if not path.exists():
        # Older jobs did not identify the merge. Neither the PR branch point nor
        # the target's current tip can establish which commit the worker tested.
        print("::warning::No measured merge recorded. Skipping the PR comparison.", file=sys.stderr)
        return None
    sha = path.read_text().strip()
    if not SHA.fullmatch(sha):
        raise ValueError("checkout.sha: expected a full commit SHA")
    repo = run["repository"]["full_name"]
    merge = api(f"/repos/{repo}/git/commits/{sha}")
    parents = [p["sha"] for p in merge["parents"]]
    if merge["sha"] != sha or len(parents) != 2 or parents[1] != run["head_sha"]:
        raise ValueError(f"Measured commit {sha} is not a merge of the workflow run's PR head")
    return parents[0]


def comparison_history(results_dir, run, pages):
    """Return the tested base SHA and any measurements available for it.
    The PR may have been retargeted since checkout, and the dashboard may have advanced."""
    path = Path(results_dir, "pr-base.json")
    if not path.exists():
        # An older worker or a failed comparison can leave only the head results.
        return None, None
    record = json.loads(path.read_text())
    if not isinstance(record, dict) or not isinstance(record.get("sha"), str) or not SHA.fullmatch(record["sha"]):
        raise ValueError("pr-base.json: expected a full base commit SHA")
    sha = record["sha"]
    tested = verified_base(run, results_dir)
    if not tested:
        return None, None
    if sha != tested:
        raise ValueError(f"Worker compared with {sha}, but GitHub reports a merge into {tested}")
    if "results" in record:
        # Construct links from the workflow event. Never use URLs from a PR artifact.
        repo = run["repository"]["full_name"]
        commit = {"id": sha, "url": f"https://github.com/{repo}/commit/{sha}",
                  "timestamp": run["created_at"], "message": "PR base measured in this run"}
        return sha, compare.measured_history(commit, validate(record["results"]))
    data_js = Path(pages, "dev", "bench", "data.js")
    if data_js.exists():
        return sha, compare.history_at(compare.parse_data(data_js.read_text()), sha)
    return sha, None


def validate_confirmation(confirmation):
    """Checks the `confirm.json` that perf/confirm.py writes, and drops any other field."""
    if not isinstance(confirmation, dict) or not isinstance(confirmation.get("base"), str) \
            or not SHA.fullmatch(confirmation["base"]) or not isinstance(confirmation.get("metrics"), list) \
            or len(confirmation["metrics"]) > 500:
        raise ValueError("confirm.json: expected a base commit and a list of metrics")
    rounds = confirmation.get("rounds")
    if not isinstance(rounds, int) or isinstance(rounds, bool) or not 0 < rounds <= 100:
        raise ValueError("confirm.json: expected a number of rounds")

    def samples(xs):
        return (isinstance(xs, list) and 0 < len(xs) <= 100
                and all(isinstance(x, (int, float)) and not isinstance(x, bool) and math.isfinite(x) and x >= 0
                        for x in xs))

    metrics = []
    names = set()
    for m in confirmation["metrics"]:
        if not (isinstance(m, dict) and isinstance(m.get("name"), str) and NAME.fullmatch(m["name"])
                and m["name"] not in names
                and m.get("unit") in (UNITS["size"] if compare.js_size(m["name"]) else UNITS["time"] + UNITS["memory"])
                and samples(m.get("base")) and samples(m.get("head"))
                and len(m["base"]) == len(m["head"])):
            raise ValueError(f"confirm.json: invalid metric {str(m)[:200]!r}")
        names.add(m["name"])
        metric = {k: m[k] for k in ("name", "unit", "base", "head")}
        if compare.js_size(m["name"]):
            if ("stopped_early" in m or len(m["base"]) != 1
                    or not all(isinstance(x, int) for x in m["base"] + m["head"])):
                raise ValueError("confirm.json: expected one byte count per revision")
        elif m.get("stopped_early") is True and rounds > 2 and len(m["base"]) == 2:
            metric["stopped_early"] = True
        elif "stopped_early" in m or len(m["base"]) != rounds:
            raise ValueError("confirm.json: invalid number of pairs or early stop")
        metrics.append(metric)
    return {"base": confirmation["base"], "rounds": rounds, "metrics": metrics}


def load_confirmation(results_dir):
    """The validated timing rechecks and direct push size alerts, if any."""
    path = os.path.join(results_dir, "confirm.json")
    if not os.path.exists(path):
        return None
    with open(path) as f:
        return validate_confirmation(json.load(f))


def api(path, *, post=None):
    req = urllib.request.Request(
        "https://api.github.com" + path,
        data=None if post is None else json.dumps(post).encode(),
        headers={"Authorization": f"Bearer {os.environ['GH_TOKEN']}", "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json"})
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


def pr_data(history, runs, pr, base_commit, ranges):
    """Build the dashboard data with recent hkmc2 history and the comparison baseline, followed
    by the PR's runs marked with `"pr": true`."""
    entries = {}
    for kind in compare.KINDS:
        name = kind.title()
        series = (history or {}).get("entries", {}).get(name, [])
        if not series and not any(kind in r["benches"] for r in runs):
            continue
        hk = series[-HISTORY:]
        # After a stretch of partial publications the baseline can lie outside one series' window.
        if base_commit and len(series) > HISTORY and not any(e["commit"]["id"] == base_commit["id"] for e in hk):
            for entry in reversed(series):
                if entry["commit"]["id"] == base_commit["id"]:
                    hk.insert(0, entry)
                    break
        entries[name] = hk + [{"commit": r["commit"], "date": r["date"], "pr": True, "benches": r["benches"][kind]}
                              for r in runs if kind in r["benches"]]
    return {"lastUpdate": int(time.time() * 1000), "entries": entries,
            "pr": {"number": pr["number"], "title": pr["title"], "url": pr["html_url"],
                   "base": base_commit and base_commit["id"], "noiseRanges": ranges, "home": compare.DASHBOARD_URL}}


def write_page(directory, data):
    os.makedirs(directory, exist_ok=True)
    shutil.copyfile(DASHBOARD, os.path.join(directory, "index.html"))
    with open(os.path.join(directory, "data.js"), "w") as f:
        f.write("window.BENCHMARK_DATA = " + json.dumps(data, separators=(",", ":"), ensure_ascii=False) + ";\n")


def pr_commit_url(repo, pr, sha):
    return f"https://github.com/{repo}/pull/{pr['number']}/commits/{sha}"


def comment_heading(commit):
    return f"### Performance of [`{commit['id'][:8]}`]({commit['url']})"


def confirmed_regressions(repo, pr, body):
    """Read the slowdowns a bot comment reported as reproduced on the PR's final commit."""
    sha = pr["head"]["sha"]
    url = pr_commit_url(repo, pr, sha)
    lines = body.splitlines()
    if not lines or lines[0] != comment_heading({"id": sha, "url": url}):
        return set()

    # Read the published table so this works for existing reports too. For timing
    # and memory a warning alone can mean the recheck never ran. Mixed runs include
    # a pair count. Size warnings come from a single comparison.
    names = set()
    for line in lines:
        if not (line.startswith("| ") and line.endswith(" |")):
            continue
        cells = line[2:-2].split(" | ")
        if (len(cells) == 4 and NAME.fullmatch(cells[0]) and compare.js_size(cells[0])
                and re.fullmatch(r"\+\d+\.\d% ⚠️", cells[3])):
            names.add(cells[0])
        if len(cells) != 5:
            continue
        name, _, _, change, recheck = cells
        if (NAME.fullmatch(name) and change.startswith("+")
                and re.fullmatch(r"\+\d+\.\d% \(reproduced(?:, \d+ pairs)?\)", recheck)):
            names.add(name)
    return names


def metric_row(bench, old, change, marked):
    """Render the initial comparison so a recheck can be appended in the last column."""
    u = bench["unit"]
    return (f"| {bench['name']} | {compare.display(old, u, 1)} | {compare.display(bench['value'], u, 1)} | "
            f"{change:+.1%}{compare.mark(change, marked)} |")


def base_change(tested, ref, repo):
    """Describe a difference between the tested base and the current target branch, if known."""
    if not tested:
        return None
    # The PR's base.sha can name the branch point even when the target has advanced.
    # Only the live ref tells us where that branch points at publication.
    try:
        tip = api(f"/repos/{repo}/git/ref/heads/{urllib.parse.quote(ref)}")["object"]["sha"]
    except (OSError, HTTPException, ValueError) as error:
        # A deleted branch or a failed lookup doesn't invalidate the measured comparison.
        print(f"Could not check the PR target branch ({type(error).__name__}).", file=sys.stderr)
        return None
    if tested == tip:
        return None
    return {"tested": tested, "ref": ref, "tip": tip}


def base_warning(change, repo):
    """Warn when the PR targets a different commit at publication, even without baseline measurements."""
    tested, ref, tip = change["tested"], change["ref"], change["tip"]
    # Git allows backticks in branch names. Keep the whole ref inside one Markdown code span.
    fence = "`" * (1 + max(map(len, re.findall(r"`+", ref)), default=0))
    branch = f"{fence} {ref} {fence}" if "`" in ref else f"`{ref}`"
    url = f"https://github.com/{repo}/commit"
    return (f"> [!WARNING]\n> **The PR base changed.** This run used [`{tested[:8]}`]({url}/{tested}). "
            f"At publication, {branch} pointed to [`{tip[:8]}`]({url}/{tip}).")


def comment(results, base, base_commit, ranges, confirmation, commit, page_url, run_url, warning):
    """A short Markdown summary of the run, linking its page. `ranges` are the noise ranges of the
    metrics on hkmc2 (see compare.noise_ranges), and `confirmation` is the validated output of
    perf/confirm.py, or None."""
    lines = [comment_heading(commit), ""]
    if warning:
        lines += [warning, ""]
    if not base_commit:
        lines.append("Measurements for the tested PR base are unavailable. No comparison was made.")
    else:
        measured = base_commit.get("measured")
        base_label = "PR base" if measured else "hkmc2"
        target = "the PR base" if measured else "`hkmc2`"
        means = compare.geomean_changes(results, base)
        labels = (("time", "times"), ("memory", "memory"), ("size", "JS output size"))
        parts = [f"{label} {means[kind]:+.1%}" for kind, label in labels
                 if means[kind] is not None]
        lines.append(f"Compared with {target} at [`{base_commit['id'][:8]}`]({base_commit['url']}).")
        if measured:
            lines.append("The runner measured this base in the same job. No historical noise range applies.")
        if parts:
            lines.append(f"Geometric means excluding {compare.EXCLUSIONS} — " + ", ".join(parts) + ". Lower is better.")
        changes = list(compare.changes(results, base, ranges))
        big = sorted((c for c in changes if c[3] and not compare.js_size(c[0]["name"])), key=lambda c: -abs(c[2]))
        sizes = [c for c in changes if c[3] and compare.js_size(c[0]["name"])]
        criterion = compare.criterion(results, base, ranges)
        if not compare.noise_coverage(results, base, ranges)[1]:
            lines += ["", "No eligible timing or memory metric had a matching baseline."]
        elif not big:
            # A size table below says nothing about time and memory. State their outcome in every report.
            subject = "timing or memory metric" if results.get("size") else "metric"
            lines += ["", f"No {subject} changed {criterion}."]
        else:
            lines.append("")
            shown = big[:compare.MAX_FLAGS]
            # Only the CI sampling plan can certify a change. Shorter local runs
            # can have completely separated samples by chance.
            samples = {}
            if (confirmation and confirmation["base"] == base_commit["id"]
                    and confirmation["rounds"] == compare.PAIRS):
                samples = {m["name"]: m for m in confirmation["metrics"]}
            again = {}
            for b, _, change, _ in shown:
                metric = samples.get(b["name"])
                # A short run is conclusive only when its samples already rule
                # out separation in the direction flagged by this report.
                if (metric and metric["unit"] == b["unit"]
                        and not (metric.get("stopped_early") and compare.separated(metric, change))):
                    again[b["name"]] = compare.remeasured(metric, change)
            lines.append(f"{len(big)} metric{'s' if len(big) > 1 else ''} changed {criterion}"
                         + (f"; the {len(shown)} largest:" if len(big) > len(shown) else ":"))
            header = ["", f"| Metric | {base_label} | This PR | Change | Measured again |", "|---|---:|---:|---:|---:|"]
            if again:
                reproduced = sum(1 for _, confirmed in again.values() if confirmed)
                which = "It was" if len(big) == 1 else "All were" if len(again) == len(big) else \
                    f"The {len(again)} largest were" if len(again) == len(shown) else f"{len(again)} of them were"
                early = any(samples[name].get("stopped_early") for name in again)
                times = "" if early else f" {confirmation['rounds']} times"
                lines += ["", f"{which} measured again{times}, alternating with {target} in the same job. "
                          f"{reproduced} of {len(again)} reproduced the change."]
                lines += header
            else:
                lines += ["", f"| Metric | {base_label} | This PR | Change |", "|---|---:|---:|---:|"]
            rechecked = list(again)
            for bench, old, change, _ in shown:
                if bench["name"] in again:
                    ab, confirmed = again[bench["name"]]
                    metric = samples[bench["name"]]
                    outcome = "reproduced" if confirmed else "not reproduced"
                    if metric.get("stopped_early"):
                        outcome += ", stopped after 2 pairs"
                    elif early:
                        outcome += f", {confirmation['rounds']} pairs"
                    lines.append(f"{metric_row(bench, old, change, confirmed)} {ab:+.1%} ({outcome}) |")
                else:
                    lines.append(metric_row(bench, old, change, True) + (" |" if again else ""))

            # The same steps can confirm metrics below the initial threshold or outside
            # the top five. Keep these separate from the count of flags above.
            selected = {b["name"] for b, _, _, _ in shown}
            extra = []
            for bench, old, change, _ in changes:
                name = bench["name"]
                metric = samples.get(name)
                if (not metric or name in selected or not compare.confirmable(name, change)
                        or metric.get("stopped_early") or metric["unit"] != bench["unit"]):
                    continue
                ab, confirmed = compare.remeasured(metric, change)
                if confirmed:
                    extra.append(f"{metric_row(bench, old, change, True)} {ab:+.1%} (reproduced) |")
                    rechecked.append(name)
            if extra:
                lines += ["", f"**Also confirmed in the same {confirmation['rounds']} pairs**"] + header + extra
            if rechecked:
                lines += ["", "<details><summary>Paired measurements behind “Measured again”</summary>", "",
                          "Each pair measures both revisions. The percentage compares their medians. "
                          f"Reproduction requires a change greater than {compare.THRESHOLD:.0%} and every PR "
                          "sample beyond every base sample in the original direction. The magnitude can differ."]
                lines += ["", f"| Metric | Pairs | {base_label} median | PR median |", "|---|---:|---:|---:|"]
                for name in rechecked:
                    metric = samples[name]
                    unit = metric["unit"]
                    lines.append(f"| {name} | {len(metric['base'])} | {median(metric['base']):.4g} {unit} | "
                                 f"{median(metric['head']):.4g} {unit} |")
                lines += ["", "</details>"]
        if sizes:
            lines += ["", f"**JS output size changes over {compare.SIZE_THRESHOLD:.0%}**",
                      "", f"| Metric | {base_label} | This PR | Change |", "|---|---:|---:|---:|"]
            lines.extend(metric_row(b, old, change, True) for b, old, change, _ in sizes)
        elif means["size"] is not None:
            lines += ["", f"No JS output size changed by more than {compare.SIZE_THRESHOLD:.0%}."]
        for note in compare.comparison_notes(results, base, base_commit, ranges):
            lines += ["", note]
    lines += ["", f"**[Dashboard of this run]({page_url})** · [Measurement run]({run_url})"]
    return "\n".join(lines) + "\n"


def write_report(pages, out, results, confirmation, run, pr, commit, results_dir):
    """Write the PR pages, comment and summary against the tested base."""
    tested, history = comparison_history(results_dir, run, pages)
    repo = run["repository"]["full_name"]
    change = base_change(tested, pr["base"]["ref"], repo)
    warning = base_warning(change, repo) if change else ""
    base, base_commit = compare.baseline(history, results)
    ranges = compare.noise_ranges(history, base_commit, results)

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

    data = pr_data(history, runs, pr, base_commit, ranges)
    if change:
        data["pr"]["baseChange"] = change
    run_dir = commit["id"][:8]
    write_page(os.path.join(pr_dir, run_dir), data)
    write_page(pr_dir, data)

    page_url = f"{compare.PAGES_URL}pr/{pr['number']}/{run_dir}/"
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "pr"), "w") as f:
        f.write(str(pr["number"]))
    with open(os.path.join(out, "comment.md"), "w") as f:
        f.write(comment(results, base, base_commit, ranges, confirmation, commit, page_url, run["html_url"], warning))
    with open(os.path.join(out, "summary.md"), "w") as f:
        f.write(f"### Performance of PR #{pr['number']} at `{commit['id'][:8]}`\n\n[Dashboard of this run]({page_url})\n\n")
        if warning:
            f.write(warning + "\n\n")
        f.write(compare.table(results, base, base_commit, ranges))


def main():
    p = argparse.ArgumentParser()
    for a in ("pages", "results", "event", "out"):
        p.add_argument("--" + a, required=True)
    p.add_argument("--publish", action="store_true", help="commit and push the pages to origin/gh-pages")
    args = p.parse_args()

    results = validate(compare.load_results(args.results))
    confirmation = load_confirmation(args.results)
    with open(args.event) as f:
        run = json.load(f)["workflow_run"]
    pr = find_pr(run)
    if pr is None:
        sys.exit(f"Cannot identify a unique PR for {run['html_url']}.")
    repo = run["repository"]["full_name"]
    c = api(f"/repos/{repo}/commits/{run['head_sha']}")
    commit = {"id": c["sha"], "message": c["commit"]["message"], "timestamp": c["commit"]["committer"]["date"],
              "url": pr_commit_url(repo, pr, c["sha"])}

    git = ["git", "-C", args.pages]
    for attempt in range(5):
        if attempt:
            # perf.yml can publish a new hkmc2 baseline between our checkout and push. Build the
            # next report on the remote tip so its pages, comment and summary all use that history.
            time.sleep(attempt * 5)
            subprocess.run([*git, "fetch", "origin", "refs/heads/gh-pages"], check=True)
            subprocess.run([*git, "checkout", "--detach", "FETCH_HEAD"], check=True)
            # The target branch can advance or change during a publication retry.
            pr = api(f"/repos/{repo}/pulls/{pr['number']}")
        write_report(args.pages, args.out, results, confirmation, run, pr, commit, args.results)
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
