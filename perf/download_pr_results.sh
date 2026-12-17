#!/usr/bin/env bash
set -euo pipefail

# A successful lookup can be empty for a skipped benchmark. Keep the assignment separate
# from the empty-result check so a failing gh command propagates its exit status.
artifact_ids=$(gh api --paginate "repos/$GITHUB_REPOSITORY/actions/runs/$RUN_ID/artifacts" \
  --jq '.artifacts[] | select(.name == "perf-results") | .id')
if [[ -z "$artifact_ids" ]]; then
  echo "The run has no results."
  exit 0
fi
gh run download "$RUN_ID" --repo "$GITHUB_REPOSITORY" --name perf-results --dir "$RUNNER_TEMP/results"
echo "found=true" >> "$GITHUB_OUTPUT"
