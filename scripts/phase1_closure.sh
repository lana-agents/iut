#!/usr/bin/env bash
# Closure report for Iut.Multiradial.thm311 (MR30 Phase I, WP-30b).
#
# Usage: scripts/phase1_closure.sh [OUTPUT]
#   OUTPUT  the Markdown report (default: Plans/Phase1Closure.md)
#
# Needs the build of Iut.Multiradial.Thm311 (e.g. scripts/fetch-lake-cache.sh, then
# `lake build Iut.Multiradial.Thm311`). Runs scripts/Phase1Closure.lean, which computes the
# statement closure and the full closure of thm311, its logical foundations, the debts of
# scripts/debts.txt it reaches and the model-layer definitions it uses.

set -euo pipefail

repo_root="$(git rev-parse --show-toplevel)"
cd "$repo_root"

output="${1:-Plans/Phase1Closure.md}"
PHASE1_CLOSURE_OUTPUT="$output" PHASE1_CLOSURE_DEBTS="scripts/debts.txt" \
  lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false scripts/Phase1Closure.lean
echo "phase1_closure: wrote $output"
