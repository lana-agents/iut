#!/usr/bin/env bash
set -euo pipefail

# $HOME is read-only in this sandbox, so keep lake's cache dir inside the repo.
export XDG_CACHE_HOME="$PWD/.cache-home"

# scripts/check_comparator_signature.sh sorts with LC_ALL=C but then pipes into
# `comm`, which inherits the ambient locale and reports "not in sorted order"
# under any non-C collation. Pin the collation for the whole run.
export LC_ALL=C

# Verify the worktree is clean
if ! [ -z "$(git status --porcelain)" ]; then
  echo "The working tree is not clean. Commit changes or discard if temporary."
  exit 1
fi

# Verify all .lean files are imported (`lake exe mk_all --check` for `Iut` and `Iut4Sec1`,
# after stripping the copyright header of the root file; also run in CI).
./scripts/check_root_imports.sh Iut Iut4Sec1

# Fetch build cache
lake exe cache get

# Verify everything builds, with warnings as errors (as in CI).
lake build --wfail

# Shell lint (multiradial roadmap, MR0, criterion (L1)): the Prop fields of structures in the
# import closure of `Iut`, compared with scripts/shell_lint_allowlist.txt. A ratchet: it reports
# the recorded baseline and fails only on a Prop field that is not in the allowlist.
./scripts/shell_lint.sh --ratchet

# Comparator pair (the main theorem): the public declarations of Challenge and Solution
# must match, and the config must list exactly the shared theorem.
./scripts/check_comparator_signature.sh

# Tracked-path, credential, and .pi source checks.
./scripts/audit_trust.sh

# Axiom audit of the libraries and of the theorem exported by Solution, and the audit of the
# challenge's trusted import closure (statement-only, sorry-free). This is what catches an
# accidental `sorry` now that `warn.sorry = false` is set in the lakefile:
# a sorried theorem shows up here as `sorryAx`.
./scripts/audit_axioms.sh
