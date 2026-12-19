# Resolution of PR #23 merge conflicts

Merged `origin/main` into `wave3-MR23-constmult` (merge commit `f44060a`, head was `5475e64`; no rebase, no force-push).

## Conflicted files
- `Iut/Multiradial/ROADMAP.md` (only one): both sides appended a bullet to the end of the appendix (PR #23's "MR23, step 3 (wave 3, MR23c)" and main's "MR10 T7, step 1 (wave 3)"). Resolved by keeping both bullets, dropping only the conflict markers.

## Auto-merged without conflict
`Iut.lean` (imports from both sides kept). `scripts/debts.txt` and the allowlist did not conflict.

## Debt counts
`scripts/shell_lint.sh --debts` reports no flagged counts after the merge, so `scripts/debts.txt` is unchanged.

## CI
Lean Action CI on `f44060a` (run 50517193087): success. PR reports MERGEABLE. No Lean declarations were changed.
