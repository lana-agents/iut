# PR #39 merge resolution (merge of origin/main d4e4329 into mr1-genuine-thetadata 91ea73c)

Merge commit: 2d65146 (no rebase, no force-push).

## Conflicted files
- `Iut/Multiradial/ROADMAP.md` — the only conflict. Both sides appended an entry at the same place in the appendix
  (PR #39: "MR1 (2026-12-21) ... hcore discharged"; main: "MR30 Phase I, WP-S ..."). Resolved by keeping both entries, no text changed.

## Auto-merged without conflict (checked)
- `scripts/debts.txt`, `scripts/shell_lint_allowlist.txt` — both sides' lines are present.
- `Iut.lean` was not touched by the merge; `scripts/check_root_imports.sh` passes.
- `Comparator/` and `CheckDecls.lean` are identical to main.

## Debt counts
`scripts/shell_lint.sh --debts` reports nothing flagged after the merge ("named debts checked against scripts/debts.txt").
No count in `scripts/debts.txt` was changed. No Lean declaration was changed.

## CI
See the PR for the CI run on head 2d65146.
