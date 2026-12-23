# Resolution of PR #52 merge conflicts

Merged `origin/main` (d4e4329, includes #47 WP-C and #50 WP-A3) into `wp-h2-ht-fstrips` (merge commit a293dc1, no rebase or force-push).

## Conflicted files
- `scripts/debts.txt`: the only textual conflict. Both sides had appended a comment block at the end. Resolution: kept both, with #52's WP-H2a block first and main's "Merge with main (WP-H1, #44)" line after it. No counts were edited.

## Auto-merged without conflict (checked)
- `Iut.lean`: the imports from both sides are present. `scripts/check_root_imports.sh` exits 0.
- `Plans/MR30Phase1.md`: #52's wording is kept (the D-part only of the NF-bridge, not Cor 5.6 (ii)). #47's WP-C/WP-C2 entries are kept.

## Debt counts
`scripts/shell_lint.sh --debts` exits 0 and flags nothing, so no count in `scripts/debts.txt` was changed.

No Lean declarations were changed.
