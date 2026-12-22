# PR #42 (wp-s-phase1-switch) — merge-conflict resolution

Merged `origin/main` (0aea707, includes #40, #43, #45, #48) into `wp-s-phase1-switch` (was bd36bb2) as a merge commit ; main then moved to 8b0b88e (#44, WP-H1), so a second merge commit followed (final head 28ea242); no rebase, no force-push.

## Files that conflicted
- `Iut/Multiradial/ROADMAP.md`: the only textual conflict. Both sides appended a bullet at the end of the appendix (WP-S on the PR side, WP-A2 on main). Resolved by keeping both bullets, unchanged.

- `scripts/debts.txt` (second merge, with #44): both sides appended trailing comment blocks at the end of the file. Resolved by keeping both (WP-S block, then WP-H1 block).

## Auto-merged without conflict (checked; `scripts/debts.txt` was auto-merged in the first merge)
- `Plans/MR30Phase1.md`, `Iut.lean`: git merged them cleanly, with both sides kept. No Lean declarations were changed.

## Debt counts
- `scripts/shell_lint.sh --debts` passes on the merged tree, with no flagged counts. The lint fails on both a higher and a lower count, so every recorded count equals the actual grep count. The raised maxima come from the PR itself (pass-throughs and documentation of existing named hypotheses in `Phase1Switch.lean`). Main's PRs did not change them.
- No count in `debts.txt` was changed by the merge resolution.
- `scripts/check_root_imports.sh` passes. `lake build` of the merged tree succeeds (after `scripts/fetch-lake-cache.sh`, only `Phase1Switch` was rebuilt).
- Second merge: the same checks pass (`--debts`, `check_root_imports.sh`, `lake build`).

## CI
Lean Action CI on 28ea242 (run 51110971185): success. The PR is MERGEABLE.
