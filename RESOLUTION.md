# PR #21 merge resolution (wave3-MR26-prop12)

Merged `origin/main` (49c9cd1) into `wave3-MR26-prop12` with a merge commit (d99038e). No rebase, no force-push.

## Conflicted files
- `Iut/Multiradial/ROADMAP.md` (only one). Both sides appended an Appendix C entry at the same spot: this PR's "MR26, step 3 (wave 3, MR26c)" and main's "MR20 H3 at `V^bad` (wave 3, T6c)". Kept both entries, with the MR26 entry first, and removed the conflict markers.

## Auto-merged without conflict
- `Iut.lean` (imports from both sides are present).
- `scripts/debts.txt` and `scripts/shell_lint_allowlist.txt` merged cleanly.

## Debt counts
`scripts/shell_lint.sh --debts` flagged nothing after the merge, so no counts in `scripts/debts.txt` were changed.

## Lean declarations
No Lean declarations were changed.
