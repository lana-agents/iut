# Resolution of PR #26 merge conflicts

Merged `origin/main` (15b5803) into `wave3-fieldliftet` (237ed18) as a merge commit; no rebase, no force-push.

## Conflicted files
- `scripts/debts.txt` (only one). Both sides appended after the `TempAutExtends` line: HEAD added the Wave 3b `FieldLiftEtAlg` entry, main added the Wave 3 T6c / MR23c entries (`GalFibreSurj`, `PivGalSurj`, `PivRatPoint`, `hEvalKummer`). Resolved by keeping both blocks (union, conflict markers removed, no line altered).

## Auto-merged cleanly
- `Iut.lean` (the new `QbarContinuity` import coexists with main's imports), `Iut/Multiradial/ROADMAP.md`. No Lean declarations were changed.

## Debt counts
`scripts/shell_lint.sh --debts` reported nothing after the merge ("named debts checked against scripts/debts.txt"), so no counts were changed.

## CI
See PR #26 for the run on the merge commit.
