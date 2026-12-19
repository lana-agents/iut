# PR #25 merge-conflict resolution

Merged `origin/main` into `wave3-MR10-cores` (merge commit, no rebase or force-push).

## Conflicted files
- `Iut/Multiradial/ROADMAP.md` — the only conflict. Both sides appended an entry to the appendix at the same spot: this PR's "MR10 T7, step 1" and main's "MR9 HasGaloisBelyiData + MR21 FieldLift". I kept both entries, in that order, and removed the markers.
- `Iut.lean` auto-merged (imports from both sides present). `scripts/debts.txt` and the allowlist did not conflict.

No Lean declarations were changed.

## Debt counts
`scripts/shell_lint.sh --debts` reported nothing flagged ("named debts checked against scripts/debts.txt"), so `scripts/debts.txt` is unchanged.
