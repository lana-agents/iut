# Resolution of PR #15 (wave2-hyg-debts) merge with main

Merged `origin/main` (15af01d) into `wave2-hyg-debts` (b0fe049) as a merge commit (c468320); no rebase, no force-push.

## Conflicted files
- `Iut/Multiradial/ROADMAP.md` (Appendix C, append-only): both sides appended at the end. Kept both: the PR's "Hygiene refresh" entry and main's "MR26, step 2 (wave 2, T8b)" entry, separated by a blank line.

## Auto-merged, no conflict
`Iut.lean`, `scripts/shell_lint_allowlist.txt`, `scripts/shell_lint.sh`, `scripts/debts.txt`, Belyi files, `LogLink/Prop12.lean`. No Lean declarations were changed.

## Debt counts
`scripts/shell_lint.sh --debts` failed after the merge: `KummerLift` 21 lines > recorded 20. The extra line is a docstring mention in the new `Iut/Multiradial/LogLink/Prop12.lean:60`. Updated `scripts/debts.txt` to 21; `--debts` passes.

## CI
See the PR's checks for the run on c468320 (reported in the task hand-off).
