# PR #19 merge resolution

`origin/main` (with #17, #20) was merged into `wave2-R8b-pfixedlift` by a merge commit (`202913b`); no rebase, no force-push. No Lean declarations were changed. `Iut.lean` auto-merged cleanly. Two files conflicted:

- `Iut/Multiradial/ROADMAP.md` (Appendix C, append-only). Both sides appended an entry after MR26 step 2. Kept both: main's MR23 step 2 (T9b) entry first, then the PR's MR9 R8b/MR21 entry.
- `scripts/debts.txt`. Both sides edited the PivCountable/PFixedLift/TauLift/hKummer rows. Took main's rows (PivCountable 35, hKummer 61, from #20/#17) and kept the PR's new rows (`hDGCp`, `HasGaloisBelyiData`, `FieldLift`, which auto-merged). `scripts/shell_lint.sh --debts` then reported PFixedLift 11 > 9 and TauLift 13 > 12 (the PR's reduction lemmas count as lines), so the maxima are PFixedLift 11 and TauLift 13, as on the PR branch before the merge. After that `--debts` passes.

`scripts/shell_lint_allowlist.txt` did not conflict. I did not run the full build locally; CI on the merge commit is the check.
