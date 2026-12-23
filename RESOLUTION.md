# PR #51 (wp-b0-genuine-env) merge resolution

Merged `origin/main` (7d3c155, includes PR #56) into `wp-b0-genuine-env` (eaf317f) with a merge commit (a3ffbc0). No rebase, no force-push.

## Files
- `scripts/debts.txt` — the only textual conflict. Both sides edited the `FISlim` line. I kept main's line (the new wording that says FISlim is not a published statement and is reduced to TempSlimPiX + PiYFIOpen). PR #51's earlier line (count 77) was dropped. This is the same debt line, not two different debts, so there is one line, not a union of two.
- `Iut.lean`, `Plans/MR30Phase1.md` — auto-merged, no conflict; both sides kept.
- `scripts/shell_lint_allowlist.txt` — auto-merged. I checked for duplicates. The six HT/DHT entries (`HT.isEll`, `HT.isNF`, `HT.Iso.compat_Ell`, `HT.Iso.compat_NF`, `DHT.IsoClass.compat_Ell`, `DHT.IsoClass.compat_NF`) were present twice, once from each side. I removed the second copy of each, so there is exactly one. The file now equals main's.
- CatIsom de-duplication (from PR #56) comes from main; `refl_trans` now exists only in `PrimeStrip/VdashGroupoid.lean` (the `HodgeTheater/TempSlotModel.lean` copies are gone).
- No Lean declaration changed.

## Debt count
- `FISlim`: main records 78. `scripts/shell_lint.sh --debts` reported 83 lines. The 5 extra occurrences are all in `Iut/Multiradial/MonoTheta/Genuine.lean`: 3 are documentation of the existing named hypothesis (lines 73, 349, 368), and 2 are pass-through hypotheses `hPY : Envelope.FISlim (piYTemp hv)` (lines 355, 370). No new hypothesis was introduced. I set the count to 83.
- After that, `scripts/shell_lint.sh --debts` exits 0 and `scripts/check_root_imports.sh` exits 0.

## CI
Run 51262481864 on a3ffbc0: success (Build, Shell lint, root-import check all green). PR is MERGEABLE.
