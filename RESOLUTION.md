# Resolution of PR #57 (wp-h2b-ht) merge with origin/main

Merge commit `57c4828` (merge of current origin/main, no rebase, no force-push).

## Conflicted files and resolution
- `Iut/EtaleTheta/Env/Normalized.lean`, `Iut/HodgeTheater/TempSlotModel.lean`,
  `Iut/Multiradial/MonoTheta/ConstMult.lean`, `Iut/Multiradial/PrimeStrip/LocalConstKummer.lean`,
  `Iut/Reconstruction/Thm19/{ConstKummerConj,ConstStageKummer,StagePadic}.lean`:
  docstring/comment-only conflicts (the drift rewordings of "constant" and the CatIsom heading, already fixed
  in main by #56). Kept exactly one copy: main's wording. No Lean declaration changed.
- `scripts/debts.txt`: union of both sides (PR's WP-H2b comments + `Cor53i`; main's MR13 comments,
  `TempSlimPiX`, `PiYFIOpen`, `FISlim 78`).
- Auto-merged but fixed by hand: `scripts/shell_lint_allowlist.txt` had the HT/DHT entries
  (`DHT.IsoClass.compat_*`, `HT.isNF/isEll`, `HT.Iso.compat_*`) twice (PR copy + main copy); removed the PR copy, kept main's.
  `Iut.lean`: all imports kept (incl. `Iut.EtaleTheta.FISlimReduction`); `scripts/check_root_imports.sh` passes.
- `Plans/MR30Phase1.md`, ROADMAP: auto-merged without conflict.

## Debt counts
`scripts/shell_lint.sh --debts` flags nothing after the merge, so no counts were changed beyond the two sides' own values.

## CI
Run 51264509751 on head 57c4828: build (incl. Shell lint step), import-order: success. PR is MERGEABLE/CLEAN.
