# PR #158 (wp-gap) merge resolution

Merged `origin/main` (208fd929, #157 WP-DLG) into `wp-gap` (c4e8cb6) with a merge commit.

- Conflicted: `scripts/debts.txt` only. The `DivLineAtV` / `DivLineGenV` lines were edited on both sides.
  Resolved by taking main's versions (they contain the PR's text, with WP-DLG notes) and keeping main's new
  `DivLineOrdV` line and WP-DLG comment block.
- Auto-merged: `Iut.lean` (all imports), `Plans/MR30Phase1.md`, `DivLineSplit.lean`.
- Debt counts: `scripts/shell_lint.sh --debts` is clean after the merge; no count changed.
- `Plans/Phase1Closure.md` (generated) re-run with `scripts/phase1_closure.sh` after building
  `Iut.Multiradial.Thm311`: `DivLineOrdV` is a new unreached debt (86 unreached, 19 reached); `Phase1Status.md` note updated.
- Review requests (docs only): `svSign = s_v·q_v^{-ℓ}` explained and "two independent constructions" qualified in
  `PsiGaussPiV.lean`, `Thm311.lean`, `MR30Phase1.md` (§3.2 WP-GAP row, §6.x step 2), `Phase1Status.md`;
  `svSign` removed from the Gaussian side's inputs; iut3.txt line references fixed in §6.x items 1, 2, 7, 8.
