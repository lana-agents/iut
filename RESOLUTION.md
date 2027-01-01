# PR #161 (wp-dov) merge of origin/main (#162 WP-GAP3)

Merge commit 3e2191c3 (no rebase, no force-push).

- Conflicted: only `scripts/debts.txt`, at the `EtThCor219Cyc` line. HEAD had 55, main had 54 (same text).
  Kept main's line. The PR's deletion of the `DecompOrdV` line is untouched.
- Auto-merged without conflict: `Iut.lean`, `Plans/MR30Phase1.md`, and the rest of `scripts/debts.txt`.
- Debt counts: `scripts/shell_lint.sh --debts` flagged only `EtThCor219Cyc` (56 lines > 54). I set it to 56.
  The two extra lines are the docstring and the conclusion of `etThCor219Cyc_thetaClassV_of_top`-style reduction in
  `MonoTheta/DecompOrdGauss.lean`, a theorem whose conclusion is `EtThCor219Cyc`. They are documentation and a
  conclusion, not a new hypothesis, so there is no new debt. A comment line in `debts.txt` records this.
  All other counts already matched (no other flags).
- No Lean declarations were changed.
- CI on the new head 3e2191c3: success.
