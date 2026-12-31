# PR #153 (wp-dlv) merge of main (#152 WP-DFV)

Merge commit ca5d574a (merge of upstream/main, no rebase/force-push).

Conflicted files:
- `scripts/debts.txt`: kept both sides' comments and lines. `LineLevelsV` kept at main's 20 (recount unchanged: `shell_lint.sh --debts` clean). `DivFullV` line removed (proved in #152), not re-added; `CoverDivLine`, `DivLineV`, `CoverDivLineAt`, `DivLineAtV` kept at this PR's counts. Stale "DivFullV 16 -> 28" removed from the WP-DLV comment.
- `Plans/MR30Phase1.md` (3 hunks): union of both sides (WP-DFV status/rows from main, WP-DLV row/status from the PR); `DivFullV`-as-input wording in main's text kept.

Lean change beyond textual merge: in `MonoTheta/DivLineLevel.lean`, `lineLevelsV_of_divAt`, `vertexLineOpenV_of_divAt`, `thetaCommTempV_of_divAt`, `etThCor219Cyc_thetaClassV_of_divAt` drop `hF : DivFullV`; docstrings updated.

Debt counts: no count changed (no pass-through increases were needed).
