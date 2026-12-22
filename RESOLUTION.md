# PR #35 merge resolution (merge of origin/main 3cc0f46 into wave10-localconstkummer, merge commit bb0ebb5)

Conflicted files (all append-only; both sides kept):
- `Iut/Multiradial/ROADMAP.md`: appendix bullets of wave 10 track A (PR #35) and tracks B, C (main) both kept.
- `Plans/MR9Plan.md`: the "Wave 10 track A" section and main's "Wave 10 track B" section both kept.
- `scripts/debts.txt`: main's lines for AutPreservesNFPoints(At), LocalNFStageConj(At), LocalConstKummer(At) taken, plus
  the track C lines (GkHomRankPadic, GkHomRankAt, DeltaHomRankEt) and this PR's LocalAbsGCConst(At) lines and comments.
  Added one comment line explaining the recount.
- `Iut.lean` merged automatically (both new imports present, no conflict). No Lean file changed.

Debt counts (all recounted with the lint's `grep -rw --include='*.lean' NAME Iut Iut4Sec1`; `--debts` passes):
- LocalNFStageConj 16 (main 12), LocalNFStageConjAt 13 (main 12), LocalConstKummer 21 (main 9), LocalConstKummerAt 5 (main 4).
  The extra occurrences (+4, +1, +12, +1) are exactly those the PR already documented in its own comment: conclusions
  and docstrings of the new `LocalAbsGCConst.lean` file (pass-throughs / documentation of existing named hypotheses),
  not new consumers. Every other debt's count was unchanged by the recount.
CI: run 50941561606 green on bb0ebb5 (PR mergeStateStatus CLEAN).
