# PR #37 merge resolution (merge of origin/main 8e4a2a0 into wave10-autpreservesnfpoints)

Merge commit 0a8b822 (no rebase, no force-push). No Lean file conflicted; `Iut.lean` merged automatically and its imports are sorted (`lake exe mk_all --check` could not run here: it fails with "no such file: Solution", an environment issue; sortedness checked with `LC_ALL=C sort -c`).

## Conflicted files
- `Iut/Multiradial/ROADMAP.md`: both wave-10 bullets (track B from this PR, track C from #36) kept, in that order.
- `Plans/MR9Plan.md`: both wave-10 sections (track B, then track C) kept.
- `scripts/debts.txt`: six conflicting lines, resolved as below.

## Debt counts
Every flagged count was set to the actual `scripts/shell_lint.sh --debts` value; the lint now passes.

| debt | PR #37 | main (#36) | merged |
|---|---|---|---|
| DeltaCharacteristic | 38 | 39 | 40 |
| hDGCp | 58 | 54 | 60 |
| FieldLiftEtAlg | 17 | 16 | 18 |
| DeltaCharacteristicEt | 13 (20 on main) | 20 | 21 |
| AutPreservesNFPointsAt | 12 | 8 | 13 |
| LocalNFStageConjAt | 11 | 10 | 12 |

Why the sum exceeds either side: the extra occurrences are pass-throughs, plus documentation of existing named hypotheses, none of them new consumers or new debts. The cause is #36's theorem `fieldLiftEtAlg_of_autPreservesNFPoints_hj_homRank` (DeltaCharEt.lean), which takes `hDGCp`, `hA : AutPreservesNFPointsAt`, `hB : LocalNFStageConjAt` as arguments and concludes `FieldLiftEtAlg`; PR #37 adds its own occurrences of the same names in docstrings and pass-through reductions. The +1 on `DeltaCharacteristic`/`DeltaCharacteristicEt` is a docstring mention. The `DeltaCharacteristicEt` description keeps main's wording (conclusion of GkHomRankAt + DeltaHomRankEt). `AutPreservesNFPoints` (12), `hDGC` (348) and the new debt lines of both PRs were taken without conflict; no debt count was raised without a pass-through/docstring reason.

No Lean declarations were changed.
