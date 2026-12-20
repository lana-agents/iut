# Delta review (round 2) of lana-agents/iut PR #31 at 0278e4a8474cf4fff2fb294c2e27f9174873d2fc

Previous review: `reviews/iut-pr31` (CHANGES NEEDED at 9fe8099). Commits since then:
- 23db52b: wording fix.
- ec012cc: merge of origin/main = 32006bc (#30) and the wording fix.
- 81a0d1f, f4bf929, 0278e4a: reflows of the LocalNFStage docstring for the 100-character lint. CI failed on the first two and passes on H.

H = 0278e4a8474cf4fff2fb294c2e27f9174873d2fc. Its merge base with origin/main is 32006bc, the current main, so H merges cleanly and GitHub reports it MERGEABLE.

## 1. Required change 1 ("strictly weaker"): done
- `git grep -i "strictly weaker" H` finds nothing.
- Each of the four places now says that `LocalNFStageConj` is formally weaker (implied by `LocalNFConj`, `localNFStageConj_of_localNFConj`) and still contains the whole local NF-stage chain:
  - the `LocalNFStageConj` line in `scripts/debts.txt`;
  - the wave-7 bullet in `Iut/Multiradial/ROADMAP.md`;
  - the Wave 7 section of `Plans/MR9Plan.md`, which also says "the hard part of step (c) moved into it, it did not shrink";
  - the module docstring of `PrimeStrip/LocalNFStage.lean`, both places.
- **No Lean statement or proof changed.** `git diff 9fe8099 H` excluding LocalCoreExtend/LocalCoverIndex touches two Lean files:
  - `Iut.lean`: the 2 imports from #30.
  - `LocalNFStage.lean`: only the 2 docstring hunks (+6/−3, all inside the module doc comment).
  - `NFModelE.lean` is unchanged.
- #30 changed only `Iut.lean`, the two new files, ROADMAP, MR9Plan and debts.txt (`git diff --stat 32006bc^ 32006bc`). So the rest of the 9fe8099→H diff is exactly #30's content.

## 2. Merge resolution: correct
- `git diff origin/main H` touches 6 files, +858/−8, exactly the #31 set:
  - `Iut.lean`: +2 imports, LocalNFStage and NFModelE.
  - `LocalNFStage.lean` (new).
  - `NFModelE.lean` (new).
  - ROADMAP: +1 bullet.
  - MR9Plan: +46, the Wave 7 section.
  - debts.txt.
- Nothing of #30 is lost:
  - The LocalCoreExtend and LocalCoverIndex imports are kept.
  - The Wave 6 track A blocks in debts.txt (comment + `PivCoreSelfComm 6`), ROADMAP and MR9Plan are kept. Both appended blocks are present in every file.
  - `PivAutExtends` is 19 (17 from #30 + 2 from #31).
- **Debt recount.** On a checkout of H, I recounted every line of debts.txt with `grep -rw --include='*.lean' -- NAME Iut Iut4Sec1 | wc -l`. Every recorded value equals the count exactly; there is no slack and no spread. `bash scripts/shell_lint.sh --debts` exits 0 ("named debts checked"). Changed lines relative to main:

  | Debt | main | H |
  |---|---|---|
  | hDGCp | 23 | 31 |
  | DeltaCharacteristic | 35 | 36 |
  | DeltaCharacteristicEt | 10 | 11 |
  | PivAutExtends | 17 | **19** |
  | FieldLiftEtAlg | 9 | 12 |
  | LocalNFConj | 7 | 14 |
  | LocalNFConjAt | 4 | 5 |
  | AutNFConj | 6 | 7 |
  | AutPreservesNFPoints | new | 7 |
  | LocalNFStageConj | new | 10 |
  | AutPreservesNFPointsAt | new | 5 |
  | LocalNFStageConjAt | new | 5 |
  | PivCoreSelfComm | 6 | 6 (unchanged) |

## 3. CI: green
"Lean Action CI" run 50669986673 (job `build`, `lake build --wfail`, event pull_request) ran on head_sha 0278e4a8474cf4fff2fb294c2e27f9174873d2fc. It concluded **success** (19:35 to 19:39 UTC). I did not build locally.

## Non-blocking remarks (documentation only)
1. **Wrong attribution in the new debts.txt comment.** The last comment line says: "LocalNFConj 12 -> 14 (main's docstring mentions of wave 6 A add 2 to the wave 7 C count)". That is not what happened. #30 adds no `LocalNFConj` occurrence: main has 7, all in LocalOpenBridge.lean. The +2 comes from the wording fix itself, whose new LocalNFStage docstring mentions `LocalNFConj` twice more (5 → 7 lines in that file). The count of 14 is correct. Suggested comment: "LocalNFConj 12 -> 14: two docstring mentions added by the review wording fix".
2. **Stale count.** The "Debts" paragraph of `Plans/MR9Plan.md` Wave 7 still gives the pre-merge counts "`PivAutExtends` 8 → 10" and "`LocalNFConj` 7 → 12". As per-PR deltas they read as wrong absolute values after the merge (now 17 → 19 relative to main and 14). The headings "step (c) reduced" in ROADMAP, MR9Plan and the debts.txt comment are also mildly optimistic, though the bodies now state honestly that the chain moved.
3. **Garbled ROADMAP wording.** The wave-7 bullet reads "...formally weaker (implied by `LocalNFConj`, see ...); it still contains the whole local NF-stage chain; the local NF-stage `RecTripleIso` chain)". The phrase is duplicated by the mechanical replacement.
4. **Missing blank line.** In MR9Plan there is no blank line before "### Wave 6 track A", from the merge resolution.
5. **Stale PR body.** The PR body still says "Status: work in progress (skeleton). Nothing proved yet; no debt discharged or added". This was required change 2 of round 1. The manager must replace it with the summary below.

None of these affects Lean, the ratchet or CI. Items 1 and 2 can be fixed at squash time or in the next wave.

## Summary for the manager (usable as the final PR description)

> ## Wave 7 track C: step (c) of `FieldLiftEtAlg`: `LocalNFConj` factored into two debts; local NF-model
>
> **No debt is discharged.** `LocalNFConj` is now *proved from* two new named debts. Together they carry the same content, split along the structure of the proof of [AbsTopIII] Thm 1.9: the descent of points, and the field reconstruction given the points.
>
> **Proved**
> - `PrimeStrip/LocalNFStage.lean`
>   - `localNFConj_of_autPreservesNFPoints`: `LocalNFConj p k E₀` from `hDGCp`, E₀[2] rational, `AutPreservesNFPoints` and `LocalNFStageConj`. The transport Φ = Ψ⁻¹αXΨ and its inverse map NF-points to points (`map_mem_ptDecomps_padic_aut`), hence to NF-points by the descent debt. So Φ permutes the NF-points.
>   - `localNFStageConj_of_localNFConj`: the weakening.
>   - `exists_galoisModelBridge`: a Δ-matching Ψ exists, so the premise is not vacuous.
>   - At v: `localNFConjAt_of_autPreservesNFPoints` and `fieldLiftEtAlg_of_autPreservesNFPoints(_good)`. They give `FieldLiftEtAlg D v` from `DeltaCharacteristicEt` (resp. `DeltaCharacteristic`), `PivAutExtends`, `hDGCp`, `AutPreservesNFPointsAt` and `LocalNFStageConjAt`.
> - `Thm19/NFModelE.lean`: the NF-model Q̄(x, y) of E∖{O} over any characteristic-0 field, for E with algebraic coefficients (`nfModelE`, `nfModelEMap`; [AbsTopIII] Def. 1.7 (i) for (E₀∖{O})_{K_v}). Supporting lemmas: `not_mem_adjoin_of_weq`, `linearDisjoint_fnfE`, `adjoin_xFk_yFk_eq_top`, `finrank_F_xFk`. It is the first input of the local NF-stage chain and is not yet consumed.
>
> **New named debts (scripts/debts.txt)**
> - `AutPreservesNFPoints`: second half of step (b), the Q̄-descent of the image point. It concerns decomposition groups only.
> - `LocalNFStageConj`: `LocalNFConj` restricted to automorphisms that permute the NF-points. It is formally weaker (implied by `LocalNFConj`, `localNFStageConj_of_localNFConj`) but still contains the whole local NF-stage `RecTripleIso` chain. The hard part of step (c) moved into it; it did not shrink.
> - `AutPreservesNFPointsAt`, `LocalNFStageConjAt`: the instances at v.
>
> **Remaining:** both new debts, and `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift`.
>
> **Debt-count changes relative to main** (main includes #30; all exact, ratchet passes):
> - Pass-throughs: hDGCp 23 → 31, DeltaCharacteristic 35 → 36, DeltaCharacteristicEt 10 → 11, PivAutExtends 17 → 19.
> - Conclusions, the weakening lemma and docstrings: FieldLiftEtAlg 9 → 12, LocalNFConj 7 → 14, LocalNFConjAt 4 → 5, AutNFConj 6 → 7.
> - New: AutPreservesNFPoints 7, LocalNFStageConj 10, AutPreservesNFPointsAt 5, LocalNFStageConjAt 5.
>
> Merged with main after #30 (wave 6 track A). CI ("Lean Action CI", `lake build --wfail`) is green on 0278e4a. Details: Plans/MR9Plan.md "Wave 7", ROADMAP.

VERDICT: APPROVE 0278e4a8474cf4fff2fb294c2e27f9174873d2fc
