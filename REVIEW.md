# Delta review of PR #37 at 0a8b822 (after merging main 8e4a2a0)

Previous review: APPROVE at 1b5105c. This review covers only the delta 1b5105c..0a8b822.

## Checks
- **Lean declarations.** `git diff 8e4a2a0 0a8b822` touches only PR #37's own files: `Iut.lean` (+2 imports), `LocalNFDescent.lean`, `DecompIsoAutGen.lean`, `ROADMAP.md`, `MR9Plan.md`, `debts.txt`. `DeltaCharEt.lean` and the other files from #36 are identical to main. `LocalNFDescent.lean` and `DecompIsoAutGen.lean` are byte-identical to the reviewed 1b5105c versions. No `sorry`. No Lean declaration of either side is changed or lost.
- **Iut.lean.** It has the `DeltaCharEt` import (main), plus `LocalNFDescent` and `DecompIsoAutGen` (PR). The import list is sorted (`LC_ALL=C sort -c`, by hand). I did not run `lake exe mk_all --check`; the resolver reports it fails in this environment ("no such file: Solution").
- **ROADMAP / MR9Plan.** Both wave-10 entries are kept (track B and track C). The diff against 1b5105c only adds track C, and the diff against main only adds track B.
- **debts.txt.** Both sides are kept. Track C's debts `GkHomRankPadic`, `GkHomRankAt` and `DeltaHomRankEt` and track B's `SubPadicDGC`, `NFHenselComparison` and `NFHenselComparisonAt` are all present, with both comment blocks. `scripts/shell_lint.sh --debts` passes at 0a8b822 (rc 0).
- **Counts.** I recounted by grep the six merged counts from RESOLUTION.md's table: `DeltaCharacteristic` 40, `FieldLiftEtAlg` 18, `DeltaCharacteristicEt` 21, `AutPreservesNFPointsAt` 13 and `LocalNFStageConjAt` 12 match exactly. For `hDGCp` my plain whole-word grep gives 61 and the lint's own count gives 60. The lint passes, so the file value 60 is accepted; the difference is the lint's counting rules, not an error in `debts.txt`. `hDGC` is 348 and `AutPreservesNFPoints` is 12, both as in the first review. The values are plausible as the sum of both sides, since #36's `fieldLiftEtAlg_of_autPreservesNFPoints_hj_homRank` passes `hDGCp`, `AutPreservesNFPointsAt` and `LocalNFStageConjAt` through. Each increase has a pass-through or docstring reason, and none is a new consumer.
- **CI.** The check-run `build` on 0a8b822 is completed with conclusion success.

## Summary for the manager
Text usable as the final PR description:

> Wave 10, track B: reduces the debt `AutPreservesNFPoints` (and its instance `AutPreservesNFPointsAt`) to two
> standard published theorems, each stated as a named debt. Nothing is discharged.
>
> **Route.** Let K₁ = Q̄ ∩ k. Every closed point of X_{K₁} is an NF-point, so the descent problem disappears over K₁.
> - `Thm19/DecompIsoAutGen.lean` proves `map_mem_ptDecomps_aut_gen`, [AbsTopIII] Thm 1.9 (a) for Δ-preserving
>   automorphisms of Π_U of (E₀ ∖ {O})_K. It holds over any K ⊇ K₀ of characteristic 0 with slim G_K and the
>   hypothesis `CycNoExponent K Ω 3`. Its only input is `RelIsomDGCFin K` (via cj's generic `cor38_exists_of_data`).
> - The comparison Π_{X_k} ≅ Π_{X_{K₁}} carries the automorphism over to K₁ and back.
>
> **New file `PrimeStrip/LocalNFDescent.lean`.** It proves `autPreservesNFPoints_of_nfHenselComparison` (even without
> the proviso that Φ(D) is a point decomposition group), its instance `autPreservesNFPointsAt_of_nfHenselComparison`,
> and `fieldLiftEtAlg_of_nfHenselComparison_hj(_good)`.
>
> **`CycNoExponent` hypothesis.** `CycNoExponent K Ω 3` is an instance hypothesis of the generic lemma. The debt
> `NFHenselComparison` also asks for it for G_{K₁}, together with slimness. The first review noted this. It is a standard
> property of the fields considered, not a new debt line.
>
> **New debts (not proved).**
> - `SubPadicDGC k`: the rel-isom-DGC over the subfields of k and their finite extensions, i.e. [LocAn] Thm A over
>   sub-p-adic fields. This is the same literature theorem as `hDGC`/`hDGCp`, but formally a new hypothesis.
> - `NFHenselComparison` (+`At`): an isomorphism c : Π_{X_k} ≅ Π_{X_{K₁}} matching Δ, with c(NF-point decomposition
>   groups) ⊆ NF-point decomposition groups and c⁻¹(point decomposition groups of X_{K₁}) ⊆ NF-point decomposition
>   groups of X_k. It also asks that G_{K₁} be slim with `CycNoExponent 3`. It contains no automorphism. It is true
>   for the restriction map, by Krasner (G_k ≅ G_{K₁}), invariance of the geometric π₁ under Q̄ ⊆ Ω (SGA1 XIII 2.12,
>   4.6) and functoriality of decomposition groups.
>
> **Debt counts (merged with main, as `shell_lint.sh --debts` reports).**
> - New: `SubPadicDGC` 10, `NFHenselComparison` 8, `NFHenselComparisonAt` 6. Track C's `GkHomRankPadic` 6,
>   `GkHomRankAt` 6 and `DeltaHomRankEt` 6 are kept unchanged.
> - `AutPreservesNFPoints(At)` 7 → 12 and 8 → 13 (conclusions and docstrings).
> - Pass-throughs: `hDGCp` 54 → 60, `FieldLiftEtAlg` 16 → 18, `DeltaCharacteristic` 39 → 40,
>   `DeltaCharacteristicEt` 20 → 21, `LocalNFStageConjAt` 10 → 12, `hDGC` 343 → 348.
>
> Still open on this path: `NFHenselComparison`, `SubPadicDGC`, `LocalNFStageConj` (via `LocalConstKummer`), hence
> `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift`.
>
> **Checks.** CI `build` is green on 0a8b822. `shell_lint.sh --debts` passes and the Iut.lean imports are sorted.

Non-blocking follow-ups:
- Derive `map_mem_ptDecomps_padic_aut` from `map_mem_ptDecomps_aut_gen`.
- Unify `hDGC`, `hDGCp` and `SubPadicDGC` into one sub-p-adic DGC debt.

VERDICT: APPROVE 0a8b822a651d6f367cba54d5a6d8e541aba5c19d
