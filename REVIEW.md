Independent review of lana-agents/iut PR #31 at 9fe80997c59dfa3aa45111c42a1b89007806e1c0

Scope: `git diff origin/main...9fe8099`. Six files: new `Iut/Multiradial/PrimeStrip/LocalNFStage.lean` (251 lines) and `Iut/Reconstruction/Thm19/NFModelE.lean` (530 lines), plus `Iut.lean`, `ROADMAP.md`, `Plans/MR9Plan.md` and `scripts/debts.txt`.

## 1. Shells and trust escapes
- There is no `sorry`, `admit`, `axiom` or `native_decide`. There is no new structure field.
- Two new named debts are added as `def ... : Prop`, each with an `...At` abbrev instance. All four have their own debts.txt lines, so the alias problem from the PR #29 review does not recur. On the PR tree, `scripts/shell_lint.sh --debts` passes ("named debts checked"), and I recounted every changed count by hand.
- `localNFStageConj_of_localNFConj` (`fun αX hαX _ => h αX hαX`) is a genuine one-line weakening: the conclusion has the extra premise "αX permutes the NF-points". It is not presented as more than that.
- `localNFConj_of_autPreservesNFPoints` is a genuine proof. It builds Φ = Ψ⁻¹αXΨ, proves that Φ and Φ⁻¹ preserve Δ, and gets the forward inclusion from `map_mem_ptDecomps_padic_aut` (hDGCp, E₀[2] rational) followed by `AutPreservesNFPoints`. The backward inclusion is the same argument applied to Φ⁻¹, plus `Subgroup.map_map`. I checked it line by line.
- `exists_galoisModelBridge` is genuine (`genuinePi1HemiXEquiv` + `exists_piEquiv_once_bcExt`). It shows that some Δ-matching Ψ exists, so the inner condition of `LocalNFStageConj` is not quantified over an empty set. Also, αX = id always satisfies the NF-permutation premise, so the debt is not about an empty class of automorphisms.

## 2. Are the statements right? Is the split genuine, or is the content just moved?
- **`AutPreservesNFPoints`**: a Δ-preserving Φ ∈ Aut(Π_U) of (E₀∖{O})_k, with D an NF-point decomposition group and Φ(D) a point decomposition group, gives Φ(D) an NF-point decomposition group. This is the Q̄-descent half of [AbsTopIII] Thm 1.9 (a)/(b) via [AbsTopII] Cor 3.7/3.8, and I believe it is true (E∖{O} is defined over a number field and is of strictly Belyi type). It mentions only decomposition groups, so it is not a restatement of `LocalNFConj`, and it is not implied by `LocalNFConj` in any evident way. Its conditional form ("if the image is a point") is consistent: the condition is exactly the proved first half.
- **`LocalNFStageConj`**: this is `LocalNFConj` (= `AutNFConj (E₀)_k`) with the extra premise that αX, transported along *every* Δ-matching Ψ (for every Ω), permutes `ptDecompsNF`. It is genuinely implied by `LocalNFConj`, and it is true if `LocalNFConj` is.
  **But it is not substantially smaller.** It still carries the whole local NF-stage `RecTripleIso` chain: Kummer classes, valuations, cusp synchronisation, `nfRingEquiv`, `nfConst_galois` and `gkIso_eq_conj` over k/ℚ_p. That chain is the hard part of `LocalNFConj`. The only thing removed is the point-preservation input, and that input moved to `AutPreservesNFPoints`. So the PR **factors** `LocalNFConj` into two debts along the structure of Mochizuki's proof: (descent of points) + (field reconstruction given points). That is a legitimate and useful separation: the first piece is independent and purely about decomposition groups, and the second has the exact interface the Thm19 chain needs. It is not a reduction in difficulty, and the net effect is +2 debts (+2 aliases) with 0 discharged.
- "Strictly weaker" (debts.txt line for `LocalNFStageConj`; ROADMAP wave-7 bullet; MR9Plan l.2442; LocalNFStage.lean module doc, l.30 and l.40–41) is an over-claim. Only the implication `LocalNFConj → LocalNFStageConj` is proved. Non-equivalence is not proved, and it fails mathematically if both statements are true, which the programme assumes. The accurate wording is "formally weaker (implied by `LocalNFConj`, `localNFStageConj_of_localNFConj`); it still contains the whole local NF-stage chain". See required change 1.
- **`nfModelE` / NFModelE.lean**: genuine, with no hidden hypotheses. Its only assumption is `AlgCoeffs E` (the Weierstrass coefficients are algebraic over ℚ), and that is discharged for `(E₀)_k` by `algCoeffs_map`.
  - `fnfE` is built honestly as the subfield {u + v·y : u, v ∈ Q̄(x)}. Closure under inverses uses the norm, with N ≠ 0 coming from y ∉ Q̄(x).
  - `not_mem_adjoin_of_weq` uses the correct parity-of-degrees argument.
  - `linearDisjoint_fnfE` is reduced to `linearDisjoint_adjoin_kbarNF` plus y ∉ k̄(x).
  - `adjoin_xFk_yFk_eq_top` follows from [F k̄ : k̄(x)] = 2.
  - Every field of curves-jacobian's `NFModel` (`algebraic_mem`, `mem_F`, `isAlgebraic_of_mem_kbar`, `mem_closure`, `cusp_nf`, `linearDisjoint`) is proved.
  - It matches [AbsTopIII] Def. 1.7 (i) for (E₀∖{O})_k. Nothing in the chain consumes it yet; the PR says so ("first input").

## 3. Build
PR CI ("Lean Action CI", `lake build --wfail`) run 50661209617 is on head_sha 9fe80997c59dfa3aa45111c42a1b89007806e1c0 and concluded **success** (18:09 to 18:13 UTC). I did not build locally (no dependency oleans in the sandbox).

## 4. PR description
The PR body is stale: it says "Status: work in progress (skeleton). Nothing proved yet; no debt discharged or added". The last commit message is accurate except for the "strictly weaker" wording. Use the summary below as the PR description.

## 5. Conventions and duplication
- Naming and docstrings follow the surrounding code. The debts.txt comment block explains each count increase, and the counts are exact.
- Minor, not blocking: `weq_Fk`, `index_curveGaloisData_Hk` and `finrank_F_xFk` are characteristic-0 generalisations of the number-field `weq_F`, `index_curveGaloisData_H` and `finrank_F_xF` (`Thm19/EllipticNF.lean`). The old versions could later become one-line instances of the new ones.
- Debt-count changes, each verified against `git grep -w` on the PR tree:

  | Debt | Old | New |
  |---|---|---|
  | hDGCp | 23 | 31 |
  | DeltaCharacteristic | 35 | 36 |
  | DeltaCharacteristicEt | 10 | 11 |
  | PivAutExtends | 8 | 10 |
  | FieldLiftEtAlg | 9 | 12 |
  | LocalNFConj | 7 | 12 |
  | LocalNFConjAt | 4 | 5 |
  | AutNFConj | 6 | 7 |
  | AutPreservesNFPoints | new | 7 |
  | LocalNFStageConj | new | 10 |
  | AutPreservesNFPointsAt | new | 5 |
  | LocalNFStageConjAt | new | 5 |

  The hDGCp +8 are the generic reduction and the three consumers at v (signature + use). The other increases are pass-throughs, conclusions, the weakening lemma, an `unfold` and docstrings, as stated in debts.txt.

## Expected conflicts with PR #30 (wave 6 track A)
- `Iut.lean`: adjacent import insertions (PR #30 adds LocalCoreExtend and LocalCoverIndex before LocalNFPoints; #31 adds LocalNFStage after it). Trivial: keep all of them.
- `scripts/debts.txt`: the `PivAutExtends` line conflicts (#30: 8 → 17, #31: 8 → 10). The merged value should be **19** (re-check with the ratchet after merging). Both PRs also append blocks at the end of the file: keep both.
- `ROADMAP.md` and `Plans/MR9Plan.md`: both PRs append at the end. Keep both entries.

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
> - `LocalNFStageConj`: `LocalNFConj` restricted to automorphisms that permute the NF-points. It is formally weaker (implied by `LocalNFConj`) but still contains the whole local NF-stage `RecTripleIso` chain.
> - `AutPreservesNFPointsAt`, `LocalNFStageConjAt`: the instances at v.
>
> **Remaining:** both new debts, and `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift`.
>
> **Pass-through count increases** (justified in debts.txt): hDGCp 23 → 31, DeltaCharacteristic 35 → 36, DeltaCharacteristicEt 10 → 11, PivAutExtends 8 → 10, FieldLiftEtAlg 9 → 12, LocalNFConj 7 → 12, LocalNFConjAt 4 → 5, AutNFConj 6 → 7.
>
> CI is green on 9fe8099. Details: Plans/MR9Plan.md "Wave 7", ROADMAP.

## Required changes
1. Replace the claim that `LocalNFStageConj` is "strictly weaker" than `LocalNFConj` with "formally weaker (implied by `LocalNFConj`, `localNFStageConj_of_localNFConj`); it still contains the whole local NF-stage chain". This affects the debts.txt `LocalNFStageConj` line, the ROADMAP wave-7 bullet, MR9Plan l.2442 and the `LocalNFStage.lean` module docstring (l.30 and l.40–41). Only the implication is proved. Non-equivalence is not, and it would be false if both statements hold. As written, the docs suggest the hard part of step (c) shrank, but it only moved into `LocalNFStageConj`.
2. Replace the stale PR body ("skeleton, nothing proved") with an accurate description, e.g. the summary above. The manager may do this directly.
VERDICT: CHANGES NEEDED
