/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaYddProof
import Iut.Util.SkipPremiseIndex

/-!
# `Ker χ` fixes the levels `K(E_{q^{N_j}})` (WP-DLA, the half (A) of `DivLineAtV`)

Let `X̲` be the curve of the Galois data `galoisData E ℓ M false` with Tate coordinates
`C • E = E_q` (`s² = q`, `‖2‖ = 1`), `χ` the graph character of `tateDataCover`, and
`levelQN j = K(E_{q^{N_j}}) ⊆ Ω(E_q)` (`N_j = 2(j+1)`) the level of the cyclic cover
`E_{q^{N_j}} → E_q`, `v ↦ v` (`ThetaLevelQuot.lean`). We prove (**`lift_fix_levelQN`**): for
every `γ ∈ Ker χ` and every lift `σ ∈ H_X̲` of the image of `γ` in `Π_X̲`, the conjugate
`φσφ⁻¹` of `σ` along `φ = omegaEquiv hC` fixes `levelQN j`, for **every** `j`.

This is the first half of `thetaYddCompat_of` (`ThetaYddProof.lean`, there only for `j = 0`):
`ι(γ) ∈ Π^tp_Y` by naturality of the graph character (`comap_iota_piY`), and
`Π^tp_Y ≤ Π^tp_{K(E_{q^{N_j}})}` is MR14's `zM j` (proved, from the `2N_j`-gon models, tfg's
`NGon.exists_object`), read through the tempered Galois correspondence
(`mem_range_muL_iff_forall`).

**Inputs actually used** (honesty requirement (1)): of `γ` only `χ(γ) = 1`; of `σ` only that it
lifts the image of `γ`; MR14's proved `zM`; no named hypothesis.
-/

universe u

open WeierstrassCurve AffOrbicurve Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.Kummer KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

open CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian IsLocalRing
  CurvesJacobian.Kummer TateCurvesTheta Anabelian Anabelian.Genuine CurvesJacobian
  CurvesJacobian.Cusp Iut.Reconstruction.HemiGenuine

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

set_option maxHeartbeats 2000000 in
-- the transports are slow to unify (not a loop), as in `thetaYddCompat_of`
/-- **`Ker χ` fixes `K(E_{q^{N_j}})` through every lift** (proved; MR14's `zM j`, see the module
docstring): for `γ` in the kernel of the graph character of `tateDataCover` and a lift `σ` of the
image of `γ` in `Π_X̲`, the conjugate of `σ` along `omegaEquiv hC` fixes `levelQN j`. -/
theorem lift_fix_levelQN (j : ℕ) (γ : TempPi (galoisData E ℓ M false) O V hV)
    (hχ : TateObject.character (A := (galoisData E ℓ M false).A)
      (tateDataCover h12 hs hO ℓ M hC) V hV γ = 1)
    (σ : (galoisData E ℓ M false).H)
    (hσ : (σ : KummerTheory.Curve.Pi (galoisData E ℓ M false)) = tempToPi _ O V hV γ) :
    galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
      (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) ∈ (levelQN h2 h12 hs j).fixingSubgroup := by
  have hY : iota hgp hC O hV γ ∈ TateObject.piY (A := (dataX t.tateCurve).A)
      (tateDataX O hO hs h12) (valX hC (V := V))
      (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) := by
    have h : γ ∈ (TateObject.character (A := (galoisData E ℓ M false).A)
        (tateDataCover h12 hs hO ℓ M hC) V hV).ker := hχ
    rw [← comap_iota_piY h12 hs hO hgp hC hV] at h
    exact h
  have hι := tempToPi_iota hgp hC O hV γ σ hσ
  exact (mem_range_muL_iff_forall (transcendental_tau t.tateCurve) (hemiL_open t) _
    (isOpen_levelQN h2 h12 hs j) O _ _ _).1
    (zM h2 h12 hs O hO _ _ j hY) ⟨_, galConj_mem hgp hC σ⟩ hι.symm

end Iut.EtaleTheta.CoordChange

-- the statement above is slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
