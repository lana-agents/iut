/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaClassPullAutLift
import Iut.EtaleTheta.ThetaYddProof
import Iut.Util.SkipPremiseIndex

/-!
# `ThetaYCompat` from the graph character and the square root of `x − X(s)` (WP-YDD)

WP-B0d's flagged identification `ThetaYCompat … PY PYdd` (`ThetaClassPullAutLift.lean`:
`ι⁻¹(Π^tp_Y) = PY` and `ι⁻¹(Π^tp_Ÿ) = PYdd`) **holds** when `PY = Ker χ` (graph character of
`tateDataCover`) and `PYdd` is the subgroup of `Ker χ` of the elements whose lifts fix a square
root `γ` of `x − X(s)`: **`thetaYCompat_of`** (proved). The first conjunct is `comap_iota_piY`;
in the second, `⊇` is `thetaYddCompat_of` and `⊆` is `lift_fix_of_iota_mem` (`L 0` contains
`φ₂(√([2]^*x − X(s)))`, from the explicit form of the chosen system, `sqrtTT_mem_L0`).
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
-- as `thetaYddCompat_of`
/-- **`ThetaYCompat` holds for `PY = Ker χ` and `PYdd = Ker χ ∩ {lifts fix √(x − X(s))}`** (see the
module docstring). -/
theorem thetaYCompat_of (PY PYdd : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (hPY : ∀ γ, γ ∈ PY ↔ TateObject.character (A := (galoisData E ℓ M false).A)
      (tateDataCover h12 hs hO ℓ M hC) V hV γ = 1)
    {γV : Ω E} (hγV : γV ^ 2 = xMod E C - algebraMap K (Ω E) (t.X s))
    (hPYdd : ∀ γ, γ ∈ PYdd ↔ (γ ∈ PY ∧ ∀ σ : (galoisData E ℓ M false).H,
      (σ : KummerTheory.Curve.Pi (galoisData E ℓ M false)) = tempToPi _ O V hV γ →
        (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) γV = γV)) :
    ThetaYCompat h2 h12 hs hO hgp hC hV PY PYdd := by
  have hY : ∀ γ, iota hgp hC O hV γ ∈ TateObject.piY (A := (dataX t.tateCurve).A)
      (tateDataX O hO hs h12) (valX hC (V := V))
      (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) ↔ γ ∈ PY := fun γ =>
    (SetLike.ext_iff.1 (comap_iota_piY h12 hs hO hgp hC hV) γ).trans (hPY γ).symm
  refine ⟨hY, fun γ => ⟨fun hγ => (hPYdd γ).2 ⟨(hY γ).1 hγ.1, fun σ hσ =>
    lift_fix_of_iota_mem h2 h12 hs hO hgp hC hV γ hγ hγV σ hσ⟩, fun hγ => ?_⟩⟩
  exact thetaYddCompat_of h2 h12 hs hO hgp hC hV PYdd
    (fun γ' hγ' => (hPY γ').1 ((hPYdd γ').1 hγ').1) hγV
    (fun γ' hγ' => ((hPYdd γ').1 hγ').2) γ hγ

end Iut.EtaleTheta.CoordChange

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
