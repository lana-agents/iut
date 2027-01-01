/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import EllipticCurves.Torsion.TwoTorsionOrder
import EllipticCurves.Torsion.DivisionPolynomialEval

/-!
# Torsion points have coordinates integral over the base field

`isIntegral_of_nsmul_eq_zero` (WP-CEV; moved here from `CoverEtaleProof.lean` in WP-DOV so that it
can be used without the heavy imports of that file): the coordinates of an `m`-torsion point of
`E(F)`, `E` elliptic over `K` of characteristic `0`, `m ≠ 0`, are integral over `K`.
-/

open Polynomial

attribute [local instance low] Classical.propDecidable

namespace Iut.EtaleTheta.CoordChange

/-! ### Torsion points have coordinates algebraic over the base field -/

section Torsion

variable {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] (E : WeierstrassCurve K)
  [E.IsElliptic]

/-- **The coordinates of an `m`-torsion point are algebraic over `K`** (`m ≠ 0`, characteristic
`0`): `x` is a root of `ΨSq_m ≠ 0` and `(2y + a₁x + a₃)² = ΨSq_2(x)`. -/
lemma isIntegral_of_nsmul_eq_zero {m : ℕ} (hm : m ≠ 0) {x y : F}
    (h : (E.baseChange F).toAffine.Nonsingular x y)
    (hT : m • (WeierstrassCurve.Affine.Point.some x y h : (E.baseChange F).toAffine.Point) = 0) :
    IsIntegral K x ∧ IsIntegral K y := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hψ := (WeierstrassCurve.Affine.nsmul_eq_zero_iff_ψ_evalEval_eq_zero_of_isElliptic
    two_ne_zero h m).mp hT
  have hsq := WeierstrassCurve.Affine.ψ_sq_evalEval h.1 (m : ℤ)
  rw [hψ, zero_pow two_ne_zero, WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq,
    eval_map_algebraMap] at hsq
  have hm' : ((m : ℤ) : K) ≠ 0 := by exact_mod_cast hm
  have hne : E.ΨSq (m : ℤ) ≠ 0 := fun h0 => by
    have := E.leadingCoeff_ΨSq hm'
    rw [h0, leadingCoeff_zero] at this
    exact pow_ne_zero 2 hm' this.symm
  have hx : IsIntegral K x := IsAlgebraic.isIntegral ⟨_, hne, hsq.symm⟩
  refine ⟨hx, ?_⟩
  have h2 := WeierstrassCurve.Affine.ψ_sq_evalEval h.1 2
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq, eval_map_algebraMap,
    WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY] at h2
  have hw : IsIntegral K (2 * y + (E.baseChange F).a₁ * x + (E.baseChange F).a₃) :=
    IsIntegral.of_pow two_pos (h2 ▸ (show IsIntegral K (aeval x (E.ΨSq 2)) from
      (Algebra.adjoin_le (S := integralClosure K F) (Set.singleton_subset_iff.mpr hx))
        (Polynomial.aeval_mem_adjoin_singleton K x)))
  have ha₁ : (E.baseChange F).a₁ = algebraMap K F E.a₁ := rfl
  have ha₃ : (E.baseChange F).a₃ = algebraMap K F E.a₃ := rfl
  have e : y = algebraMap K F (1 / 2) *
      ((2 * y + (E.baseChange F).a₁ * x + (E.baseChange F).a₃) - algebraMap K F E.a₁ * x -
        algebraMap K F E.a₃) := by
    rw [ha₁, ha₃, map_div₀, map_one, map_ofNat]
    field_simp
    ring
  rw [e]
  exact (isIntegral_algebraMap.mul ((hw.sub (isIntegral_algebraMap.mul hx)).sub
    isIntegral_algebraMap))

end Torsion

end Iut.EtaleTheta.CoordChange
