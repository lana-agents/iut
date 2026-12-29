/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaRootTemp
import Iut.EtaleTheta.MulByNGalois
import Iut.Util.SkipPremiseIndex
import EllipticCurves.Torsion.TwoTorsionOrder
import EllipticCurves.Torsion.DivisionPolynomialEval

/-!
# The genuine cover `X̲ → X` is finite étale (WP-CEV)
-/

universe u

open Polynomial AffOrbicurve Pi1.Orbifold

noncomputable section

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable
set_option pp.rawOnError true

/-! ### Inertia fixes the elements algebraic over the constants -/

section Inertia

variable {k : Type*} {P Ω : Type u} [Field k] [Field P] [Field Ω] [Algebra k Ω] [Algebra P Ω]

/-- An element of `Ω` integral over a field `k ⊆ W` lies in the valuation subring `W`. -/
lemma mem_of_isIntegral {W : ValuationSubring Ω} (hk : ∀ c : k, algebraMap k Ω c ∈ W) {a : Ω}
    (ha : IsIntegral k a) : a ∈ W := by
  let f : k →+* W := (algebraMap k Ω).codRestrict W.toSubring hk
  have h : IsIntegral W a :=
    IsIntegral.map_of_comp_eq f (RingHom.id Ω) (RingHom.ext fun _ => rfl) ha
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hb]
  exact b.2

/-- **An inertia element fixes every element algebraic over the constants**: if `k ⊆ W`,
`σ ∈ I_W` and `a`, `σ a` are integral over `k`, then `σ a = a` (`σ a - a` is integral over `k`,
so it is `0` or a unit of `W`, and it lies in the maximal ideal of `W`). -/
lemma inertia_fix_of_isIntegral {W : ValuationSubring Ω} (hk : ∀ c : k, algebraMap k Ω c ∈ W)
    {σ : Ω ≃ₐ[P] Ω} (hσ : σ ∈ GaloisPi1.inertia (P := P) W) {a : Ω} (ha : IsIntegral k a)
    (hσa : IsIntegral k (σ a)) : σ a = a := by
  by_contra hne
  have hd0 : σ a - a ≠ 0 := sub_ne_zero.mpr hne
  have hd : IsIntegral k (σ a - a) := hσa.sub ha
  have hlt : W.valuation (σ a - a) < 1 := hσ a (mem_of_isIntegral hk ha)
  have hinv : (σ a - a)⁻¹ ∈ W := mem_of_isIntegral hk hd.inv
  have h1 : 1 < W.valuation (σ a - a)⁻¹ := by
    rw [Valuation.one_lt_val_iff _ (inv_ne_zero hd0), inv_inv]
    exact hlt
  exact absurd ((ValuationSubring.valuation_le_one_iff W _).mpr hinv) (not_le.mpr h1)

end Inertia

/-! ### Torsion points have coordinates algebraic over the constants -/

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
  have hψ := (WeierstrassCurve.Affine.nsmul_eq_zero_iff_ψ_evalEval_eq_zero_of_isElliptic two_ne_zero h m).mp hT
  have hsq := WeierstrassCurve.Affine.ψ_sq_evalEval h.1 (m : ℤ)
  rw [hψ, zero_pow two_ne_zero, WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq, eval_map_algebraMap] at hsq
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
      ((2 * y + (E.baseChange F).a₁ * x + (E.baseChange F).a₃) - algebraMap K F E.a₁ * x - algebraMap K F E.a₃) := by
    rw [ha₁, ha₃, map_div₀, map_one, map_ofNat]
    field_simp
    ring
  rw [e]
  exact (isIntegral_algebraMap.mul ((hw.sub (isIntegral_algebraMap.mul hx)).sub
    isIntegral_algebraMap))

end Torsion

end Iut.EtaleTheta.CoordChange

end

skip_premise_index
