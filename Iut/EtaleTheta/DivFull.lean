/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.DivCocycle
import Iut.Cor312.ThetaData.TwoTorsion
import Iut.Util.SkipPremiseIndex

/-!
# The `[n]`-division homomorphism takes all `n²` values (WP-DFV)

WIP.
-/

open Polynomial WeierstrassCurve

noncomputable section

namespace Iut.EtaleTheta.DivFull

/-! ### Generic points: the function field over `k(X)` -/

section Core

variable {k : Type*} [Field k] (W : WeierstrassCurve k)

/-- **Geometric irreducibility of the Weierstrass equation**: the Weierstrass polynomial is
irreducible over `k(X)` (Mathlib's `irreducible_polynomial` over `k[X]` and Gauss's lemma). -/
lemma irreducible_polynomial_ratFunc :
    Irreducible (W.toAffine.polynomial.map (algebraMap k[X] (RatFunc k))) :=
  (W.toAffine.monic_polynomial.irreducible_iff_irreducible_map_fraction_map).1
    W.toAffine.irreducible_polynomial

/-- The Weierstrass polynomial over `k(X)`. -/
abbrev polyR : (RatFunc k)[X] := W.toAffine.polynomial.map (algebraMap k[X] (RatFunc k))

instance : Fact (Irreducible (polyR W)) := ⟨irreducible_polynomial_ratFunc W⟩

/-- **The function field** `k(X)[Y] / (W)` of `W` (a field: `irreducible_polynomial_ratFunc`). -/
abbrev FF : Type _ := AdjoinRoot (polyR W)

variable {Ω : Type*} [Field Ω] [Algebra k Ω]

/-- `k(X) → Ω`, `X ↦ u`, for `u` transcendental over `k`. -/
def evalRat {u : Ω} (hu : Transcendental k u) : RatFunc k →ₐ[k] Ω :=
  RatFunc.liftAlgHom (aeval u) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (transcendental_iff_injective.1 hu))

lemma evalRat_algebraMap {u : Ω} (hu : Transcendental k u) (p : k[X]) :
    evalRat hu (algebraMap k[X] (RatFunc k) p) = aeval u p := by
  have h := RatFunc.liftAlgHom_apply_div (aeval u) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    (transcendental_iff_injective.1 hu)) p 1
  rw [map_one, div_one, map_one, div_one] at h
  exact h

lemma eval₂_polyR {u : Ω} (hu : Transcendental k u) {v : Ω}
    (h : (W⁄Ω).toAffine.Equation u v) : (polyR W).eval₂ (evalRat hu : RatFunc k →+* Ω) v = 0 := by
  rw [eval₂_map]
  have hc : ((evalRat hu : RatFunc k →+* Ω)).comp (algebraMap k[X] (RatFunc k)) =
      (aeval u : k[X] →ₐ[k] Ω).toRingHom :=
    RingHom.ext (evalRat_algebraMap hu)
  rw [hc]
  rw [Affine.equation_iff] at h
  simp only [Affine.polynomial, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    map_add, map_mul, map_pow] at h ⊢
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, aeval_C] at h ⊢
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h
  linear_combination h

/-- **The specialisation `k(W) → Ω` at a generic point** `(u, v)` (`u` transcendental). -/
def evalFF {u : Ω} (hu : Transcendental k u) {v : Ω} (h : (W⁄Ω).toAffine.Equation u v) :
    FF W →ₐ[k] Ω :=
  AdjoinRoot.liftAlgHom (polyR W) (evalRat hu) v (eval₂_polyR W hu h)

lemma evalFF_X {u : Ω} (hu : Transcendental k u) {v : Ω} (h : (W⁄Ω).toAffine.Equation u v) :
    evalFF W hu h (AdjoinRoot.of (polyR W) RatFunc.X) = u := by
  rw [evalFF, AdjoinRoot.liftAlgHom_of, ← RatFunc.algebraMap_X, evalRat_algebraMap, aeval_X]

lemma evalFF_root {u : Ω} (hu : Transcendental k u) {v : Ω} (h : (W⁄Ω).toAffine.Equation u v) :
    evalFF W hu h (AdjoinRoot.root (polyR W)) = v := by
  rw [evalFF, AdjoinRoot.liftAlgHom_root]

end Core

end Iut.EtaleTheta.DivFull
