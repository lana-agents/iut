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

variable [IsAlgClosed Ω]

/-- **Extension of an isomorphism of generic points to `Ω`**: if `(u, v)` and `(u', v')` are
solutions of the Weierstrass equation with `u, u'` transcendental over `k`, and `Ω` is algebraic
over every intermediate field containing `u, v` (resp. `u', v'`), then some `k`-automorphism of
`Ω` maps `u ↦ u'` and `v ↦ v'`. -/
theorem exists_algEquiv_of_generic {u v u' v' : Ω} (hu : Transcendental k u)
    (hu' : Transcendental k u') (h : (W⁄Ω).toAffine.Equation u v)
    (h' : (W⁄Ω).toAffine.Equation u' v')
    (halg : ∀ F : IntermediateField k Ω, u ∈ F → v ∈ F → Algebra.IsAlgebraic F Ω)
    (halg' : ∀ F : IntermediateField k Ω, u' ∈ F → v' ∈ F → Algebra.IsAlgebraic F Ω) :
    ∃ φ : Ω ≃ₐ[k] Ω, φ u = u' ∧ φ v = v' := by
  set g := evalFF W hu h
  set g' := evalFF W hu' h'
  have hmem : ∀ (f : FF W →ₐ[k] Ω) (a : FF W), f a ∈ f.fieldRange := fun f a => ⟨a, rfl⟩
  have hA : Algebra.IsAlgebraic g.range Ω := by
    have := halg g.fieldRange (evalFF_X W hu h ▸ hmem g _) (evalFF_root W hu h ▸ hmem g _)
    exact this
  have hA' : Algebra.IsAlgebraic g'.range Ω := by
    have := halg' g'.fieldRange (evalFF_X W hu' h' ▸ hmem g' _) (evalFF_root W hu' h' ▸ hmem g' _)
    exact this
  haveI : IsAlgClosure g.range Ω := ⟨inferInstance, hA⟩
  haveI : IsAlgClosure g'.range Ω := ⟨inferInstance, hA'⟩
  let ψ : g.range ≃ₐ[k] g'.range :=
    (AlgEquiv.ofInjectiveField g).symm.trans (AlgEquiv.ofInjectiveField g')
  have hψ : ∀ a : FF W, (algebraMap g'.range Ω (ψ ⟨g a, a, rfl⟩)) = g' a := by
    intro a
    have : (AlgEquiv.ofInjectiveField g).symm ⟨g a, a, rfl⟩ = a := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    change ((AlgEquiv.ofInjectiveField g') ((AlgEquiv.ofInjectiveField g).symm ⟨g a, a, rfl⟩) :
      Ω) = g' a
    rw [this]
    rfl
  let Φ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω ψ.toRingEquiv
  have hΦ : ∀ a : FF W, Φ (g a) = g' a := fun a => by
    rw [← hψ a]
    exact IsAlgClosure.equivOfEquiv_algebraMap Ω Ω ψ.toRingEquiv ⟨g a, a, rfl⟩
  refine ⟨AlgEquiv.ofRingEquiv (f := Φ) fun c => ?_, ?_, ?_⟩
  · have h1 := hΦ (algebraMap k (FF W) c)
    rwa [AlgHom.commutes, AlgHom.commutes] at h1
  · change Φ u = u'
    rw [← evalFF_X W hu h, hΦ, evalFF_X]
  · change Φ v = v'
    rw [← evalFF_root W hu h, hΦ, evalFF_root]

end Core

/-! ### The division points of the generic point -/

section Generic

open Anabelian Anabelian.Genuine CoordChange KummerTheory KummerTheory.Curve

attribute [local instance low] Classical.propDecidable

variable {K : Type*} [Field K] [CharZero K] (E : WeierstrassCurve K)

omit [CharZero K] in
/-- **The coordinates of `n P` lie in every subfield containing those of `P`.** -/
lemma mem_of_nsmul_some (F : IntermediateField K (Ω E)) {u v : Ω E}
    (h : (E⁄(Ω E)).toAffine.Nonsingular u v) (hu : u ∈ F) (hv : v ∈ F) (n : ℕ) {x y : Ω E}
    (h' : (E⁄(Ω E)).toAffine.Nonsingular x y)
    (he : n • (Affine.Point.some u v h : Pt E) = Affine.Point.some x y h') : x ∈ F ∧ y ∈ F := by
  have hF : (E⁄F).toAffine.Nonsingular ⟨u, hu⟩ ⟨v, hv⟩ :=
    (Affine.baseChange_nonsingular (W := E.toAffine) (f := F.val) F.val.injective _ _).1 h
  have hmap : Affine.Point.map (W' := E) F.val (Affine.Point.some _ _ hF) =
      Affine.Point.some u v h := rfl
  rw [← hmap, ← map_nsmul] at he
  generalize n • Affine.Point.some _ _ hF = R at he
  rcases R with _ | ⟨a, b, hab⟩
  · exact absurd he (fun h0 => by cases h0)
  · rw [Affine.Point.map_some, Affine.Point.some.injEq] at he
    exact ⟨he.1 ▸ a.2, he.2 ▸ b.2⟩

/-- On a Weierstrass curve `y` is integral over `K` as soon as `x` is. -/
lemma isIntegral_y {x y : Ω E} (h : (E⁄(Ω E)).toAffine.Nonsingular x y) (hx : _root_.IsIntegral K x) :
    _root_.IsIntegral K y := by
  have h2 := WeierstrassCurve.Affine.ψ_sq_evalEval h.1 2
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq, eval_map_algebraMap,
    WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY] at h2
  have hw : _root_.IsIntegral K (2 * y + (E⁄(Ω E)).a₁ * x + (E⁄(Ω E)).a₃) :=
    IsIntegral.of_pow two_pos (h2 ▸ (show _root_.IsIntegral K (aeval x (E.ΨSq 2)) from
      (Algebra.adjoin_le (S := integralClosure K (Ω E)) (Set.singleton_subset_iff.mpr hx))
        (Polynomial.aeval_mem_adjoin_singleton K x)))
  have ha₁ : (E⁄(Ω E)).a₁ = algebraMap K (Ω E) E.a₁ := rfl
  have ha₃ : (E⁄(Ω E)).a₃ = algebraMap K (Ω E) E.a₃ := rfl
  have e : y = algebraMap K (Ω E) (1 / 2) *
      ((2 * y + (E⁄(Ω E)).a₁ * x + (E⁄(Ω E)).a₃) - algebraMap K (Ω E) E.a₁ * x -
        algebraMap K (Ω E) E.a₃) := by
    rw [ha₁, ha₃, map_div₀, map_one, map_ofNat]
    field_simp
    ring
  rw [e]
  exact (isIntegral_algebraMap.mul ((hw.sub (isIntegral_algebraMap.mul hx)).sub
    isIntegral_algebraMap))

end Generic

end Iut.EtaleTheta.DivFull
