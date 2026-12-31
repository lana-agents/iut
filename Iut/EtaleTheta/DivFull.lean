/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.DivCocycle
import Iut.Cor312.ThetaData.TwoTorsion
import Iut.Util.SkipPremiseIndex

/-!
# The `[n]`-division homomorphism on `Δ_X` is onto `E[n]` (WP-DFV)

Setting (generic, as in `EtaleTheta/DivCocycle.lean`): an elliptic curve `E` over a field `K` of
characteristic `0`, `Ω = Ω(E)` the algebraic closure of `K(E)`, `k̄ = kbar K Ω` the algebraic
closure of `K` in `Ω`, `X = E ∖ {O}` with Galois data `dataXG E` and
`Δ_X = Ker(Π_X → G_K)`, and `Q_n = Qpt E n` the chosen `n`-division point of the generic point
`G = (x, y)`. WP-VLO constructed `divCocHom E n : Δ_X →* E(Ω)`, `σ ↦ σ(Q_n) − Q_n`.

This file **proves**, with no named hypothesis:

* `card_range_divCocHom`, `card_range_divFam`: for `n > 0` the range of the division homomorphism
  is all of `E[n](Ω)`, so it has exactly `n²` elements. This gives `DivFullV`
  (`MonoTheta/VertexLineLevels.lean`, `divFullV`).

## The proof

1. **Geometric irreducibility** (`irreducible_polynomial_ratFunc`): for any field `k` the
   Weierstrass polynomial is irreducible over `k(X)` (Mathlib's `irreducible_polynomial` over the
   domain `k[X]` and Gauss's lemma). So `FF W = k(X)[Y]/(W)` is a field. Since `u` is
   transcendental over `k`, any solution `(u, v) ∈ Ω²` of the Weierstrass equation gives an
   embedding `evalFF : FF W → Ω`, `X ↦ u`, `Y ↦ v`.
2. **Extension** (`exists_algEquiv_of_generic`): for two such solutions `(u, v)`, `(u', v')` with
   `Ω` algebraic over every subfield containing them, `evalFF' ∘ evalFF⁻¹` extends to a
   `k`-automorphism of `Ω` (Mathlib's `IsAlgClosure.equivOfEquiv`).
3. **Translations** (`exists_map_eq_add`): if `n P = G` and `n T = 0`, then `P = (u, v)` and
   `P + T = (u', v')` with `u, u'` transcendental over `K` (otherwise `x(G)` would be algebraic,
   contradicting `transcendental_xG`), hence over `k̄`. Every subfield containing `u, v` contains
   `x(G)` (`mem_of_nsmul_some`), and `Ω` is algebraic over `K(x)`. Step 2 with `k = k̄` and
   `W = E ⊗ k̄` gives `φ ∈ Aut(Ω / k̄)` with `φ(P) = P + T`.
4. **In `Δ_X`** (`exists_divCoc_eq`): `φ(G) = φ(n Q_n) = n (Q_n + T) = G`, so `φ` fixes `K(x)`
   (`toGx`), lies in `H_X = Stab(G)` and fixes `k̄`. So it lies in `Δ`, and
   `divCoc(φ) = φ(Q_n) − Q_n = T`.
5. **Count**: `#E[n](Ω) = n²` (the stack's `Iut.card_torsionBy_eq_sq'`, proved; `Ω` is
   algebraically closed of characteristic `0`).

This is the function-field form of the classical fact that the geometric Galois group of
`[n] : E → E` is `E[n]`, acting by translations ([Silverman, AEC] Thm. III.4.10(c) with
Cor. III.6.4(b); AEC is not in `references/`, and the numbering is not checked against the book).
Nothing from AEC is assumed: every step above is proved here or in the stack.
-/

open Polynomial WeierstrassCurve

noncomputable section

universe u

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
  have h := RatFunc.liftAlgHom_apply_div (aeval u)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.1 hu))
    p 1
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

open Anabelian Anabelian.Genuine CoordChange KummerTheory KummerTheory.Curve AffOrbicurve

attribute [local instance low] Classical.propDecidable

variable {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K)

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
lemma isIntegral_y {x y : Ω E} (h : (E⁄(Ω E)).toAffine.Nonsingular x y)
    (hx : _root_.IsIntegral K x) :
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

variable [E.IsElliptic]

/-- **A division point of the generic point is generic**: if `n P = G` for `P = (u, v)`, then `u`
is transcendental over `K` (else `u`, `v` and hence `x = x(G)` would be algebraic over `K`). -/
lemma transcendental_of_nsmul_eq {u v : Ω E} (h : (E⁄(Ω E)).toAffine.Nonsingular u v) {n : ℕ}
    (hn : n • (Affine.Point.some u v h : Pt E) = genericPoint E) : Transcendental K u := by
  intro hu
  have hu' : _root_.IsIntegral K u := hu.isIntegral
  have hv := isIntegral_y E h hu'
  have hx := (mem_of_nsmul_some E (algebraicClosure K (Ω E)) h (mem_algebraicClosure_iff'.2 hu')
    (mem_algebraicClosure_iff'.2 hv) n (nonsingular_generic E) hn).1
  exact transcendental_xG E (mem_algebraicClosure_iff'.1 hx).isAlgebraic

omit [CharZero K] in
/-- If `n P = G` for `P = (u, v)`, then `Ω` is algebraic over every subfield containing `u, v`
(it contains `x = x(G)`, and `Ω` is algebraic over `K(x)`). -/
lemma isAlgebraic_of_nsmul_eq {u v : Ω E} (h : (E⁄(Ω E)).toAffine.Nonsingular u v) {n : ℕ}
    (hn : n • (Affine.Point.some u v h : Pt E) = genericPoint E)
    (F : IntermediateField (kbar K (Ω E)) (Ω E)) (hu : u ∈ F) (hv : v ∈ F) :
    Algebra.IsAlgebraic F (Ω E) := by
  have hx := (mem_of_nsmul_some E (F.restrictScalars K) h hu hv n (nonsingular_generic E) hn).1
  have hle : K₀ K (xG E) ≤ F.restrictScalars K := IntermediateField.adjoin_simple_le_iff.2 hx
  refine ⟨fun z => ?_⟩
  have hz : IsAlgebraic (K₀ K (xG E)) z := Algebra.IsAlgebraic.isAlgebraic z
  exact IsAlgebraic.tower_top_of_subalgebra_le (A := (K₀ K (xG E)).toSubalgebra)
    (B := (F.restrictScalars K).toSubalgebra) hle hz

omit [CharZero K] [E.IsElliptic] in
/-- `(E ⊗ k̄) ⊗ Ω = E ⊗ Ω`. -/
lemma baseChange_kbar :
    (E⁄(kbar K (Ω E)))⁄(Ω E) = E⁄(Ω E) :=
  E.map_baseChange (IsScalarTower.toAlgHom K (kbar K (Ω E)) (Ω E))

/-- **Translations of the division points** (the geometric Galois group of `[n]` contains all
translations by `E[n]`): if `n P = G` and `n T = 0`, some automorphism of `Ω` over `k̄` maps `P` to
`P + T`. -/
theorem exists_map_eq_add {P : Pt E} {n : ℕ} (hn : n • P = genericPoint E) {T : Pt E}
    (hT : n • T = 0) :
    ∃ φ : Ω E ≃ₐ[kbar K (Ω E)] Ω E,
      Affine.Point.map (W' := E) (S := K) (φ.restrictScalars K).toAlgHom
        P = P + T := by
  have hG0 : genericPoint E ≠ 0 := fun h0 => by cases h0
  have hPT : n • (P + T) = genericPoint E := by rw [smul_add, hn, hT, add_zero]
  rcases P with _ | ⟨u, v, h⟩
  · exact absurd (hn.symm.trans (smul_zero n)) hG0
  rcases hQ : Affine.Point.some u v h + T with _ | ⟨u', v', h'⟩
  · rw [hQ] at hPT
    exact absurd (hPT.symm.trans (smul_zero n)) hG0
  rw [hQ] at hPT
  have heq : ∀ {a b : Ω E}, (E⁄(Ω E)).toAffine.Equation a b →
      ((E⁄(kbar K (Ω E)))⁄(Ω E)).toAffine.Equation a b := fun hab => by
    rwa [baseChange_kbar]
  obtain ⟨φ, hφu, hφv⟩ := exists_algEquiv_of_generic (E⁄(kbar K (Ω E)))
    (transcendental_of_nsmul_eq E h hn).algebraicClosure
    (transcendental_of_nsmul_eq E h' hPT).algebraicClosure (heq h.1) (heq h'.1)
    (isAlgebraic_of_nsmul_eq E h hn) (isAlgebraic_of_nsmul_eq E h' hPT)
  refine ⟨φ, ?_⟩
  rw [Affine.Point.map_some]
  congr 1

end Generic

/-! ### The division homomorphism on `Δ_X` is onto `E[n]` -/

section Delta

open Anabelian Anabelian.Genuine CoordChange KummerTheory KummerTheory.Curve AffOrbicurve
  Pi1.Orbifold Iut.EtaleTheta.DivCocycle

attribute [local instance low] Classical.propDecidable

variable {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]

local notation "Gx" => Ω E ≃ₐ[K₀ K (xG E)] Ω E

/-- An automorphism of `Ω` over `k̄` fixing `x = x(G)` is an automorphism over `K(x)`. -/
def toGx (φ : Ω E ≃ₐ[kbar K (Ω E)] Ω E) (hx : φ (xG E) = xG E) : Gx :=
  AlgEquiv.ofRingEquiv (f := φ.toRingEquiv) fun c => by
    have hext : ((φ.restrictScalars K).toAlgHom.comp (K₀ K (xG E)).val) = (K₀ K (xG E)).val :=
      IntermediateField.adjoin_algHom_ext K fun y hy => by
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact hx
    exact DFunLike.congr_fun hext c

omit [CharZero K] [E.IsElliptic] in
lemma toGx_apply (φ : Ω E ≃ₐ[kbar K (Ω E)] Ω E) (hx : φ (xG E) = xG E) (z : Ω E) :
    toGx E φ hx z = φ z := rfl

omit [E.IsElliptic] in
lemma act_toGx (φ : Ω E ≃ₐ[kbar K (Ω E)] Ω E) (hx : φ (xG E) = xG E) (R : Pt E) :
    act E (galHom E (toGx E φ hx)) R =
      Affine.Point.map (W' := E) (S := K) (φ.restrictScalars K).toAlgHom R := by
  rcases R with _ | ⟨a, b, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    congr 1
    · exact galEquiv_symm_apply E _ a
    · exact galEquiv_symm_apply E _ b

/-- **Every `n`-torsion point is a value of the division cocycle on `Δ`**: for `n > 0` and
`n T = 0` there is `σ ∈ H_X` with trivial image in `G_K` and `σ(Q_n) − Q_n = T`. -/
theorem exists_divCoc_eq {n : ℕ} (hn : 0 < n) {T : Pt E} (hT : n • T = 0) :
    ∃ σ : (dataXG E).H, σ ∈ deltaH (dataXG E) ∧ divCoc E n σ = T := by
  obtain ⟨φ, hφ⟩ := exists_map_eq_add E (nsmul_Qpt E hn) hT
  have hG : Affine.Point.map (W' := E) (S := K) (φ.restrictScalars K).toAlgHom (genericPoint E) =
      genericPoint E := by
    rw [← nsmul_Qpt E hn, map_nsmul, hφ, smul_add, hT, add_zero]
  have hG' := hG
  rw [Genuine.genericPoint, Affine.Point.map_some, Affine.Point.some.injEq] at hG'
  have hx : φ (xG E) = xG E := hG'.1
  have hH : toGx E φ hx ∈ (dataXG E).H := by
    change galHom E (toGx E φ hx) ∈ Hgp E 1 ⊥ false
    rw [mem_Hgp_false, act_toGx]
    have h1 : Qpt E 1 = genericPoint E := (compatible_divSys_of_charZero E).1
    rw [h1, hG, sub_self]
    exact zero_mem _
  refine ⟨⟨toGx E φ hx, hH⟩, ?_, ?_⟩
  · rw [mem_deltaH_iff]
    intro z hz
    exact φ.commutes ⟨z, mem_algebraicClosure_iff.2 hz⟩
  · change act E (galHom E (toGx E φ hx)) (Qpt E n) - Qpt E n = T
    rw [act_toGx, hφ, add_sub_cancel_left]

/-- **The range of the division homomorphism on `Δ_X` is all of `E[n]`.** -/
theorem mem_range_divCocHom (n : ℕ) [NeZero n] {T : Pt E} (hT : n • T = 0) :
    Multiplicative.ofAdd T ∈ (divCocHom E n).range := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨σ, hσ, he⟩ := exists_divCoc_eq E hn hT
  refine ⟨⟨(σ : Pi (dataXG E)), mk_mem_deltaPi_iff.2 hσ⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [divCocHom_apply]
  change divCocPi E n (σ : Pi (dataXG E)) = T
  rw [divCocPi_mk E hn]
  exact he

/-- **`#Im(divCocHom E n) = n²`** (proved; `#E[n](Ω) = n²`, `Iut.card_torsionBy_eq_sq'`). -/
theorem card_range_divCocHom (n : ℕ) [NeZero n] :
    Nat.card (divCocHom E n).range = n ^ 2 := by
  have e : (divCocHom E n).range ≃ AddSubgroup.torsionBy (Pt E) (n : ℤ) :=
    { toFun := fun y => ⟨Multiplicative.toAdd (y : Multiplicative (Pt E)), by
        obtain ⟨x, hx⟩ := y.2
        rw [mem_torsionBy_iff', natCast_zsmul, ← hx]
        exact nsmul_divCocHom E n x⟩
      invFun := fun T => ⟨Multiplicative.ofAdd (T : Pt E), mem_range_divCocHom E n (by
        have := (mem_torsionBy_iff' _ _).1 T.2
        rwa [natCast_zsmul] at this)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact card_torsionBy_eq_sq' (E⁄(Ω E)) n (NeZero.ne n)

/-- **`#Im(divFam E n) = n²`** for `n > 0`. -/
theorem card_range_divFam {n : ℕ} (hn : 0 < n) : Nat.card (divFam E n).range = n ^ 2 := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [divFam, dif_neg hn.ne']
  exact card_range_divCocHom E n

end Delta

end Iut.EtaleTheta.DivFull

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
