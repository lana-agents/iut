/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.Genuine.Cover
import Iut.Anabelian.Genuine.Orbifold
import EllipticCurves.FunctionField.ConstantFieldDomain
import Mathlib.FieldTheory.LinearDisjoint

/-!
# Geometric connectedness of the model orbicurves (MR20, debt H3, étale half)

Let `E / k` be an elliptic curve over a field of characteristic `0`, `Ω` the algebraic closure of
`k(E)` of `Iut.Anabelian.Genuine.Basic` and `k̄ ⊆ Ω` the algebraic closure of `k` in `Ω`. For the
model orbicurve `X = (E, ℓ, M, ±)` the restriction to the constants
`Aut(Ω / F_X) = Hgp E ℓ M pm → Gal(k̄ / k)` is **surjective** (geometric connectedness of `X`
over `k`): `exists_mem_Hgp_restrict`.

The proof is field theory in `Ω`:

* the division point `Q_ℓ = (x_Q, y_Q)` (`ℓ Q_ℓ = G`, `Qpt`) has transcendental `x`-coordinate
  (`transcendental_of_nsmul_eq_some`: otherwise `Q_ℓ`, hence `G = ℓ Q_ℓ`, would be defined over
  `k̄`; the coordinates of multiples stay in any field containing those of the point,
  `mem_of_nsmul_eq_some`);
* hence `k[E] → Ω`, `(x, y) ↦ (x_Q, y_Q)` is injective and extends to `k(E) ≅ k(Q_ℓ) ⊆ Ω`
  (`ffEmb`), and `k(Q_ℓ) ⊗_k k̄` is a domain (elliptic-curves'
  `WeierstrassCurve.Affine.isDomain_tensor_functionField`, the geometric integrality of `E`);
* `k(Q_ℓ) ⊗_k k̄` is then a field, and every `g ∈ Gal(k̄ / k)` extends to an automorphism of `Ω`
  over `k(Q_ℓ)` (`exists_algEquiv_restrict`, mathlib's
  `IntermediateField.exists_algHom_of_splits'`);
* `k(x) ⊆ k(Q_ℓ)` (`x` is a coordinate of `ℓ Q_ℓ`), so this automorphism lies in `Gal E`, and it
  fixes `Q_ℓ`, so it lies in `Hgp E ℓ M pm` (`QField_fixing_le`).
-/

namespace Iut.Anabelian.Genuine

universe u

open WeierstrassCurve Polynomial

open scoped TensorProduct

noncomputable section

/-! ### Lifting automorphisms of the constants -/

section Lift

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

/-- **Lifting automorphisms of the constants.** Let `K ⊆ Ω` be an intermediate field over which
`Ω` is algebraic and such that `K ⊗_k k̄` is a domain (`k̄` the algebraic closure of `k` in `Ω`).
Every automorphism `g` of `k̄ / k` extends to an automorphism of `Ω` over `K`. -/
theorem exists_algEquiv_restrict (K : IntermediateField k Ω) [Algebra.IsAlgebraic K Ω]
    [IsDomain (K ⊗[k] algebraicClosure k Ω)]
    (g : algebraicClosure k Ω ≃ₐ[k] algebraicClosure k Ω) :
    ∃ σ : Ω ≃ₐ[K] Ω, ∀ c : algebraicClosure k Ω, σ c = g c := by
  have hT : IsField (K ⊗[k] (algebraicClosure k Ω)) :=
    Algebra.TensorProduct.isField_of_isAlgebraic k K (algebraicClosure k Ω) (Or.inr inferInstance)
  letI : Field (K ⊗[k] (algebraicClosure k Ω)) := hT.toField
  let ψ₁ : K ⊗[k] (algebraicClosure k Ω) →ₐ[k] Ω :=
    Algebra.TensorProduct.productMap K.val (algebraicClosure k Ω).val
  let ψ₂ : K ⊗[k] (algebraicClosure k Ω) →ₐ[k] Ω :=
    Algebra.TensorProduct.productMap K.val ((algebraicClosure k Ω).val.comp g.toAlgHom)
  letI : Algebra (K ⊗[k] (algebraicClosure k Ω)) Ω := ψ₁.toRingHom.toAlgebra
  haveI : IsScalarTower k (K ⊗[k] (algebraicClosure k Ω)) Ω :=
    IsScalarTower.of_algebraMap_eq fun c => (ψ₁.commutes c).symm
  have hint : ∀ s : Ω, IsIntegral (K ⊗[k] (algebraicClosure k Ω)) s := fun s => by
    have h := IsIntegral.map_of_comp_eq (algebraMap K (K ⊗[k] (algebraicClosure k Ω)))
      (RingHom.id Ω)
      (RingHom.ext fun a => by
        change ψ₁ (a ⊗ₜ 1) = (a : Ω)
        simp [ψ₁]) (Algebra.IsIntegral.isIntegral (R := K) s)
    simpa using h
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits' (F := k) (E := Ω) (K := Ω)
    (L := K ⊗[k] (algebraicClosure k Ω)) ψ₂ fun s => ⟨hint s, IsAlgClosed.splits _⟩
  have hφψ : ∀ t, φ (ψ₁ t) = ψ₂ t := fun t => congrArg (fun f : _ →ₐ[k] Ω => f t) hφ
  have hK : ∀ a : K, φ a = a := fun a => by
    have := hφψ (a ⊗ₜ 1)
    simpa [ψ₁, ψ₂] using this
  let φK : Ω →ₐ[K] Ω :=
    { φ.toRingHom with
      commutes' := fun a => hK a }
  refine ⟨AlgEquiv.ofBijective φK (Algebra.IsAlgebraic.algHom_bijective φK), fun c => ?_⟩
  have := hφψ (1 ⊗ₜ c)
  simp only [ψ₁, ψ₂, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul,
    AlgHom.comp_apply] at this
  exact this

end Lift

/-! ### Points with transcendental coordinates -/

section Point

-- the group law on `E(Ω)` needs `DecidableEq Ω`
attribute [local instance low] Classical.propDecidable

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (E : WeierstrassCurve k)

lemma eval₂_polynomial_eq_zero {x y : Ω} (h : (E⁄Ω).toAffine.Equation x y) :
    E.toAffine.polynomial.eval₂ (eval₂RingHom (algebraMap k Ω) x) y = 0 := by
  rw [eval₂_eval₂RingHom_apply, ← Affine.map_polynomial]
  exact h

/-- The `k`-algebra map `k[E] → Ω` sending the generic point to a point `(x, y)` of `E(Ω)`. -/
def coordHomAt {x y : Ω} (h : (E⁄Ω).toAffine.Equation x y) :
    E.toAffine.CoordinateRing →ₐ[k] Ω where
  toRingHom := AdjoinRoot.lift (eval₂RingHom (algebraMap k Ω) x) y (eval₂_polynomial_eq_zero E h)
  commutes' c := by
    change AdjoinRoot.lift _ _ (eval₂_polynomial_eq_zero E h) (AdjoinRoot.of _ (C c)) = _
    rw [AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_C]

lemma coordHomAt_X {x y : Ω} (h : (E⁄Ω).toAffine.Equation x y) :
    coordHomAt E h (Affine.CoordinateRing.mk E.toAffine (C X)) = x := by
  change AdjoinRoot.lift _ _ (eval₂_polynomial_eq_zero E h) (AdjoinRoot.of _ X) = _
  rw [AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_X]

lemma coordHomAt_Y {x y : Ω} (h : (E⁄Ω).toAffine.Equation x y) :
    coordHomAt E h (Affine.CoordinateRing.mk E.toAffine X) = y := by
  change AdjoinRoot.lift _ _ (eval₂_polynomial_eq_zero E h) (AdjoinRoot.root _) = _
  rw [AdjoinRoot.lift_root]

/-- `k[E] → Ω` is injective at a point with transcendental `x`-coordinate (`k[E]` is integral over
`k[x]`, on which the map is injective). -/
lemma coordHomAt_injective {x y : Ω} (h : (E⁄Ω).toAffine.Equation x y)
    (hx : Transcendental k x) : Function.Injective (coordHomAt E h) := by
  haveI : Module.Finite k[X] E.toAffine.CoordinateRing :=
    Module.Finite.of_basis (Affine.CoordinateRing.basis E.toAffine)
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hker : RingHom.ker (coordHomAt E h).toRingHom = ⊥ := by
    refine Ideal.eq_bot_of_comap_eq_bot (R := k[X]) ?_
    rw [eq_bot_iff]
    intro p hp
    rw [Ideal.mem_comap, RingHom.mem_ker] at hp
    have : aeval x p = 0 := by
      rw [← hp]
      change _ = AdjoinRoot.lift _ _ (eval₂_polynomial_eq_zero E h) (AdjoinRoot.of _ p)
      rw [AdjoinRoot.lift_of, coe_eval₂RingHom, aeval_def]
    by_contra hp0
    exact hx ⟨p, hp0, this⟩
  have : a ∈ RingHom.ker (coordHomAt E h).toRingHom := ha
  rwa [hker, Ideal.mem_bot] at this

/-- **The embedding `k(E) → Ω` at a point `(x, y)` with `x` transcendental over `k`.** -/
def ffEmb {x y : Ω} (h : (E⁄Ω).toAffine.Equation x y) (hx : Transcendental k x) :
    E.toAffine.FunctionField →ₐ[k] Ω :=
  IsFractionRing.liftAlgHom (coordHomAt_injective E h hx)

lemma ffEmb_algebraMap {x y : Ω} (h : (E⁄Ω).toAffine.Equation x y) (hx : Transcendental k x)
    (a : E.toAffine.CoordinateRing) :
    ffEmb E h hx (algebraMap _ E.toAffine.FunctionField a) = coordHomAt E h a :=
  IsFractionRing.lift_algebraMap (coordHomAt_injective E h hx) a

lemma mem_fieldRange_ffEmb {x y : Ω} (h : (E⁄Ω).toAffine.Equation x y)
    (hx : Transcendental k x) :
    x ∈ (ffEmb E h hx).fieldRange ∧ y ∈ (ffEmb E h hx).fieldRange :=
  ⟨⟨_, (ffEmb_algebraMap E h hx _).trans (coordHomAt_X E h)⟩,
    ⟨_, (ffEmb_algebraMap E h hx _).trans (coordHomAt_Y E h)⟩⟩

/-- **Coordinates of multiples.** If the coordinates of a point of `E(Ω)` lie in an intermediate
field `L`, so do those of its multiples. -/
lemma mem_of_nsmul_eq_some (L : IntermediateField k Ω) {x y : Ω}
    (h : (E⁄Ω).toAffine.Nonsingular x y) (hx : x ∈ L) (hy : y ∈ L) (n : ℕ) {x' y' : Ω}
    (h' : (E⁄Ω).toAffine.Nonsingular x' y')
    (hn : n • Affine.Point.some x y h = Affine.Point.some x' y' h') : x' ∈ L ∧ y' ∈ L := by
  have hL : (E⁄L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
    (Affine.baseChange_nonsingular (W := E) (f := L.val) Subtype.val_injective _ _).mp h
  have hP : Affine.Point.some x y h =
      Affine.Point.map (W' := E) L.val (Affine.Point.some _ _ hL) := rfl
  rw [hP, ← map_nsmul] at hn
  generalize n • Affine.Point.some (W' := (E⁄L).toAffine) _ _ hL = Q at hn
  rcases Q with _ | ⟨a, b, hab⟩
  · change Affine.Point.zero = _ at hn
    cases hn
  · rw [Affine.Point.map_some, Affine.Point.some.injEq] at hn
    exact ⟨hn.1 ▸ a.2, hn.2 ▸ b.2⟩

/-- **Division points of a point with transcendental coordinate have transcendental
coordinate.** -/
lemma transcendental_of_nsmul_eq_some [IsAlgClosed Ω] {x y : Ω}
    (h : (E⁄Ω).toAffine.Nonsingular x y) (n : ℕ) {x' y' : Ω}
    (h' : (E⁄Ω).toAffine.Nonsingular x' y')
    (hn : n • Affine.Point.some x y h = Affine.Point.some x' y' h') (hx' : Transcendental k x') :
    Transcendental k x := by
  intro hx
  set L := algebraicClosure k Ω
  have hxL : x ∈ L := mem_algebraicClosure_iff.2 hx
  have hyL : y ∈ L := by
    have hint : IsIntegral L y := by
      have heq := h.1
      rw [Affine.equation_iff] at heq
      set xx : L := ⟨x, hxL⟩
      set b : L := algebraMap k L E.a₁ * xx + algebraMap k L E.a₃
      set c : L := xx ^ 3 + algebraMap k L E.a₂ * xx ^ 2 + algebraMap k L E.a₄ * xx +
        algebraMap k L E.a₆
      refine ⟨X ^ 2 + (C b * X - C c), monic_X_pow_add ?_, ?_⟩
      · refine (degree_sub_le _ _).trans_lt ?_
        refine max_lt ((degree_C_mul_X_le _).trans_lt (by norm_num)) ?_
        exact degree_C_le.trans_lt (by norm_num)
      · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, b, c, xx]
        simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at heq
        change y ^ 2 + ((algebraMap k Ω E.a₁ * x + algebraMap k Ω E.a₃) * y -
          (x ^ 3 + algebraMap k Ω E.a₂ * x ^ 2 + algebraMap k Ω E.a₄ * x +
            algebraMap k Ω E.a₆)) = 0
        linear_combination heq
    exact mem_algebraicClosure_iff.2 (hint.isAlgebraic.restrictScalars k)
  exact hx' (mem_algebraicClosure_iff.1 (mem_of_nsmul_eq_some E L h hxL hyL n h' hn).1)

variable [IsAlgClosed Ω]

/-- **`k(E) ⊗_k k̄` is a domain**, for the copy of `k(E)` in `Ω` at a point with transcendental
`x`-coordinate (elliptic-curves' `isDomain_tensor_functionField`). -/
lemma isDomain_tensor_ffEmb {x y : Ω} (h : (E⁄Ω).toAffine.Equation x y)
    (hx : Transcendental k x) :
    IsDomain ((ffEmb E h hx).fieldRange ⊗[k] algebraicClosure k Ω) := by
  let e₁ : (ffEmb E h hx).fieldRange ≃ₐ[k] E.toAffine.FunctionField :=
    (AlgEquiv.ofInjectiveField (ffEmb E h hx)).symm
  let e₂ : algebraicClosure k Ω ≃ₐ[k] AlgebraicClosure k :=
    IsAlgClosure.equiv k (algebraicClosure k Ω) (AlgebraicClosure k)
  let e := (Algebra.TensorProduct.congr e₁ e₂).trans
    (Algebra.TensorProduct.comm k E.toAffine.FunctionField (AlgebraicClosure k))
  exact Function.Injective.isDomain e.toRingEquiv.toRingHom e.injective

end Point

/-! ### Geometric connectedness of the model orbicurves -/

section Genuine

variable {k : Type u} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]

open scoped Classical in
/-- In characteristic `0`, `Gal(Ω / P)` is the group of automorphisms of `Ω` over `k(x)`: an
automorphism fixing an intermediate field containing `x` is an element of `Gal E`. -/
def galOfFix (K : IntermediateField k (Ω E)) (hK : xG E ∈ K) (σ : Ω E ≃ₐ[K] Ω E) : Gal E :=
  { σ.toRingEquiv with
    commutes' := fun r => by
      have hle : xLine E ≤ K := by
        rw [xLine, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact hK
      obtain ⟨n, z, hz⟩ := (mem_perfectClosure_iff_pow_mem 1).1 r.2
      have hr : (r : Ω E) ∈ K := by
        rw [one_pow, pow_one] at hz
        rw [← hz]
        exact hle z.2
      exact σ.commutes ⟨r, hr⟩ }

omit [E.IsElliptic] in
lemma galOfFix_apply (K : IntermediateField k (Ω E)) (hK : xG E ∈ K) (σ : Ω E ≃ₐ[K] Ω E)
    (z : Ω E) : galOfFix E K hK σ z = σ z := rfl

open scoped Classical in
/-- **Geometric connectedness of the model orbicurves** (characteristic `0`): every automorphism
`g` of the algebraic closure `k̄` of `k` in `Ω` is the restriction of an element of
`Aut(Ω / F_X) = Hgp E ℓ M pm`; in fact of one fixing `Q_ℓ`. -/
theorem exists_mem_Hgp_restrict (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point) (pm : Bool)
    (g : algebraicClosure k (Ω E) ≃ₐ[k] algebraicClosure k (Ω E)) :
    ∃ σ ∈ Hgp E ℓ M pm, ∀ c : algebraicClosure k (Ω E), σ c = g c := by
  have hQ := effLevel_smul_Qpt E (compatible_divSys_of_charZero E) ℓ
  rcases hQq : Qpt E ℓ with _ | ⟨xQ, yQ, hQns⟩
  · rw [hQq] at hQ
    exact absurd (hQ.symm.trans (smul_zero _)) (Affine.Point.some_ne_zero (nonsingular_generic E))
  rw [hQq] at hQ
  have hxQ : Transcendental k xQ :=
    transcendental_of_nsmul_eq_some E hQns _ (nonsingular_generic E) hQ (transcendental_xG E)
  set φ := ffEmb E hQns.1 hxQ
  set K := φ.fieldRange
  have hmem := mem_fieldRange_ffEmb E hQns.1 hxQ
  have hxG : xG E ∈ K :=
    (mem_of_nsmul_eq_some E K hQns hmem.1 hmem.2 _ (nonsingular_generic E) hQ).1
  haveI : Algebra.IsAlgebraic K (Ω E) := ⟨fun z => by
    have hle : (xLine E).toSubalgebra ≤ K.toSubalgebra := by
      intro a ha
      have : xLine E ≤ K := by
        rw [xLine, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact hxG
      exact this ha
    exact (Algebra.IsAlgebraic.isAlgebraic (R := xLine E) z).tower_top_of_subalgebra_le hle⟩
  haveI := isDomain_tensor_ffEmb E hQns.1 hxQ
  obtain ⟨σ, hσ⟩ := exists_algEquiv_restrict K g
  refine ⟨galOfFix E K hxG σ, ⟨1, Or.inl rfl, ?_⟩, hσ⟩
  have hfix : act E (galOfFix E K hxG σ) (Qpt E ℓ) = Qpt E ℓ := by
    rw [hQq]
    exact act_eq_self_of_fix E _ _ (σ.commutes ⟨xQ, hmem.1⟩) (σ.commutes ⟨yQ, hmem.2⟩)
  rw [hfix, one_smul, sub_self]
  exact zero_mem _

end Genuine

end

end Iut.Anabelian.Genuine
