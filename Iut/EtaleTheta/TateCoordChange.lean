/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.GaloisDataTransport
import Iut.Reconstruction.Cusp.HemiGenuine
import Iut.Anabelian.Genuine.TateChar
import EllipticCurves.FunctionField.MulByTwoDegree

/-!
# The once-punctured curve in two Weierstrass models (WP-B0c)

Let `E` be an elliptic curve over a field `K` of characteristic `0` and `C` a change of
variables with `C • E = E'`. The genuine fundamental groups of the model orbicurves of `E`
(`Iut.Anabelian.Genuine`) live in `Ω(E) = K(E)^alg`, the objects of curves-jacobian / MR14 for
`E'` in `FFClosure (curveE E') = K(Ē')^alg`. This file builds an isomorphism

  `omegaEquiv hC : Ω(E) ≃ₐ[K] FFClosure (curveE E')`

which maps the generic point of `E`, written in the coordinates of `C • E = E'`
(`Genuine.xMod`, `Genuine.yMod`), to the generic point `(τ, y)` of `E'`, and shows that it
identifies the Galois data of `X = E ∖ {O}` on both sides (`galoisData E 1 ⊥ false` and
`fieldData` of `K(Ē')`, the base of MR14's `DX`): `omegaEquiv` maps `K[x]` onto `K[τ]`
(`x = u²τ + r`) and the conjugation by it maps `Aut(Ω/K(E))` onto `Aut(Ω'/K(Ē'))`.

Steps:

* `coordLift`: a `K`-point `(a, b)` of `E'` in a field `L` gives `K[E'] → L`; it is injective
  when `a` is transcendental and `b ∉ K(a)` (`injective_coordLift`, via the basis `1, y` of
  `K[E']` over `K[x]`), so it extends to `K(E') → L` (`fnLift`);
* `yMod_not_mem`: `y' ∉ K(x')` for the generic point (else `[K(E) : K(x)] = 1`, against
  `finrank_ratFuncRange`);
* `omegaEquiv'`: `Ω(E')` and `Ω(E)` are algebraic closures of `K(E')` (the latter through
  `fnLift`), `IsAlgClosure.equiv`; `omegaEquiv` composes with curves-jacobian's
  `hemiOmegaAlgEquiv E'`.

Generic in `K`, `E`, `C`; proved without hypotheses.
-/

universe u

open WeierstrassCurve Polynomial AffOrbicurve Pi1.Orbifold

noncomputable section

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

/-! ### Lifting the coordinate ring along a point -/

section Lift

variable {K L : Type u} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)

/-- The Weierstrass equation of `W` at `(a, b) ∈ L²`. -/
def IsPt (a b : L) : Prop :=
  b ^ 2 + algebraMap K L W.a₁ * a * b + algebraMap K L W.a₃ * b =
    a ^ 3 + algebraMap K L W.a₂ * a ^ 2 + algebraMap K L W.a₄ * a + algebraMap K L W.a₆

variable {W}

lemma eval_poly {a b : L} (h : IsPt W a b) :
    W.toAffine.polynomial.eval₂ (aeval a : K[X] →ₐ[K] L).toRingHom b = 0 := by
  simp only [Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_pow, aeval_X, aeval_C]
  unfold IsPt at h
  linear_combination h

/-- **`K[W] → L`, `x ↦ a`, `y ↦ b`** for a point `(a, b)` of `W` over `L`. -/
def coordLift {a b : L} (h : IsPt W a b) : W.toAffine.CoordinateRing →ₐ[K] L where
  toRingHom := AdjoinRoot.lift (aeval a : K[X] →ₐ[K] L).toRingHom b (eval_poly h)
  commutes' c := by
    change AdjoinRoot.lift _ b _ (AdjoinRoot.of _ (C c)) = _
    rw [AdjoinRoot.lift_of]
    simp

lemma coordLift_of {a b : L} (h : IsPt W a b) (p : K[X]) :
    coordLift h (AdjoinRoot.of _ p) = aeval a p :=
  AdjoinRoot.lift_of (eval_poly h)

lemma coordLift_root {a b : L} (h : IsPt W a b) : coordLift h (AdjoinRoot.root _) = b :=
  AdjoinRoot.lift_root (eval_poly h)

lemma coordLift_smul {a b : L} (h : IsPt W a b) (p q : K[X]) :
    coordLift h (p • (1 : W.toAffine.CoordinateRing) + q • Affine.CoordinateRing.mk W.toAffine X) =
      aeval a p + aeval a q * b := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_one, map_add, map_mul]
  have e1 : ∀ r : K[X], algebraMap K[X] W.toAffine.CoordinateRing r = AdjoinRoot.of _ r :=
    fun _ => rfl
  rw [e1, e1, coordLift_of, coordLift_of, Affine.CoordinateRing.mk, AdjoinRoot.mk_X,
    coordLift_root]

/-- **`K[W] → L` is injective** when `a` is transcendental and `b ∉ K(a)`. -/
theorem injective_coordLift {a b : L} (h : IsPt W a b) (ha : Transcendental K a)
    (hb : b ∉ IntermediateField.adjoin K {a}) : Function.Injective (coordLift h) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq z
  rw [coordLift_smul] at hz
  have hinj : ∀ r : K[X], aeval a r = 0 → r = 0 := fun r hr => by
    by_contra hr0
    exact ha ⟨r, hr0, hr⟩
  by_cases hq : q = 0
  · rw [hq, map_zero, zero_mul, add_zero] at hz
    rw [hinj p hz, hq, zero_smul, zero_smul, add_zero]
  · exfalso
    have hq' : aeval a q ≠ 0 := fun h0 => hq (hinj q h0)
    apply hb
    have hbeq : b = -aeval a p / aeval a q := by
      field_simp
      linear_combination hz
    rw [hbeq]
    have hm : ∀ r : K[X], aeval a r ∈ IntermediateField.adjoin K {a} := fun r =>
      IntermediateField.algebra_adjoin_le_adjoin K _ (aeval_mem_adjoin_singleton K a)
    exact div_mem (neg_mem (hm p)) (hm q)

/-- **`K(W) → L`, `x ↦ a`, `y ↦ b`** for a point with `a` transcendental and `b ∉ K(a)`. -/
def fnLift {a b : L} (h : IsPt W a b) (ha : Transcendental K a)
    (hb : b ∉ IntermediateField.adjoin K {a}) : W.toAffine.FunctionField →ₐ[K] L :=
  IsFractionRing.liftAlgHom (K := W.toAffine.FunctionField) (injective_coordLift h ha hb)

lemma fnLift_algebraMap {a b : L} (h : IsPt W a b) (ha : Transcendental K a)
    (hb : b ∉ IntermediateField.adjoin K {a}) (z : W.toAffine.CoordinateRing) :
    fnLift h ha hb (algebraMap _ W.toAffine.FunctionField z) = coordLift h z := by
  rw [fnLift, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

lemma fnLift_xF {a b : L} (h : IsPt W a b) (ha : Transcendental K a)
    (hb : b ∉ IntermediateField.adjoin K {a}) : fnLift h ha hb (Anabelian.Genuine.xF W) = a := by
  rw [Anabelian.Genuine.xF, fnLift_algebraMap, Affine.CoordinateRing.mk, AdjoinRoot.mk_C]
  exact (coordLift_of h X).trans (aeval_X a)

lemma fnLift_yF {a b : L} (h : IsPt W a b) (ha : Transcendental K a)
    (hb : b ∉ IntermediateField.adjoin K {a}) : fnLift h ha hb (Anabelian.Genuine.yF W) = b := by
  rw [Anabelian.Genuine.yF, fnLift_algebraMap, Affine.CoordinateRing.mk, AdjoinRoot.mk_X]
  exact coordLift_root h

end Lift

/-! ### The generic point of `E` in the coordinates of `C • E` -/

section Generic

open Anabelian Anabelian.Genuine

variable {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]
  (C : VariableChange K)

omit [CharZero K] [E.IsElliptic] in
lemma xG_eq_xMod : xG E = algebraMap K (Ω E) (C.u : K) ^ 2 * xMod E C + algebraMap K (Ω E) C.r := by
  have hu : algebraMap K (Ω E) (C.u : K) ≠ 0 := (_root_.map_ne_zero _).2 C.u.ne_zero
  rw [xMod]
  field_simp
  ring

omit [CharZero K] [E.IsElliptic] in
lemma yG_eq_yMod : yG E = algebraMap K (Ω E) (C.u : K) ^ 3 * yMod E C + algebraMap K (Ω E) C.t +
    algebraMap K (Ω E) C.s * (xG E - algebraMap K (Ω E) C.r) := by
  have hu : algebraMap K (Ω E) (C.u : K) ≠ 0 := (_root_.map_ne_zero _).2 C.u.ne_zero
  rw [yMod]
  field_simp
  ring

omit [CharZero K] [E.IsElliptic] in
lemma xG_mem_adjoin_xMod : xG E ∈ IntermediateField.adjoin K {xMod E C} := by
  rw [xG_eq_xMod E C]
  exact add_mem (mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _)
    (IntermediateField.mem_adjoin_simple_self K _)) (IntermediateField.algebraMap_mem _ _)

omit [CharZero K] [E.IsElliptic] in
lemma xMod_mem_adjoin_xG : xMod E C ∈ IntermediateField.adjoin K {xG E} := by
  rw [xMod]
  exact div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self K _)
    (IntermediateField.algebraMap_mem _ _)) (pow_mem (IntermediateField.algebraMap_mem _ _) _)

omit [CharZero K] [E.IsElliptic] in
lemma adjoin_xMod_eq : IntermediateField.adjoin K {xMod E C} = IntermediateField.adjoin K {xG E} :=
  le_antisymm
    (IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (xMod_mem_adjoin_xG E C)))
    (IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (xG_mem_adjoin_xMod E C)))

/-- `x' = (x − r)/u²` is transcendental over `K`. -/
lemma transcendental_xMod : Transcendental K (xMod E C) := by
  intro h
  apply transcendental_xG E
  haveI := IntermediateField.isAlgebraic_adjoin_simple h.isIntegral
  have := Algebra.IsAlgebraic.isAlgebraic (R := K)
    (⟨xG E, xG_mem_adjoin_xMod E C⟩ : IntermediateField.adjoin K {xMod E C})
  exact (isAlgebraic_algHom_iff (IntermediateField.val _) Subtype.val_injective).2 this

omit [CharZero K] [E.IsElliptic] in
/-- An intermediate field of `K(E)` containing `x` and `y` is everything. -/
lemma eq_top_of_mem (F : IntermediateField K E.toAffine.FunctionField) (hx : xF E ∈ F)
    (hy : yF E ∈ F) : F = ⊤ := by
  have hCR : ∀ z : E.toAffine.CoordinateRing, algebraMap _ E.toAffine.FunctionField z ∈ F := by
    intro z
    obtain ⟨p, q, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq z
    have hp : ∀ r : K[X], algebraMap _ E.toAffine.FunctionField
        (r • (1 : E.toAffine.CoordinateRing)) = aeval (xF E) r := by
      intro r
      rw [Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply]
      have hX : algebraMap K[X] E.toAffine.FunctionField Polynomial.X = xF E := by
        rw [IsScalarTower.algebraMap_apply K[X] E.toAffine.CoordinateRing]
        rfl
      rw [← hX, aeval_algebraMap_apply, aeval_X_left_apply]
    have hmem : ∀ r : K[X], aeval (xF E) r ∈ F := fun r =>
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hx) :
        Algebra.adjoin K {xF E} ≤ F.toSubalgebra) (aeval_mem_adjoin_singleton K _)
    have hq : q • Affine.CoordinateRing.mk E.toAffine X =
        (q • (1 : E.toAffine.CoordinateRing)) * Affine.CoordinateRing.mk E.toAffine X := by
      rw [smul_mul_assoc, one_mul]
    rw [map_add, hp, hq, map_mul, hp]
    exact add_mem (hmem p) (mul_mem (hmem q) hy)
  rw [eq_top_iff]
  intro f _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := E.toAffine.CoordinateRing) f
  exact div_mem (hCR a) (hCR b)

omit [CharZero K] [E.IsElliptic] in
/-- **`y ∉ K(x)` for the generic point** (else `[K(E) : K(x)] = 1`). -/
lemma yG_not_mem : yG E ∉ IntermediateField.adjoin K {xG E} := by
  intro h
  have hmap : (IntermediateField.adjoin K {xF E}).map (ιF E) =
      IntermediateField.adjoin K {xG E} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← hmap] at h
  obtain ⟨f, hf, hfy⟩ := h
  have hf' : yF E ∈ IntermediateField.adjoin K {xF E} := by
    rwa [(ιF E).injective hfy] at hf
  have htop := eq_top_of_mem E _ (IntermediateField.mem_adjoin_simple_self K _) hf'
  have h2 := Affine.CoordinateRing.finrank_ratFuncRange (W := E.toAffine)
  rw [Affine.CoordinateRing.ratFuncRange_eq_adjoin] at h2
  change Module.finrank (IntermediateField.adjoin K {xF E}) E.toAffine.FunctionField = 2 at h2
  rw [htop, IntermediateField.finrank_top] at h2
  exact absurd h2 (by norm_num)

omit [CharZero K] [E.IsElliptic] in
/-- **`y' ∉ K(x')`.** -/
lemma yMod_not_mem : yMod E C ∉ IntermediateField.adjoin K {xMod E C} := by
  intro h
  apply yG_not_mem E
  rw [← adjoin_xMod_eq E C, yG_eq_yMod E C]
  have hx := xG_mem_adjoin_xMod E C
  exact add_mem (add_mem (mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) _) h)
    (IntermediateField.algebraMap_mem _ _))
    (mul_mem (IntermediateField.algebraMap_mem _ _)
      (sub_mem hx (IntermediateField.algebraMap_mem _ _)))

variable {E C} {E' : WeierstrassCurve K}

omit [CharZero K] in
/-- The generic point of `E` is a point of `E' = C • E` in the coordinates `x'`, `y'`. -/
lemma isPt_mod (hC : C • E = E') : IsPt E' (xMod E C) (yMod E C) := by
  subst hC
  exact equation_xMod_yMod C

/-- **`K(E') → Ω(E)`, `x ↦ x'`, `y ↦ y'`.** -/
def rho (hC : C • E = E') : E'.toAffine.FunctionField →ₐ[K] Ω E :=
  fnLift (isPt_mod hC) (transcendental_xMod E C) (yMod_not_mem E C)

end Generic

/-! ### The isomorphism of algebraic closures -/

section Omega

open Anabelian Anabelian.Genuine CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp
  Belyi Belyi.Anabelian Iut.Reconstruction.HemiGenuine

variable {K : Type u} [Field K] [CharZero K] {E E' : WeierstrassCurve K} [E.IsElliptic]
  [E'.IsElliptic] {C : VariableChange K} (hC : C • E = E')

omit [E'.IsElliptic] in
lemma rho_xF : rho hC (xF E') = xMod E C := fnLift_xF _ _ _

omit [E'.IsElliptic] in
lemma rho_yF : rho hC (yF E') = yMod E C := fnLift_yF _ _ _

omit [E'.IsElliptic] in
/-- `K(x) ⊆ ρ(K(E'))`. -/
lemma adjoin_xG_le_range : IntermediateField.adjoin K {xG E} ≤ (rho hC).fieldRange := by
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  refine ⟨algebraMap K _ (C.u : K) ^ 2 * xF E' + algebraMap K _ C.r, ?_⟩
  change rho hC _ = _
  rw [map_add, map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, rho_xF, xG_eq_xMod E C]

/-- `K(E')` acting on `Ω(E)` through `ρ`. -/
abbrev algRho : Algebra E'.toAffine.FunctionField (Ω E) := (rho hC).toRingHom.toAlgebra

omit [E'.IsElliptic] in
/-- **`Ω(E)` is an algebraic closure of `K(E')`** (through `ρ`). -/
lemma isAlgClosure_rho :
    letI := algRho hC; IsAlgClosure E'.toAffine.FunctionField (Ω E) := by
  letI := algRho hC
  refine ⟨inferInstance, ⟨fun z => ?_⟩⟩
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K₀ K (xG E)) z
  have hlift : p.map (K₀ K (xG E)).val.toRingHom ∈ Polynomial.lifts (rho hC).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨f, hf⟩ := adjoin_xG_le_range hC (p.coeff n).2
    exact ⟨f, hf⟩
  obtain ⟨Q, hQ⟩ := hlift
  rw [Polynomial.coe_mapRingHom] at hQ
  refine ⟨Q, fun h0 => hp0 ?_, ?_⟩
  · rw [h0, Polynomial.map_zero] at hQ
    exact Polynomial.map_injective _ Subtype.val_injective
      (hQ.symm.trans (Polynomial.map_zero _).symm)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    change Polynomial.eval z (Q.map (rho hC).toRingHom) = 0
    rw [hQ, ← Polynomial.eval₂_eq_eval_map]
    exact hp

/-- **`Ω(E') ≃ Ω(E)` over `K(E')`**, extending `ρ : K(E') → Ω(E)`. -/
def omegaEquiv' : Ω E' ≃ₐ[K] Ω E :=
  letI := algRho hC
  haveI := isAlgClosure_rho hC
  haveI : IsScalarTower K E'.toAffine.FunctionField (Ω E) :=
    IsScalarTower.of_algebraMap_eq fun c => ((rho hC).commutes c).symm
  (IsAlgClosure.equiv E'.toAffine.FunctionField (Ω E') (Ω E)).restrictScalars K

omit [E'.IsElliptic] in
lemma omegaEquiv'_algebraMap (f : E'.toAffine.FunctionField) :
    omegaEquiv' hC (algebraMap _ (Ω E') f) = rho hC f :=
  letI := algRho hC
  haveI := isAlgClosure_rho hC
  (IsAlgClosure.equiv E'.toAffine.FunctionField (Ω E') (Ω E)).commutes f

omit [E'.IsElliptic] in
lemma omegaEquiv'_xG : omegaEquiv' hC (xG E') = xMod E C :=
  (omegaEquiv'_algebraMap hC (xF E')).trans (rho_xF hC)

omit [E'.IsElliptic] in
lemma omegaEquiv'_yG : omegaEquiv' hC (yG E') = yMod E C :=
  (omegaEquiv'_algebraMap hC (yF E')).trans (rho_yF hC)

/-- **`Ω(E) ≃ₐ[K] K(Ē')^alg`**: the generic point of `E` in the coordinates of `E' = C • E` goes
to the generic point `(τ, y)` of curves-jacobian's `Ē'`. -/
def omegaEquiv : Ω E ≃ₐ[K] FFClosure (curveE E') :=
  (omegaEquiv' hC).symm.trans (hemiOmegaAlgEquiv E')

lemma omegaEquiv_xMod : omegaEquiv hC (xMod E C) = coordT (xN E') := by
  rw [omegaEquiv, AlgEquiv.trans_apply, ← omegaEquiv'_xG hC, AlgEquiv.symm_apply_apply]
  exact hemiOmegaEquiv_xG E'

lemma omegaEquiv_yMod : omegaEquiv hC (yMod E C) = hemiOmegaEquiv E' (yG E') := by
  rw [omegaEquiv, AlgEquiv.trans_apply, ← omegaEquiv'_yG hC, AlgEquiv.symm_apply_apply]
  rfl

lemma omegaEquiv_xG : omegaEquiv hC (xG E) =
    algebraMap K _ (C.u : K) ^ 2 * coordT (xN E') + algebraMap K _ C.r := by
  rw [xG_eq_xMod E C, map_add, map_mul, map_pow, AlgEquiv.commutes, AlgEquiv.commutes,
    omegaEquiv_xMod]

lemma omegaEquiv_symm_coordT : (omegaEquiv hC).symm (coordT (xN E')) = xMod E C := by
  rw [← omegaEquiv_xMod hC, AlgEquiv.symm_apply_apply]

end Omega

/-! ### The Galois data of `X = E ∖ {O}` on both sides -/

section Data

open Anabelian Anabelian.Genuine CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp
  Belyi Belyi.Anabelian Iut.Reconstruction.HemiGenuine TemperedFundamentalGroups.Kummer

variable {K : Type u} [Field K] [CharZero K] {E : WeierstrassCurve K} [E.IsElliptic]
  {C : VariableChange K} {E' : WeierstrassCurve K} [E'.IsElliptic] (hC : C • E = E')

variable (E') in
lemma isOpen_hemiL :
    IsOpen ((hemiData E').L.fixingSubgroup : Set (FFClosure (curveE E') ≃ₐ[K₀ K (coordT (xN E'))]
      FFClosure (curveE E'))) := by
  rw [GaloisData.fixingSubgroup_L]
  exact (hemiData E').isOpen_HL

variable (E') in
/-- **The Galois data of `X' = E' ∖ {O}` of curves-jacobian / MR14** (`fieldData` of `K(Ē')`;
for `E' = E_q` this is MR14's `DX`). -/
abbrev dataX : GaloisData K (coordT (xN E')) :=
  fieldData (hemiData E').transcendental (hemiData E').L (isOpen_hemiL E')

variable (E) in
/-- **The genuine Galois data of `X = E ∖ {O}`** (`Orbicurve.oncePunctured E`). -/
abbrev dataXG : GaloisData K (xG E) := galoisData E 1 ⊥ false

lemma mem_HL_dataXG (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) :
    σ ∈ (dataXG E).HL ↔ σ (yG E) = yG E := by
  change galHom E σ ∈ Hgp E 1 ⊥ false ↔ _
  rw [mem_Hgp_false, Reconstruction.HemiGenuine.Qpt_one, Mbar_one_bot, sub_eq_zero,
    act_genericPoint, Genuine.genericPoint,
    WeierstrassCurve.Affine.Point.some.injEq]
  change (galEquiv E).symm σ (xG E) = xG E ∧ (galEquiv E).symm σ (yG E) = yG E ↔ _
  rw [galEquiv_symm_apply, galEquiv_symm_apply, fix_xG, eq_self, true_and]

lemma mem_HL_dataX (τ : FFClosure (curveE E') ≃ₐ[K₀ K (coordT (xN E'))] FFClosure (curveE E')) :
    τ ∈ (dataX E').HL ↔ τ (hemiOmegaEquiv E' (yG E')) = hemiOmegaEquiv E' (yG E') := by
  change τ ∈ (hemiData E').L.fixingSubgroup ↔ _
  rw [GaloisData.fixingSubgroup_L]
  obtain ⟨σ, rfl⟩ := (hemiGalEquiv E').surjective τ
  rw [← mem_Hgp_false_iff, mem_Hgp_false, Reconstruction.HemiGenuine.Qpt_one, Mbar_one_bot,
    sub_eq_zero, act_genericPoint,
    Genuine.genericPoint, WeierstrassCurve.Affine.Point.some.injEq, hemiGalEquiv_apply']
  constructor
  · rintro ⟨-, hy⟩
    rw [hy]
  · intro h
    exact ⟨gal_fix_xLine E' σ (xG_mem_xLine E'), (hemiOmegaEquiv E').injective h⟩

lemma omegaEquiv_xG_mem : omegaEquiv hC (xG E) ∈ A₀ K (coordT (xN E')) := by
  rw [omegaEquiv_xG]
  exact add_mem (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _)
    (Algebra.subset_adjoin rfl)) (Subalgebra.algebraMap_mem _ _)

omit [CharZero K] [E.IsElliptic] in
lemma xMod_mem_A₀ : xMod E C ∈ A₀ K (xG E) := by
  have hu : algebraMap K (Ω E) (C.u : K) ≠ 0 := (_root_.map_ne_zero _).2 C.u.ne_zero
  have e : xMod E C = algebraMap K (Ω E) ((C.u : K) ^ 2)⁻¹ * (xG E - algebraMap K (Ω E) C.r) := by
    rw [xMod, map_inv₀, map_pow]
    field_simp
  rw [e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (sub_mem (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem _ _))

lemma omegaEquiv_symm_mem : (omegaEquiv hC).symm (coordT (xN E')) ∈ A₀ K (xG E) := by
  rw [omegaEquiv_symm_coordT]
  exact xMod_mem_A₀

lemma rangeIff (x : Ω E) :
    x ∈ (algebraMap (K₀ K (xG E)) (Ω E)).range ↔
      (omegaEquiv hC).toRingEquiv x ∈ (algebraMap (K₀ K (coordT (xN E'))) _).range :=
  range_iff_of (omegaEquiv hC)
    (IntermediateField.algebra_adjoin_le_adjoin K _ (omegaEquiv_xG_mem hC))
    (IntermediateField.algebra_adjoin_le_adjoin K _ (omegaEquiv_symm_mem hC)) x

omit [CharZero K] [E.IsElliptic] in
lemma yMod_fix (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) : σ (yMod E C) = yMod E C ↔ σ (yG E) = yG E := by
  have hσ : σ (yMod E C) = (σ (yG E) - algebraMap K (Ω E) C.t - algebraMap K (Ω E) C.s *
      (xG E - algebraMap K (Ω E) C.r)) / algebraMap K (Ω E) (C.u : K) ^ 3 := by
    rw [yMod, map_div₀, map_pow, map_sub, map_sub, map_mul, map_sub, fix_algebraMap, fix_algebraMap,
      fix_algebraMap, fix_algebraMap, fix_xG]
  have hu : algebraMap K (Ω E) (C.u : K) ^ 3 ≠ 0 :=
    pow_ne_zero _ ((_root_.map_ne_zero _).2 C.u.ne_zero)
  rw [hσ, yMod, div_left_inj' hu, sub_left_inj, sub_left_inj]

/-- **Conjugation by `omegaEquiv` maps `Aut(Ω/K(E))` onto `Aut(Ω'/K(Ē'))`.** -/
lemma mem_HL_iff (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) :
    σ ∈ (dataXG E).HL ↔ galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ ∈ (dataX E').HL := by
  rw [mem_HL_dataXG, mem_HL_dataX, ← omegaEquiv_yMod hC, galConjMul_apply]
  change _ ↔ omegaEquiv hC (σ ((omegaEquiv hC).symm (omegaEquiv hC (yMod E C)))) = _
  rw [AlgEquiv.symm_apply_apply, (omegaEquiv hC).injective.eq_iff, yMod_fix]

lemma mem_L_iff (x : Ω E) : x ∈ (dataXG E).L ↔ omegaEquiv hC x ∈ (dataX E').L :=
  mem_L_iff_of_conj _ _ (omegaEquiv hC) (rangeIff hC) (mem_HL_iff hC) x

variable (O : ValuationSubring K) {V : ValuationSubring (Ω E)}
  (hV : V.comap (algebraMap K (Ω E)) = O)

/-- The valuation subring `φ(V)` of `K(Ē')^alg`. -/
abbrev valX : ValuationSubring (FFClosure (curveE E')) :=
  V.comap (omegaEquiv hC).symm.toRingEquiv.toRingHom

lemma mem_valX (x : Ω E) : omegaEquiv hC x ∈ valX hC (V := V) ↔ x ∈ V := by
  change (omegaEquiv hC).symm (omegaEquiv hC x) ∈ V ↔ _
  rw [AlgEquiv.symm_apply_apply]

/-- **The genuine `Π^tp` of `X = E ∖ {O}` is MR14's `Π^tp_X` of `E' = C • E`**: the tempered
groups of `galoisData E 1 ⊥ false` (in `Ω(E)`, at `V`) and of `dataX E'` (in `K(Ē')^alg`, at
`φ(V)`) are isomorphic through `omegaEquiv`. -/
def tempPiXEquiv :
    TempPi (dataXG E) O V hV ≃ₜ* TempPi (dataX E') O (valX hC (V := V))
      (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) :=
  haveI := subsingleton_A_of_le (dataX E') le_rfl
  tempPiEquiv (dataXG E) (dataX E') (omegaEquiv hC)
    (map_mem_A₀ (omegaEquiv hC).toAlgHom (omegaEquiv_xG_mem hC))
    (map_mem_A₀ (omegaEquiv hC).symm.toAlgHom (omegaEquiv_symm_mem hC))
    (mem_L_iff hC) O (mem_valX hC) hV

end Data

end Iut.EtaleTheta.CoordChange
