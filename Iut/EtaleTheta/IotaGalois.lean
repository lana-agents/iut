/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaClassTransport
import TemperedFundamentalGroups.Tempered.CuspInertia

/-!
# Galois elements under `ι : Π^tp_X̲ → Π^tp_{X'}` (MR30 Phase I, WP-B2c)

The Galois elements of a tempered fundamental group (tfg's `galoisToTempered`, the image of the
decomposition group `D_V = {σ ∈ Aut_R(Ω) | σ(V) = V}` of the base point) are transported by the
generic transports of `TemperedTransport.lean`, `GaloisDataTransport.lean` and by the cover map
of `ThetaClassTransport.lean` to Galois elements, conjugated by the field isomorphism:

* `temperedPi1PointEquiv_galoisToTempered`: change of the geometric point along `σ : Ω ≃ₐ[R] Ω'`
  maps `galoisToTempered τ` to `galoisToTempered (σ τ σ⁻¹)`;
* `temperedPi1RingEquiv_galoisToTempered`: change of the coordinate ring maps `galoisToTempered τ`
  to `galoisToTempered τ` (the same automorphism of `Ω`, now `R'`-linear);
* `tempPiEquiv_galoisToTempered`: hence the transport of Galois data along `φ : Ω₁ ≃ₐ[k] Ω₂`
  maps `galoisToTempered τ` to `galoisToTempered (φ τ φ⁻¹)`;
* **`iota_galoisToTempered`**: `ι(galoisToTempered τ) = galoisToTempered (φ τ φ⁻¹)` for
  `ι : Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}` and `φ = omegaEquiv hC` (from tfg's naturality
  `temperedPi1Map_galoisToTempered` for the cover map).

Everything is generic and proved (the proofs compare the actions on the tempered fibres,
`[(t, p)] ↦ [(σ ∘ t, p)]`). This is what lets MR14's computation of its class on Galois elements
(`ClassAtPoint`, `classAt_galois`) be read on `Π^tp_X̲` (`ThetaClassPullEval.lean`).
-/

universe u

open WeierstrassCurve AffOrbicurve Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.Kummer KummerTheory KummerTheory.Curve CategoryTheory AlgebraicGeometry

noncomputable section

namespace TemperedFundamentalGroups

section Congr

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  {V : ValuationSubring Ω} (hV : V.comap (algebraMap K Ω) = O)

variable (O R A) in
/-- Galois elements with the same underlying automorphism of `Ω` are equal. -/
theorem galoisToTempered_congr {σ τ : decompositionGroup R V}
    (h : ∀ x, (σ : Ω ≃ₐ[R] Ω) x = (τ : Ω ≃ₐ[R] Ω) x) :
    galoisToTempered O R A hV σ = galoisToTempered O R A hV τ :=
  congrArg _ (Subtype.ext (AlgEquiv.ext h))

end Congr

/-! ### Change of the geometric point -/

section Point

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K Ω'] [Algebra R Ω] [Algebra R Ω']
  [IsScalarTower K R Ω] [IsScalarTower K R Ω']
  (σ : Ω ≃ₐ[R] Ω') {V : ValuationSubring Ω} {V' : ValuationSubring Ω'}
  (hσ : ∀ x, σ x ∈ V' ↔ x ∈ V)

omit [IsScalarTower K R Ω] [IsScalarTower K R Ω'] in
/-- `σ τ σ⁻¹` for `τ` in the decomposition group of `V`. -/
def conjPoint (τ : decompositionGroup R V) : decompositionGroup R V' :=
  ⟨σ.symm.trans ((τ : Ω ≃ₐ[R] Ω).trans σ), fun x => by
    simp only [AlgEquiv.trans_apply]
    rw [hσ, τ.2, symm_mem_iff σ hσ]⟩

omit [IsScalarTower K R Ω] [IsScalarTower K R Ω'] in
@[simp]
lemma conjPoint_apply (τ : decompositionGroup R V) (x : Ω') :
    ((conjPoint σ hσ τ : decompositionGroup R V') : Ω' ≃ₐ[R] Ω') x =
      σ ((τ : Ω ≃ₐ[R] Ω) (σ.symm x)) := rfl

variable (hV : V.comap (algebraMap K Ω) = O)

/-- **Change of the geometric point maps Galois elements to Galois elements**: `galoisToTempered τ`
goes to `galoisToTempered (σ τ σ⁻¹)`. -/
theorem temperedPi1PointEquiv_galoisToTempered (τ : decompositionGroup R V) :
    temperedPi1PointEquiv O R A σ hσ hV (galoisToTempered O R A hV τ) =
      galoisToTempered O R A (comap_eq_point σ hσ hV) (conjPoint σ hσ τ) := by
  apply Pi1.Orbifold.FibreAut.ext
  intro X x
  induction x using Quotient.inductionOn with
  | h q =>
    rw [temperedPi1PointEquiv_app]
    exact congrArg Quotient.mk'' (Subtype.ext (Prod.ext (AlgHom.ext fun _ => rfl) rfl))

end Point

/-! ### Change of the coordinate ring -/

section Ring

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R R' : Type u} [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
  {A A' : Type u} [Group A] [Group A'] [MulSemiringAction A R] [MulSemiringAction A' R']
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [Algebra R' Ω]
  [IsScalarTower K R Ω] [IsScalarTower K R' Ω]
  (e : R ≃ₐ[K] R') (α : A ≃* A')
  {V : ValuationSubring Ω} (hV : V.comap (algebraMap K Ω) = O)
  (hΩ : ∀ r, algebraMap R' Ω (e r) = algebraMap R Ω r)

omit [IsScalarTower K R Ω] [IsScalarTower K R' Ω] in
/-- An `R`-automorphism of `Ω` is `R'`-linear when `R → Ω` and `R' → Ω` correspond under `e`. -/
def conjRing (τ : decompositionGroup R V) : decompositionGroup R' V :=
  ⟨AlgEquiv.ofRingEquiv (f := (τ : Ω ≃ₐ[R] Ω).toRingEquiv) fun r' => by
    change (τ : Ω ≃ₐ[R] Ω) (algebraMap R' Ω r') = algebraMap R' Ω r'
    rw [← e.apply_symm_apply r', hΩ, AlgEquiv.commutes], fun x => τ.2 x⟩

omit [Algebra K Ω] [IsScalarTower K R Ω] [IsScalarTower K R' Ω] in
@[simp]
lemma conjRing_apply (τ : decompositionGroup R V) (x : Ω) :
    ((conjRing e hΩ τ : decompositionGroup R' V) : Ω ≃ₐ[R'] Ω) x = (τ : Ω ≃ₐ[R] Ω) x := rfl

/-- **Change of the coordinate ring maps Galois elements to Galois elements** (the same
automorphism of `Ω`), by tfg's `temperedPi1Map_galoisToTempered`. -/
theorem temperedPi1RingEquiv_galoisToTempered (he : ∀ (a : A) (r : R), e (a • r) = α a • e r)
    (τ : decompositionGroup R V) :
    temperedPi1RingEquiv e α V hV he hΩ (galoisToTempered O R A hV τ) =
      galoisToTempered O R' A' hV (conjRing e hΩ τ) := by
  letI i₁ := algOfEquiv e
  letI i₂ := algOfEquivSymm e
  haveI : IsScalarTower K R' R := IsScalarTower.of_algebraMap_eq fun c => (e.symm.commutes c).symm
  haveI : IsScalarTower R' R Ω := IsScalarTower.of_algebraMap_eq fun r' => by
    change algebraMap R' Ω r' = algebraMap R Ω (e.symm r')
    rw [← hΩ, AlgEquiv.apply_symm_apply]
  change temperedPi1Map (orbMapOfEquivSymm e α he) V hV (galoisToTempered O R A hV τ) = _
  rw [temperedPi1Map_galoisToTempered]
  exact galoisToTempered_congr O R' A' hV fun _ => rfl

end Ring

end TemperedFundamentalGroups

/-! ### Transport of Galois data -/

namespace Iut.EtaleTheta

section Temp

variable {k Ω₁ Ω₂ : Type u} [Field k] [Field Ω₁] [Field Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]
  {t₁ : Ω₁} {t₂ : Ω₂} (D₁ : GaloisData k t₁) (D₂ : GaloisData k t₂)
  [Subsingleton D₁.A] [Subsingleton D₂.A]
  (φ : Ω₁ ≃ₐ[k] Ω₂) (hA₁ : ∀ x ∈ A₀ k t₁, φ x ∈ A₀ k t₂) (hA₂ : ∀ x ∈ A₀ k t₂, φ.symm x ∈ A₀ k t₁)
  (hL : ∀ x, x ∈ D₁.L ↔ φ x ∈ D₂.L)
  (O : ValuationSubring k) {V₁ : ValuationSubring Ω₁} {V₂ : ValuationSubring Ω₂}
  (hV : ∀ x, φ x ∈ V₂ ↔ x ∈ V₁) (hV₁ : V₁.comap (algebraMap k Ω₁) = O)

omit [Subsingleton D₁.A] [Subsingleton D₂.A] in
/-- **`φ τ φ⁻¹`** for `τ` in the decomposition group of `V₁` (over `D₁.R`): an automorphism of `Ω₂`
over `D₂.R` (`D₂.R = φ(D₁.R)`, `coordEquiv`) preserving `V₂ = φ(V₁)`. -/
def conjGal (τ : decompositionGroup D₁.R V₁) : decompositionGroup D₂.R V₂ :=
  ⟨AlgEquiv.ofRingEquiv
    (f := φ.symm.toRingEquiv.trans ((τ : Ω₁ ≃ₐ[D₁.R] Ω₁).toRingEquiv.trans φ.toRingEquiv))
    fun r₂ => by
      change φ ((τ : Ω₁ ≃ₐ[D₁.R] Ω₁) (φ.symm (algebraMap D₂.R Ω₂ r₂))) = algebraMap D₂.R Ω₂ r₂
      obtain ⟨r₁, rfl⟩ := (coordEquiv φ hA₁ hA₂ hL).surjective r₂
      rw [algebraMap_coordEquiv, AlgEquiv.symm_apply_apply, AlgEquiv.commutes],
    fun x => by
      change φ ((τ : Ω₁ ≃ₐ[D₁.R] Ω₁) (φ.symm x)) ∈ V₂ ↔ x ∈ V₂
      rw [hV, τ.2, ← hV, AlgEquiv.apply_symm_apply]⟩

omit [Subsingleton D₁.A] [Subsingleton D₂.A] in
@[simp]
lemma conjGal_apply (τ : decompositionGroup D₁.R V₁) (x : Ω₂) :
    ((conjGal D₁ D₂ φ hA₁ hA₂ hL hV τ : decompositionGroup D₂.R V₂) : Ω₂ ≃ₐ[D₂.R] Ω₂) x =
      φ ((τ : Ω₁ ≃ₐ[D₁.R] Ω₁) (φ.symm x)) := rfl

/-- **The transport of Galois data maps Galois elements to Galois elements**:
`tempPiEquiv (galoisToTempered τ) = galoisToTempered (φ τ φ⁻¹)`. -/
theorem tempPiEquiv_galoisToTempered (τ : decompositionGroup D₁.R V₁) :
    tempPiEquiv D₁ D₂ φ hA₁ hA₂ hL O hV hV₁ (galoisToTempered O D₁.R D₁.A hV₁ τ) =
      galoisToTempered O D₂.R D₂.A (comap_V₂ φ O hV hV₁) (conjGal D₁ D₂ φ hA₁ hA₂ hL hV τ) := by
  letI := algR₁Ω₂ D₁ φ
  haveI : IsScalarTower k D₁.R Ω₂ := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k Ω₂ c = φ (algebraMap D₁.R Ω₁ (algebraMap k D₁.R c))
    rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  change temperedPi1RingEquiv (coordEquiv φ hA₁ hA₂ hL) (mulEquivOfSubsingleton D₁.A D₂.A) V₂ _
      _ (fun _ => rfl) (temperedPi1PointEquiv O D₁.R D₁.A (phiR D₁ φ) hV hV₁
        (galoisToTempered O D₁.R D₁.A hV₁ τ)) = _
  rw [temperedPi1PointEquiv_galoisToTempered, temperedPi1RingEquiv_galoisToTempered]
  exact galoisToTempered_congr O D₂.R D₂.A _ fun _ => rfl

end Temp

/-! ### `ι` on Galois elements -/

namespace CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp Belyi Belyi.Anabelian

section Iota

variable {K : Type u} [Field K] [CharZero K] {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} {E' : WeierstrassCurve K} [E'.IsElliptic] (hC : C • E = E')
  (O : ValuationSubring K) {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **`φ τ φ⁻¹`** (`φ = omegaEquiv hC`) for `τ` in the decomposition group of `V` over `R_X̲`:
an element of the decomposition group of `φ(V)` over MR14's `R_{X'}`. -/
def conjIota (τ : decompositionGroup (galoisData E ℓ M false).R V) :
    decompositionGroup (dataX E').R (valX hC (V := V)) :=
  letI := coverAlgebra E hgp
  haveI : IsScalarTower (dataXG E).R (galoisData E ℓ M false).R (Ω E) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  conjGal (dataXG E) (dataX E') (omegaEquiv hC)
    (map_mem_A₀ (omegaEquiv hC).toAlgHom (omegaEquiv_xG_mem hC))
    (map_mem_A₀ (omegaEquiv hC).symm.toAlgHom (omegaEquiv_symm_mem hC))
    (mem_L_iff hC) (mem_valX hC) (decompRestrict τ)

@[simp]
lemma conjIota_apply (τ : decompositionGroup (galoisData E ℓ M false).R V)
    (x : FFClosure (curveE E')) :
    ((conjIota hgp hC τ : decompositionGroup (dataX E').R (valX hC (V := V))) :
        FFClosure (curveE E') ≃ₐ[(dataX E').R] FFClosure (curveE E')) x =
      omegaEquiv hC ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) ((omegaEquiv hC).symm x)) :=
  rfl

/-- **`ι` maps Galois elements to Galois elements**: for `τ` in the decomposition group of the base
point `V` (over `R_X̲`), `ι(galoisToTempered τ) = galoisToTempered (φ τ φ⁻¹)` in MR14's `Π^tp_{X'}`
at `φ(V)`, `φ = omegaEquiv hC` (tfg's `temperedPi1Map_galoisToTempered` for the cover map, and
`tempPiEquiv_galoisToTempered`). -/
theorem iota_galoisToTempered (τ : decompositionGroup (galoisData E ℓ M false).R V) :
    iota hgp hC O hV (galoisToTempered O _ _ hV τ) =
      galoisToTempered O (dataX E').R (dataX E').A
        (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) (conjIota hgp hC τ) := by
  letI := coverAlgebra E hgp
  haveI : IsScalarTower K (dataXG E).R (galoisData E ℓ M false).R :=
    IsScalarTower.of_algebraMap_eq fun c => ((coverAlg E hgp).commutes c).symm
  haveI : IsScalarTower (dataXG E).R (galoisData E ℓ M false).R (Ω E) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := subsingleton_A_of_le (dataX E') le_rfl
  change tempPiXEquiv hC O hV (temperedPi1Map (coverOrbMap E hgp) V hV
    (galoisToTempered O _ _ hV τ)) = _
  rw [temperedPi1Map_galoisToTempered]
  exact tempPiEquiv_galoisToTempered (dataXG E) (dataX E') (omegaEquiv hC) _ _ (mem_L_iff hC) O
    (mem_valX hC) hV (decompRestrict τ)

end Iota

end CoordChange

end Iut.EtaleTheta
