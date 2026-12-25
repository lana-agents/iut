/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.GaloisDataTransport

/-!
# Tempered elements acting on étale fibres by a field automorphism (WP-B0c)

For `γ ∈ temperedPi1 O R A V hV` and a map `ρ : Ω → Ω`, `ActsBy γ ρ` says that the image of `γ`
in the étale fundamental group (`temperedToEtale`) acts on every geometric fibre
`Hom_R(B, Ω)` of a finite étale cover by post-composition with `ρ`. This property is preserved by
the transports of `TemperedTransport.lean` and by `temperedPi1Map`, and for Galois data it
determines the image of `γ` in `Π_U` (`tempToPi`):

* `actsBy_of_lift`: an element of `Π^tp` of Galois data acts by any lift `σ ∈ H_L` of its image
  in `Π_U`; `tempToPi_eq_of_actsBy`: conversely, acting by `τ ∈ H_L` forces `tempToPi γ = τ`;
* `ActsBy.temperedPi1Map`, `ActsBy.pointEquiv` (`ρ ↦ σ ρ σ⁻¹`), `ActsBy.ringEquiv`,
  `ActsBy.tempPiEquiv`.

Generic and proved.
-/

universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.Kummer AffOrbicurve KummerTheory KummerTheory.Curve

noncomputable section

namespace TemperedFundamentalGroups

section Def

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  {V : ValuationSubring Ω} {hV : V.comap (algebraMap K Ω) = O}

omit [SMulCommClass A K R] [IsScalarTower K R Ω] in
variable (R A) in
/-- An element of the étale fibre as an algebra homomorphism. -/
abbrev fibAlg {X : EquivEtale R A} (x : (etaleFibre R A Ω).obj X) : X.B →ₐ[R] Ω := x

/-- **`γ` acts on the geometric fibres of finite étale covers by post-composition with `ρ`.** -/
def ActsBy (γ : temperedPi1 O R A V hV) (ρ : Ω → Ω) : Prop :=
  ∀ (X : EquivEtale R A) (f : X.B →ₐ[R] Ω),
    ⇑(fibAlg R A ((temperedToEtale O R A V hV γ).app X f)) = ρ ∘ ⇑f

end Def

section Map

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]
  {R' : Type u} [CommRing R'] [Algebra K R'] [Algebra R R'] [IsScalarTower K R R']
  {A' : Type u} [Group A'] [MulSemiringAction A' R'] [SMulCommClass A' K R']
  (μ : OrbMap R A R' A')
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  [Algebra R' Ω] [IsScalarTower K R' Ω] [IsScalarTower R R' Ω]
  {V : ValuationSubring Ω} {hV : V.comap (algebraMap K Ω) = O}

/-- `ActsBy` is preserved by `temperedPi1Map`. -/
theorem ActsBy.temperedPi1Map {γ : temperedPi1 O R' A' V hV} {ρ : Ω → Ω} (h : ActsBy γ ρ) :
    ActsBy (TemperedFundamentalGroups.temperedPi1Map μ V hV γ) ρ := by
  intro X f
  rw [temperedToEtale_temperedPi1Map]
  have key := h (EquivEtaleBC.bcEt μ X) ((EquivEtaleBC.bcEtFibreEquiv μ X).symm f)
  funext b
  change fibAlg R' A' ((temperedToEtale O R' A' V hV γ).app (EquivEtaleBC.bcEt μ X)
      ((EquivEtaleBC.bcEtFibreEquiv μ X).symm f)) (X.level.bcι μ b) = ρ (f b)
  rw [key]
  change ρ (X.level.bcRes μ (X.level.bcExt μ f) b) = ρ (f b)
  rw [FiniteLevel.bcRes_bcExt]

end Map

section Point

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]
  {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K Ω'] [Algebra R Ω] [Algebra R Ω']
  [IsScalarTower K R Ω] [IsScalarTower K R Ω']
  (σ : Ω ≃ₐ[R] Ω') {V : ValuationSubring Ω} {V' : ValuationSubring Ω'}
  (hσ : ∀ x, σ x ∈ V' ↔ x ∈ V) (hV : V.comap (algebraMap K Ω) = O)

/-- `ActsBy` along a change of the geometric point: `ρ ↦ σ ρ σ⁻¹`. -/
theorem ActsBy.pointEquiv {γ : temperedPi1 O R A V hV} {ρ : Ω → Ω} (h : ActsBy γ ρ) :
    ActsBy (temperedPi1PointEquiv O R A σ hσ hV γ) (σ ∘ ρ ∘ σ.symm) := by
  intro X f
  set e := etaleToTempFibreEquiv O R A V hV X
  set e' := etaleToTempFibreEquiv O R A V' (comap_eq_point σ hσ hV) X
  set p := TempObj.pointFibreEquiv σ hσ hV ((etaleToTemp O R A).obj X)
  have key1 : ∀ w, e' (p w) = (σ : Ω →ₐ[R] Ω').comp (e w) := by
    intro w
    induction w using Quotient.inductionOn
    rfl
  have key2 : e (p.symm (e'.symm f)) = (σ.symm : Ω' →ₐ[R] Ω).comp f := rfl
  change ⇑(fibAlg R A (e' (p (γ.app _ (p.symm (e'.symm f)))))) = _
  rw [key1, ← e.symm_apply_apply (p.symm (e'.symm f)), key2]
  have h' := h X ((σ.symm : Ω' →ₐ[R] Ω).comp f)
  change ⇑(fibAlg R A (e (γ.app _ (e.symm _)))) = _ at h'
  rw [AlgHom.coe_comp, h']
  funext b
  simp

end Point

section Ring

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R R' : Type u} [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
  {A A' : Type u} [Group A] [Group A'] [MulSemiringAction A R] [MulSemiringAction A' R']
  [SMulCommClass A K R] [SMulCommClass A' K R']
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [Algebra R' Ω]
  [IsScalarTower K R Ω] [IsScalarTower K R' Ω]
  (e : R ≃ₐ[K] R') (α : A ≃* A') (he : ∀ (a : A) (r : R), e (a • r) = α a • e r)
  (hΩ : ∀ r, algebraMap R' Ω (e r) = algebraMap R Ω r)
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

/-- `ActsBy` along a change of the coordinate ring. -/
theorem ActsBy.ringEquiv {γ : temperedPi1 O R A V hV} {ρ : Ω → Ω} (h : ActsBy γ ρ) :
    ActsBy (temperedPi1RingEquiv e α V hV he hΩ γ) ρ := by
  letI i₁ := algOfEquiv e
  letI i₂ := algOfEquivSymm e
  haveI : IsScalarTower K R' R := IsScalarTower.of_algebraMap_eq fun c => (e.symm.commutes c).symm
  haveI : IsScalarTower R' R Ω := IsScalarTower.of_algebraMap_eq fun r' => by
    change algebraMap R' Ω r' = algebraMap R Ω (e.symm r')
    rw [← hΩ, AlgEquiv.apply_symm_apply]
  exact h.temperedPi1Map (orbMapOfEquivSymm e α he)

end Ring

section Galois

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω]
  (O : ValuationSubring k) (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)

lemma temperedToEtale_eq_of_lift (γ : TempPi D O V hV) (σ : D.H)
    (hσ : (σ : Pi D) = tempToPi D O V hV γ) :
    temperedToEtale O D.R D.A V hV γ = D.toEtalePi1 σ := by
  apply D.equivPi1.injective
  change etaleToPi D (temperedToEtale O D.R D.A V hV γ) = etaleToPi D (D.toEtalePi1 σ)
  rw [etaleToPi_toEtalePi1, hσ]
  rfl

/-- **An element of `Π^tp` acts by any lift `σ ∈ H_L` of its image in `Π_U`.** -/
theorem actsBy_of_lift (γ : TempPi D O V hV) (σ : D.H)
    (hσ : (σ : Pi D) = tempToPi D O V hV γ) (hHL : (σ : Ω ≃ₐ[K₀ k t] Ω) ∈ D.HL) :
    ActsBy γ ⇑(σ : Ω ≃ₐ[K₀ k t] Ω) := by
  intro X f
  rw [temperedToEtale_eq_of_lift D O V hV γ σ hσ]
  funext b
  exact D.fibreSmul_of_mem hHL X f b

/-- **Acting by `τ ∈ H_L` determines the image in `Π_U`.** -/
theorem tempToPi_eq_of_actsBy (γ : TempPi D O V hV) (τ : D.H)
    (hHL : (τ : Ω ≃ₐ[K₀ k t] Ω) ∈ D.HL) (h : ActsBy γ ⇑(τ : Ω ≃ₐ[K₀ k t] Ω)) :
    tempToPi D O V hV γ = (τ : Pi D) := by
  have : temperedToEtale O D.R D.A V hV γ = D.toEtalePi1 τ := by
    refine FibreAut.ext fun X f => ?_
    change fibAlg D.R D.A _ = fibAlg D.R D.A _
    apply DFunLike.coe_injective
    change ⇑(fibAlg D.R D.A ((temperedToEtale O D.R D.A V hV γ).app X f)) =
      ⇑(D.fibreSmul τ X f)
    rw [h X f]
    funext b
    exact (D.fibreSmul_of_mem hHL X f b).symm
  change etaleToPi D (temperedToEtale O D.R D.A V hV γ) = _
  rw [this, etaleToPi_toEtalePi1]

end Galois

section Transport

open Iut.EtaleTheta

variable {k Ω₁ Ω₂ : Type u} [Field k] [Field Ω₁] [Field Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]
  {t₁ : Ω₁} {t₂ : Ω₂} (D₁ : GaloisData k t₁) (D₂ : GaloisData k t₂)
  [Subsingleton D₁.A] [Subsingleton D₂.A]
  (φ : Ω₁ ≃ₐ[k] Ω₂) (hA₁ : ∀ x ∈ A₀ k t₁, φ x ∈ A₀ k t₂) (hA₂ : ∀ x ∈ A₀ k t₂, φ.symm x ∈ A₀ k t₁)
  (hL : ∀ x, x ∈ D₁.L ↔ φ x ∈ D₂.L)
  (O : ValuationSubring k) {V₁ : ValuationSubring Ω₁} {V₂ : ValuationSubring Ω₂}
  (hV : ∀ x, φ x ∈ V₂ ↔ x ∈ V₁) (hV₁ : V₁.comap (algebraMap k Ω₁) = O)

/-- `ActsBy` along `tempPiEquiv`: `ρ ↦ φ ρ φ⁻¹`. -/
theorem ActsBy.tempPiEquiv {γ : TempPi D₁ O V₁ hV₁} {ρ : Ω₁ → Ω₁} (h : ActsBy γ ρ) :
    ActsBy (Iut.EtaleTheta.tempPiEquiv D₁ D₂ φ hA₁ hA₂ hL O hV hV₁ γ) (φ ∘ ρ ∘ φ.symm) := by
  letI := algR₁Ω₂ D₁ φ
  haveI : IsScalarTower k D₁.R Ω₂ := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k Ω₂ c = φ (algebraMap D₁.R Ω₁ (algebraMap k D₁.R c))
    rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  exact ActsBy.ringEquiv (coordEquiv φ hA₁ hA₂ hL) (mulEquivOfSubsingleton D₁.A D₂.A)
    (fun a r => by
      rw [Subsingleton.elim a 1, Subsingleton.elim ((mulEquivOfSubsingleton D₁.A D₂.A) 1) 1,
        one_smul, one_smul])
    (fun _ => rfl) V₂ _ (ActsBy.pointEquiv (phiR D₁ φ) hV hV₁ h)

end Transport

end TemperedFundamentalGroups
