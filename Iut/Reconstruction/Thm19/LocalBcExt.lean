/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.EllipticNF
import Iut.Reconstruction.Cusp.CoverIsoDGC
import CurvesJacobian.Cusp.BelyiCuspSpecPadic
import CurvesJacobian.Cusp.EllipticBaseChange
import CurvesJacobian.LocAn.DescentBase

/-!
# `E_K ∖ {O}` is the base change `(E ∖ {O})_K` (MR9, step (a): `localize` vs `bcExt`)

For an elliptic curve `E` over a field `K₀` of characteristic `0` and a field extension `K / K₀`,
there are two hyperbolic curves over `K` for "`E ∖ {O}` over `K`":

* `hypCurveE (E.map (algebraMap K₀ K))`: the once-punctured curve of the base-changed Weierstrass
  equation. This is the curve of iut's `localize` (`Orbicurve.baseChange`), which `piXArith`
  (`PrimeStrip/LocalArithBridge.lean`) identifies with the genuine `π₁` at `X_v`;
* `hypCurveXK K E = (hypCurveX E).bcExt K`: curves-jacobian's scheme-theoretic base change, on
  which the NF-points `ptDecompsNF` and the Belyi cuspidalisation over `K_v`
  (`Thm19/DecompIsoPadic.lean`) are stated.

This file identifies them:

* generic: `specSectionsIso` (`Spec Γ(U₁) ≅ Spec Γ(U₂)` from a `K`-isomorphism `U₁ ≅ U₂`) and
  **`exists_piEquiv_of_kIso`**: a `K`-isomorphism of hyperbolic curves induces a continuous
  isomorphism `Π_{U₁} ≃ₜ* Π_{U₂}` of the arithmetic fundamental groups of `arithmeticExt` (induced
  by `Spec Γ(U₁) ≅ Spec Γ(U₂)` up to a change of base point), which lies over conjugation by an
  element of `G_K`;
* **`kIsoBc`**: the `K`-isomorphism `E_K ∖ {O} ≅ (E ∖ {O})_K`, from
  `Γ(E ∖ {O}) = K₀[E]` (`sectionsXEAlgEquiv`), `K[E_K] ≅ K ⊗_{K₀} K₀[E]` (elliptic-curves'
  `baseChangeAlgEquiv`) and `(E ∖ {O})_K ≅ Spec (K ⊗_{K₀} Γ(E ∖ {O}))` (`bcExtSpecIso`);
* **`exists_piEquiv_bc`**: hence `Π_{E_K ∖ {O}} ≃ₜ* Π_{(E ∖ {O})_K}` over `G_K` up to conjugation.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale Belyi
  Belyi.Anabelian PreGaloisCategory CurvesJacobian CurvesJacobian.Cusp CurvesJacobian.LocAn HypCurve
  TensorProduct

universe u

noncomputable section

namespace Iut.Reconstruction.Thm19

/-! ### `K`-isomorphisms induce isomorphisms of `Π_U` -/

section KIsoPi

variable {K : Type u} [Field K] [CharZero K] {C₁ C₂ : HypCurve K}
  (hc₁ : (C₁.U : Set C₁.Xbar)ᶜ.Nonempty) (hc₂ : (C₂.U : Set C₂.Xbar)ᶜ.Nonempty)

/-- **`Spec Γ(U₁) ≅ Spec Γ(U₂)`** from a `K`-isomorphism `U₁ ≅ U₂` (the opens are affine). -/
def specSectionsIso (f : KIso C₁ C₂) : Spec Γ(C₁.Xbar, C₁.U) ≅ Spec Γ(C₂.Xbar, C₂.U) :=
  (isAffineOpen_U C₁ hc₁).isoSpec.symm ≪≫ f.1 ≪≫ (isAffineOpen_U C₂ hc₂).isoSpec

/-- `specSectionsIso` lies over `Spec K`. -/
lemma specSectionsIso_sKU (f : KIso C₁ C₂) :
    (specSectionsIso hc₁ hc₂ f).hom ≫ sKU C₂ = sKU C₁ := by
  simp only [specSectionsIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [isoSpec_hom_sKU C₂ hc₂, f.2, isoSpec_inv_toSpec C₁ hc₁]

variable (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- **A `K`-isomorphism of hyperbolic curves induces `Π_{U₁} ≃ₜ* Π_{U₂}` over `G_K`** (up to
conjugation by `c ∈ G_K`, from the change of base point): the isomorphism is induced by
`specSectionsIso` (`IsConjInduced`). -/
theorem exists_piEquiv_of_kIso (f : KIso C₁ C₂) :
    ∃ (Φ : π₁ᵉᵗ(basePoint Ω C₁ hc₁ ≫ baseChangeSpec K Ω Γ(C₁.Xbar, C₁.U)) ≃ₜ*
        π₁ᵉᵗ(basePoint Ω C₂ hc₂ ≫ baseChangeSpec K Ω Γ(C₂.Xbar, C₂.U)))
      (c : π₁ᵉᵗ(Spec.map (CommRingCat.ofHom (algebraMap K Ω)))),
      IsConjInduced (specSectionsIso hc₁ hc₂ f).hom (fun σ ↦ Φ σ) ∧
        ∀ σ, projGk Ω C₂ hc₂ (Φ σ) = c * projGk Ω C₁ hc₁ σ * c⁻¹ := by
  haveI := isIntegral_specSections C₁ hc₁
  haveI := isIntegral_specSections C₂ hc₂
  let e := specSectionsIso hc₁ hc₂ f
  let γ : fiber ((basePoint Ω C₁ hc₁ ≫ baseChangeSpec K Ω Γ(C₁.Xbar, C₁.U)) ≫ e.hom) ≅
      fiber (basePoint Ω C₂ hc₂ ≫ baseChangeSpec K Ω Γ(C₂.Xbar, C₂.U)) :=
    (nonempty_iso_of_fiberFunctor _ _).some
  let Φ := (CurvesJacobian.fundamentalGroupEquivOfIso e _).trans (autContinuousMulEquivOfIso γ)
  have H0 : IsConjInduced e.hom (fun σ ↦ Φ σ) := ⟨γ, fun _ ↦ rfl⟩
  have H2 : IsConjInduced (e.hom ≫ sKU C₂) (fun σ ↦ projGk Ω C₂ hc₂ (Φ σ)) :=
    (H0.comp (isConjInduced_fundamentalGroupMap_of_eq (sKU C₂)
      (basePoint_spec₂ Ω C₂ hc₂))).congr_fun fun _ ↦ rfl
  have H3 : IsConjInduced (sKU C₁) (fun σ ↦ projGk Ω C₁ hc₁ σ) :=
    isConjInduced_fundamentalGroupMap_of_eq (sKU C₁) (basePoint_spec₂ Ω C₁ hc₁)
  obtain ⟨c, hc⟩ := exists_conj_of_isConjInduced_same
    (H2.congr_hom (specSectionsIso_sKU hc₁ hc₂ f)) H3
  exact ⟨Φ, c, H0, hc⟩

end KIsoPi

/-! ### `E_K ∖ {O} ≅ (E ∖ {O})_K` -/

section Elliptic

variable {K₀ : Type u} [Field K₀] [NumberField K₀] (K : Type u) [Field K] [CharZero K]
  [Algebra K₀ K] (E : WeierstrassCurve K₀) [E.IsElliptic]

/-- **`Γ(E_K ∖ {O}) ≅ K ⊗_{K₀} Γ(E ∖ {O})`** as `K`-algebras (both are `K[E_K]`). -/
def sectionsBcAlgEquiv :
    K ⊗[K₀] Γ(curveE E, XE E) ≃ₐ[K]
      Γ(curveE (E.map (algebraMap K₀ K)), XE (E.map (algebraMap K₀ K))) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) (sectionsXEAlgEquiv E)).trans
    ((WeierstrassCurve.Affine.CoordinateRing.baseChangeAlgEquiv E.toAffine K).symm.trans
      (sectionsXEAlgEquiv (E.map (algebraMap K₀ K))).symm)

/-- `Spec` of a ring isomorphism. -/
def specIsoOfRingEquiv {R S : Type u} [CommRing R] [CommRing S] (a : R ≃+* S) :
    Spec (.of S) ≅ Spec (.of R) where
  hom := Spec.map (CommRingCat.ofHom a.toRingHom)
  inv := Spec.map (CommRingCat.ofHom a.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingEquiv.toRingHom_comp_symm_toRingHom]
    exact Spec.map_id _
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingEquiv.symm_toRingHom_comp_toRingHom]
    exact Spec.map_id _

/-- `(E ∖ {O})_K ≅ Spec (K ⊗_{K₀} Γ(E ∖ {O}))` (`bcExtSpecIso` with the affine model
`E ∖ {O} ≅ Spec Γ(E ∖ {O})`). -/
abbrev bcSpecIso : (hypCurveXK K E).U.toScheme ≅
    Spec (.of (K ⊗[K₀] Γ(curveE E, XE E))) :=
  bcExtSpecIso K (isAffineOpen_U (hypCurveX E) (compl_XE_nonempty E)).isoSpec
    (isoSpec_hom_sKU (hypCurveX E) (compl_XE_nonempty E))

lemma specIsoOfRingEquiv_hom {R S : Type u} [CommRing R] [CommRing S] (a : R ≃+* S) :
    (specIsoOfRingEquiv a).hom = Spec.map (CommRingCat.ofHom a.toRingHom) := rfl

lemma bcSpecIso_inv_toSpec :
    (bcSpecIso K E).inv ≫ (hypCurveXK K E).toSpec = strSpec K₀ K Γ(curveE E, XE E) := by
  rw [Iso.inv_comp_eq]
  exact (bcExtSpecIso_strSpec K _ _).symm

lemma specMap_sectionsBcAlgEquiv_strSpec :
    Spec.map (CommRingCat.ofHom (sectionsBcAlgEquiv K E).toRingEquiv.toRingHom) ≫
        strSpec K₀ K Γ(curveE E, XE E) =
      sKU (hypCurveE (E.map (algebraMap K₀ K))) := by
  rw [strSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact (sectionsBcAlgEquiv K E).toAlgHom.comp_algebraMap

/-- The isomorphism `E_K ∖ {O} ≅ (E ∖ {O})_K` of schemes:
`E_K ∖ {O} ≅ Spec Γ(E_K ∖ {O}) ≅ Spec (K ⊗_{K₀} Γ(E ∖ {O})) ≅ (E ∖ {O})_K`. -/
def bcOpenIso : (hypCurveE (E.map (algebraMap K₀ K))).U.toScheme ≅ (hypCurveXK K E).U.toScheme :=
  (isAffineOpen_U (hypCurveE (E.map (algebraMap K₀ K)))
      (compl_XE_nonempty (E.map (algebraMap K₀ K)))).isoSpec ≪≫
    specIsoOfRingEquiv (sectionsBcAlgEquiv K E).toRingEquiv ≪≫ (bcSpecIso K E).symm

lemma bcOpenIso_toSpec :
    (bcOpenIso K E).hom ≫ (hypCurveXK K E).toSpec =
      (hypCurveE (E.map (algebraMap K₀ K))).toSpec := by
  rw [bcOpenIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    bcSpecIso_inv_toSpec, specIsoOfRingEquiv_hom, specMap_sectionsBcAlgEquiv_strSpec]
  exact isoSpec_hom_sKU (hypCurveE (E.map (algebraMap K₀ K)))
    (compl_XE_nonempty (E.map (algebraMap K₀ K)))

/-- **The `K`-isomorphism `E_K ∖ {O} ≅ (E ∖ {O})_K`**. -/
def kIsoBc : KIso (hypCurveE (E.map (algebraMap K₀ K))) (hypCurveXK K E) :=
  ⟨bcOpenIso K E, bcOpenIso_toSpec K E⟩

variable (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]

/-- **`Π_{E_K ∖ {O}} ≃ₜ* Π_{(E ∖ {O})_K}` over `G_K`** (up to conjugation by `c ∈ G_K`): the
arithmetic fundamental group of iut's `localize` is that of curves-jacobian's `bcExt`. -/
theorem exists_piEquiv_bc :
    ∃ (Φ : π₁ᵉᵗ(basePoint Ω (hypCurveE (E.map (algebraMap K₀ K)))
          (compl_XE_nonempty (E.map (algebraMap K₀ K))) ≫
        baseChangeSpec K Ω Γ(curveE (E.map (algebraMap K₀ K)), XE (E.map (algebraMap K₀ K)))) ≃ₜ*
        π₁ᵉᵗ(basePoint Ω (hypCurveXK K E) (compl_XEK_nonempty K E) ≫
          baseChangeSpec K Ω Γ((hypCurveXK K E).Xbar, (hypCurveXK K E).U)))
      (c : π₁ᵉᵗ(Spec.map (CommRingCat.ofHom (algebraMap K Ω)))),
      ∀ σ, projGk Ω (hypCurveXK K E) (compl_XEK_nonempty K E) (Φ σ) =
        c * projGk Ω (hypCurveE (E.map (algebraMap K₀ K)))
          (compl_XE_nonempty (E.map (algebraMap K₀ K))) σ * c⁻¹ := by
  obtain ⟨Φ, c, -, h⟩ := exists_piEquiv_of_kIso (compl_XE_nonempty (E.map (algebraMap K₀ K)))
    (compl_XEK_nonempty K E) Ω (kIsoBc K E)
  exact ⟨Φ, c, h⟩

end Elliptic

end Iut.Reconstruction.Thm19
