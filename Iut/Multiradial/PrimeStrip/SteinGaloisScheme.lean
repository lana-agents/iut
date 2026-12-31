/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.SteinGalois

/-!
# Galois transitivity on the fibres of proper maps: scheme-theoretic steps (WP-SGF)

Mathlib language only, **proved** with standard axioms (the Stein factorisation enters only as the
hypothesis `SteinFactorisationAffine`, a named published statement, see
`PrimeStrip/SteinGalois.lean`).

* `stein_affine`: for `f` proper and `V ⊆ Y` affine with noetherian ring, `Γ(Y, V) → Γ(X, f⁻¹V)`
  is finite and two points of `f⁻¹V` with the same image in `Spec Γ(X, f⁻¹V)` lie in the same
  connected component of their fibre of `f` (from `SteinFactorisationAffine` applied to
  `f⁻¹V ⟶ Spec Γ(Y, V)`).
* `secAut`: the ring automorphism of `Γ(X, f⁻¹V)` given by an automorphism of `X` over `f`, with
  its functoriality, `Γ(Y, V)`-linearity and the equivariance `toSpecΓ_secAut` of the map
  `f⁻¹V → Spec Γ(X, f⁻¹V)`.
-/

universe u

open CategoryTheory AlgebraicGeometry Topology Set

namespace Iut

namespace Multiradial

namespace PrimeStrip

namespace SteinGaloisScheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Stein factorisation over an affine open** (proved from the named published statement
`SteinFactorisationAffine`): `Γ(Y, V) → Γ(X, f⁻¹V)` is finite, and two points of `f⁻¹V` with the
same image in `Spec Γ(X, f⁻¹V)` lie in the same connected component of their fibre of `f`. -/
theorem stein_affine (hS : SteinFactorisationAffine.{u}) [IsProper f] {V : Y.Opens}
    (hV : IsAffineOpen V) [IsNoetherianRing Γ(Y, V)] :
    (f.app V).hom.Finite ∧ ∀ x₁ x₂ : (f ⁻¹ᵁ V).toScheme,
      (f ⁻¹ᵁ V).toSpecΓ x₁ = (f ⁻¹ᵁ V).toSpecΓ x₂ →
        x₁.1 ∈ connectedComponentIn (f ⁻¹' {f x₂.1}) x₂.1 := by
  set U := f ⁻¹ᵁ V
  set g : U.toScheme ⟶ Spec Γ(Y, V) := U.toSpecΓ ≫ Spec.map (f.app V) with hg
  have hg' : g = f ∣_ V ≫ hV.isoSpec.hom := by
    rw [hg, Scheme.Opens.toSpecΓ_naturality, hV.isoSpec_hom]
  haveI : IsProper g := by rw [hg']; infer_instance
  obtain ⟨hfin, hconn⟩ := hS Γ(Y, V) U.toScheme g inferInstance inferInstance
  refine ⟨?_, ?_⟩
  · have : (Scheme.ΓSpecIso _).inv ≫ g.appTop = f.app V ≫ U.topIso.inv := by
      simp [hg, Scheme.Opens.toSpecΓ_appTop]
    rw [this] at hfin
    have h2 : (f.app V).hom = U.topIso.hom.hom.comp (f.app V ≫ U.topIso.inv).hom := by
      rw [← CommRingCat.hom_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h2]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _
      (U.topIso.commRingCatIsoToRingEquiv.surjective)) hfin
  · intro x₁ x₂ h
    have h1 : U.toScheme.toSpecΓ x₁ = U.toScheme.toSpecΓ x₂ := by
      have hinj : Function.Injective (Spec.map U.topIso.inv) := by
        intro a b hab
        rw [Spec.map_apply, Spec.map_apply] at hab
        exact PrimeSpectrum.comap_injective_of_surjective _
          U.topIso.symm.commRingCatIsoToRingEquiv.surjective hab
      apply hinj
      change (U.toScheme.toSpecΓ ≫ Spec.map U.topIso.inv) x₁ =
        (U.toScheme.toSpecΓ ≫ Spec.map U.topIso.inv) x₂
      exact h
    have hpre := hconn (U.toScheme.toSpecΓ x₂)
    have himg := hpre.image _ (U.ι.continuous.continuousOn)
    refine himg.subset_connectedComponentIn ⟨x₂, rfl, rfl⟩ ?_ ⟨x₁, h1, rfl⟩
    rintro _ ⟨p, hp, rfl⟩
    have hgp : g p = g x₂ := by
      simp only [hg, Scheme.Hom.comp_apply]
      congr 1
      change (U.toScheme.toSpecΓ ≫ Spec.map U.topIso.inv) p =
        (U.toScheme.toSpecΓ ≫ Spec.map U.topIso.inv) x₂
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      rw [show U.toScheme.toSpecΓ p = U.toScheme.toSpecΓ x₂ from hp]
    rw [hg'] at hgp
    simp only [Scheme.Hom.comp_apply] at hgp
    have := congrArg Subtype.val ((Scheme.homeoOfIso hV.isoSpec).injective hgp)
    change ((f ∣_ V) p).1 = ((f ∣_ V) x₂).1 at this
    rw [morphismRestrict_base_coe, morphismRestrict_base_coe] at this
    exact this

section Aut

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)

lemma appLE_eq_id_of_eq {Z : Scheme.{u}} (W : Z.Opens) (g : Z ⟶ Z) (hg : g = 𝟙 Z)
    (h : W ≤ g ⁻¹ᵁ W) : g.appLE W W h = 𝟙 _ := by
  subst hg
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Z.presheaf.map_id _

lemma appLE_eq_app_of_eq (g : X ⟶ Y) (hg : g = f) (h : f ⁻¹ᵁ V ≤ g ⁻¹ᵁ V) :
    g.appLE V (f ⁻¹ᵁ V) h = f.app V := by
  subst hg
  exact Scheme.Hom.appLE_eq_app _

lemma preimage_eq_of_comp_eq (e : X ⟶ X) (he : e ≫ f = f) : e ⁻¹ᵁ (f ⁻¹ᵁ V) = f ⁻¹ᵁ V := by
  ext x
  change f (e x) ∈ V ↔ f x ∈ V
  rw [← Scheme.Hom.comp_apply, he]

/-- The ring automorphism of `Γ(X, f⁻¹V)` given by an automorphism `e` of `X` over `f`
(pull-back of sections along `e`). -/
noncomputable def secAut (e : X ≅ X) (he : e.hom ≫ f = f) :
    Γ(X, f ⁻¹ᵁ V) ≃+* Γ(X, f ⁻¹ᵁ V) :=
  have he' : e.inv ≫ f = f := by
    conv_lhs => rw [← he]
    rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
  { toFun := e.hom.appLE (f ⁻¹ᵁ V) (f ⁻¹ᵁ V) (preimage_eq_of_comp_eq f V e.hom he).ge
    invFun := e.inv.appLE (f ⁻¹ᵁ V) (f ⁻¹ᵁ V) (preimage_eq_of_comp_eq f V e.inv he').ge
    left_inv := fun a => by
      change (e.hom.appLE _ _ _ ≫ e.inv.appLE _ _ _) a = a
      rw [Scheme.Hom.appLE_comp_appLE, appLE_eq_id_of_eq _ _ e.inv_hom_id]
      rfl
    right_inv := fun a => by
      change (e.inv.appLE _ _ _ ≫ e.hom.appLE _ _ _) a = a
      rw [Scheme.Hom.appLE_comp_appLE, appLE_eq_id_of_eq _ _ e.hom_inv_id]
      rfl
    map_mul' := map_mul _
    map_add' := map_add _ }

lemma secAut_apply (e : X ≅ X) (he : e.hom ≫ f = f) (a : Γ(X, f ⁻¹ᵁ V)) :
    secAut f V e he a =
      e.hom.appLE (f ⁻¹ᵁ V) (f ⁻¹ᵁ V) (preimage_eq_of_comp_eq f V e.hom he).ge a := rfl

lemma secAut_app (e : X ≅ X) (he : e.hom ≫ f = f) (c : Γ(Y, V)) :
    secAut f V e he (f.app V c) = f.app V c := by
  rw [secAut_apply]
  change (f.app V ≫ e.hom.appLE _ _ _) c = f.app V c
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
    appLE_eq_app_of_eq f V _ he, Scheme.Hom.app_eq_appLE]

lemma secAut_trans (e₁ e₂ : X ≅ X) (h₁ : e₁.hom ≫ f = f) (h₂ : e₂.hom ≫ f = f)
    (h₁₂ : (e₁ ≪≫ e₂).hom ≫ f = f) (a : Γ(X, f ⁻¹ᵁ V)) :
    secAut f V (e₁ ≪≫ e₂) h₁₂ a = secAut f V e₁ h₁ (secAut f V e₂ h₂ a) := by
  simp only [secAut_apply]
  change _ = (e₂.hom.appLE _ _ _ ≫ e₁.hom.appLE _ _ _) a
  rw [Scheme.Hom.appLE_comp_appLE]
  rfl

lemma secAut_symm (e : X ≅ X) (h : e.hom ≫ f = f) (h' : e.symm.hom ≫ f = f)
    (a : Γ(X, f ⁻¹ᵁ V)) : secAut f V e.symm h' a = (secAut f V e h).symm a := rfl

/-- Points of `f⁻¹V` to primes of `Γ(X, f⁻¹V)`: equivariance under `secAut`. -/
lemma toSpecΓ_secAut (e : X ≅ X) (he : e.hom ≫ f = f) (x : (f ⁻¹ᵁ V).toScheme) :
    (f ⁻¹ᵁ V).toSpecΓ (e.hom.resLE (f ⁻¹ᵁ V) (f ⁻¹ᵁ V)
      (preimage_eq_of_comp_eq f V e.hom he).ge x) =
      PrimeSpectrum.comap (secAut f V e he : Γ(X, f ⁻¹ᵁ V) →+* Γ(X, f ⁻¹ᵁ V))
        ((f ⁻¹ᵁ V).toSpecΓ x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Opens.toSpecΓ_SpecMap_appLE, Scheme.Hom.comp_apply,
    Spec.map_apply]
  rfl

/-- Lying over: the prime of a point of `f⁻¹V` lies over the prime of its image. -/
lemma comap_toSpecΓ (x : (f ⁻¹ᵁ V).toScheme) :
    PrimeSpectrum.comap (f.app V).hom ((f ⁻¹ᵁ V).toSpecΓ x) = V.toSpecΓ ((f ∣_ V) x) := by
  rw [← Spec.map_apply, ← Scheme.Hom.comp_apply, Scheme.Opens.toSpecΓ_naturality,
    Scheme.Hom.comp_apply]

end Aut

end SteinGaloisScheme

end PrimeStrip

end Multiradial

end Iut
