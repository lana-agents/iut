/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Theater.GalMor

/-!
# Transport of morphisms of Galois categories along equivalences (MR30 Phase I, WP-H1)

IUT I, §0: an isomorphism of categories `C₁' ⥲ C₁` and `C₂' ⥲ C₂` transports a (poly-)morphism
`C₁ → C₂` to a (poly-)morphism `C₁' → C₂'`; this is how the bridges of an abstract Hodge theater
are compared with the model bridges ("isomorphisms ... that conjugate `†φ` to `φ`", IUT I,
Definitions 4.6, 6.11). For a morphism presented by `(e₁, e₂, f)` (`GalTriple`) the transport
along `E₁ : C₁' ≌ C₁`, `E₂ : C₂' ≌ C₂` is presented by `(E₁ ⋙ e₁, E₂ ⋙ e₂, f)`.

* `GalMor.pull`, `PolyMor.pull`: the transport (well defined on the quotient `GalMor`);
* it only depends on the isomorphism classes of `E₁`, `E₂` (`pull_congr`), is trivial for the
  identities (`pull_refl`), and is functorial (`pull_pull`); hence it is a bijection with inverse
  the transport along `E₁.symm`, `E₂.symm` (`pull_symm_pull`, `pull_pull_symm`);
* it is compatible with composites (`IsComp.pull`) and with the composition of poly-morphisms
  (**`PolyMor.pull_comp`**).
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace Theater

open CategoryTheory Iut.Frobenioid

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

section Twist

variable {C' : Type u₄} [Category.{v₄} C'] {C : Type u₁} [Category.{v₁} C] {G : Type} [Group G]
  [TopologicalSpace G]

/-- Twists are stable under pre-composition. -/
lemma Twist.precomp (F : C' ⥤ C) {e e' : C ⥤ OrbitObj G} {σ : G ≃ₜ* G}
    (h : Twist e e' σ) : Twist (F ⋙ e) (F ⋙ e') σ := by
  obtain ⟨i⟩ := h
  exact ⟨Functor.isoWhiskerLeft F i ≪≫ (Functor.associator F e _).symm⟩

/-- Isomorphic functors differ by the trivial twist. -/
lemma Twist.of_iso {e e' : C ⥤ OrbitObj G} (i : e' ≅ e) :
    Twist e e' (ContinuousMulEquiv.refl G) := by
  obtain ⟨j⟩ := Twist.rfl' e
  exact ⟨i ≪≫ j⟩

end Twist

section Pull

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃]
  {C₁' : Type u₄} [Category.{v₄} C₁'] {C₂' : Type u₅} [Category.{v₅} C₂']
  {C₃' : Type u₆} [Category.{v₆} C₃']
  {G₁ G₂ G₃ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  [Group G₃] [TopologicalSpace G₃]

/-- The transport of a presentation along `E₁ : C₁' ≌ C₁`, `E₂ : C₂' ≌ C₂`. -/
def GalTriple.pull (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) (t : GalTriple C₁ C₂ G₁ G₂) :
    GalTriple C₁' C₂' G₁ G₂ :=
  ⟨E₁.trans t.e₁, E₂.trans t.e₂, t.f⟩

/-- **The transport of a morphism `C₁ → C₂` along `E₁ : C₁' ≌ C₁`, `E₂ : C₂' ≌ C₂`** (IUT I,
§0): the morphism `C₁' → C₂'` presented by `(E₁ ⋙ e₁, E₂ ⋙ e₂, f)`. -/
def GalMor.pull (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) :
    GalMor C₁ C₂ G₁ G₂ → GalMor C₁' C₂' G₁ G₂ :=
  Quotient.map (GalTriple.pull E₁ E₂) fun t t' h => by
    have h' : TripleRel t t' := h
    obtain ⟨σ, τ, h₁, h₂, h₃⟩ := h'
    exact (show TripleRel (t.pull E₁ E₂) (t'.pull E₁ E₂) from
      ⟨σ, τ, h₁.precomp E₁.functor, h₂.precomp E₂.functor, h₃⟩)

@[simp] lemma GalMor.pull_mk (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) (t : GalTriple C₁ C₂ G₁ G₂) :
    GalMor.pull E₁ E₂ (GalMor.mk t) = GalMor.mk (t.pull E₁ E₂) := rfl

/-- The transport only depends on the isomorphism classes of the equivalences. -/
lemma GalMor.pull_congr {E₁ E₁' : C₁' ≌ C₁} {E₂ E₂' : C₂' ≌ C₂} (i₁ : E₁.functor ≅ E₁'.functor)
    (i₂ : E₂.functor ≅ E₂'.functor) (m : GalMor C₁ C₂ G₁ G₂) :
    GalMor.pull E₁ E₂ m = GalMor.pull E₁' E₂' m := by
  obtain ⟨t, rfl⟩ := GalMor.mk_surjective m
  exact GalMor.mk_eq_mk.2 ⟨_, _, Twist.of_iso (Functor.isoWhiskerRight i₁.symm t.e₁.functor),
    Twist.of_iso (Functor.isoWhiskerRight i₂.symm t.e₂.functor), TwistHom.rfl' _⟩

/-- The transport along the identities is the identity. -/
@[simp] lemma GalMor.pull_refl (m : GalMor C₁ C₂ G₁ G₂) :
    GalMor.pull CategoryTheory.Equivalence.refl CategoryTheory.Equivalence.refl m = m := by
  obtain ⟨t, rfl⟩ := GalMor.mk_surjective m
  exact GalMor.mk_eq_mk.2 ⟨_, _, Twist.of_iso (Functor.leftUnitor t.e₁.functor).symm,
    Twist.of_iso (Functor.leftUnitor t.e₂.functor).symm, TwistHom.rfl' _⟩

/-- **The transport is functorial.** -/
lemma GalMor.pull_pull {C₁'' : Type u₃} [Category.{v₃} C₁''] {C₂'' : Type u₆}
    [Category.{v₆} C₂''] (E₁ : C₁'' ≌ C₁') (E₂ : C₂'' ≌ C₂') (F₁ : C₁' ≌ C₁) (F₂ : C₂' ≌ C₂)
    (m : GalMor C₁ C₂ G₁ G₂) :
    GalMor.pull E₁ E₂ (GalMor.pull F₁ F₂ m) = GalMor.pull (E₁.trans F₁) (E₂.trans F₂) m := by
  obtain ⟨t, rfl⟩ := GalMor.mk_surjective m
  exact GalMor.mk_eq_mk.2 ⟨_, _, Twist.of_iso (Functor.associator _ _ _),
    Twist.of_iso (Functor.associator _ _ _), TwistHom.rfl' _⟩

/-- The transport along `E.symm` undoes the transport along `E`. -/
@[simp] lemma GalMor.pull_symm_pull (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) (m : GalMor C₁ C₂ G₁ G₂) :
    GalMor.pull E₁.symm E₂.symm (GalMor.pull E₁ E₂ m) = m := by
  rw [GalMor.pull_pull, GalMor.pull_congr (E₁ := E₁.symm.trans E₁)
    (E₁' := CategoryTheory.Equivalence.refl) (E₂ := E₂.symm.trans E₂)
    (E₂' := CategoryTheory.Equivalence.refl) E₁.counitIso E₂.counitIso, GalMor.pull_refl]

/-- The transport along `E` undoes the transport along `E.symm`. -/
@[simp] lemma GalMor.pull_pull_symm (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂)
    (m : GalMor C₁' C₂' G₁ G₂) : GalMor.pull E₁ E₂ (GalMor.pull E₁.symm E₂.symm m) = m := by
  rw [GalMor.pull_pull, GalMor.pull_congr (E₁ := E₁.trans E₁.symm)
    (E₁' := CategoryTheory.Equivalence.refl) (E₂ := E₂.trans E₂.symm)
    (E₂' := CategoryTheory.Equivalence.refl) E₁.unitIso.symm E₂.unitIso.symm, GalMor.pull_refl]

lemma GalMor.pull_injective (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) :
    Function.Injective (GalMor.pull (G₁ := G₁) (G₂ := G₂) E₁ E₂) := fun m m' h => by
  rw [← GalMor.pull_symm_pull E₁ E₂ m, h, GalMor.pull_symm_pull]

/-- **Transport preserves composites.** -/
lemma IsComp.pull (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) (E₃ : C₃' ≌ C₃) {a : GalMor C₁ C₂ G₁ G₂}
    {b : GalMor C₂ C₃ G₂ G₃} {c : GalMor C₁ C₃ G₁ G₃} (h : IsComp a b c) :
    IsComp (GalMor.pull E₁ E₂ a) (GalMor.pull E₂ E₃ b) (GalMor.pull E₁ E₃ c) := by
  obtain ⟨t, s, rfl, rfl, ⟨i⟩, rfl⟩ := h
  exact ⟨t.pull E₁ E₂, s.pull E₂ E₃, rfl, rfl, ⟨Functor.isoWhiskerLeft E₂.functor i⟩, rfl⟩

/-- **The transport of a poly-morphism** (IUT I, §0): the set of transported morphisms. -/
def PolyMor.pull (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) (P : PolyMor C₁ C₂ G₁ G₂) :
    PolyMor C₁' C₂' G₁ G₂ :=
  GalMor.pull E₁ E₂ '' P

lemma PolyMor.mem_pull {E₁ : C₁' ≌ C₁} {E₂ : C₂' ≌ C₂} {P : PolyMor C₁ C₂ G₁ G₂}
    {m : GalMor C₁ C₂ G₁ G₂} : GalMor.pull E₁ E₂ m ∈ P.pull E₁ E₂ ↔ m ∈ P :=
  (GalMor.pull_injective E₁ E₂).mem_set_image

lemma PolyMor.pull_congr {E₁ E₁' : C₁' ≌ C₁} {E₂ E₂' : C₂' ≌ C₂} (i₁ : E₁.functor ≅ E₁'.functor)
    (i₂ : E₂.functor ≅ E₂'.functor) (P : PolyMor C₁ C₂ G₁ G₂) :
    P.pull E₁ E₂ = P.pull E₁' E₂' := by
  exact Set.image_congr fun m _ => GalMor.pull_congr i₁ i₂ m

@[simp] lemma PolyMor.pull_refl (P : PolyMor C₁ C₂ G₁ G₂) :
    P.pull CategoryTheory.Equivalence.refl CategoryTheory.Equivalence.refl = P := by
  ext m
  simp [PolyMor.pull]

lemma PolyMor.pull_pull {C₁'' : Type u₃} [Category.{v₃} C₁''] {C₂'' : Type u₆}
    [Category.{v₆} C₂''] (E₁ : C₁'' ≌ C₁') (E₂ : C₂'' ≌ C₂') (F₁ : C₁' ≌ C₁) (F₂ : C₂' ≌ C₂)
    (P : PolyMor C₁ C₂ G₁ G₂) :
    (P.pull F₁ F₂).pull E₁ E₂ = P.pull (E₁.trans F₁) (E₂.trans F₂) := by
  unfold PolyMor.pull
  rw [Set.image_image]
  exact Set.image_congr fun m _ => GalMor.pull_pull E₁ E₂ F₁ F₂ m

@[simp] lemma PolyMor.pull_symm_pull (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) (P : PolyMor C₁ C₂ G₁ G₂) :
    (P.pull E₁ E₂).pull E₁.symm E₂.symm = P := by
  unfold PolyMor.pull
  rw [Set.image_image]
  simp

@[simp] lemma PolyMor.pull_pull_symm (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂)
    (P : PolyMor C₁' C₂' G₁ G₂) : (P.pull E₁.symm E₂.symm).pull E₁ E₂ = P := by
  unfold PolyMor.pull
  rw [Set.image_image]
  simp

/-- Transport along `E ⋙ F⁻¹` of a poly-morphism transported along `F` is the transport along
`E`. -/
lemma PolyMor.pull_trans_symm_pull {C₁'' : Type u₃} [Category.{v₃} C₁''] {C₂'' : Type u₆}
    [Category.{v₆} C₂''] (E₁ : C₁'' ≌ C₁) (E₂ : C₂'' ≌ C₂) (F₁ : C₁' ≌ C₁) (F₂ : C₂' ≌ C₂)
    (P : PolyMor C₁ C₂ G₁ G₂) :
    (P.pull F₁ F₂).pull (E₁.trans F₁.symm) (E₂.trans F₂.symm) = P.pull E₁ E₂ := by
  rw [PolyMor.pull_pull]
  exact PolyMor.pull_congr (E₁ := (E₁.trans F₁.symm).trans F₁) (E₁' := E₁)
    (E₂ := (E₂.trans F₂.symm).trans F₂) (E₂' := E₂)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E₁.functor F₁.counitIso ≪≫
      Functor.rightUnitor _)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E₂.functor F₂.counitIso ≪≫
      Functor.rightUnitor _) P

/-- **Transport is compatible with the composition of poly-morphisms.** -/
theorem PolyMor.pull_comp (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) (E₃ : C₃' ≌ C₃)
    (P : PolyMor C₁ C₂ G₁ G₂) (Q : PolyMor C₂ C₃ G₂ G₃) :
    (P.comp Q).pull E₁ E₃ = (P.pull E₁ E₂).comp (Q.pull E₂ E₃) := by
  ext c
  constructor
  · rintro ⟨c₀, ⟨a, ha, b, hb, h⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h.pull E₁ E₂ E₃⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩
    have h' := h.pull E₁.symm E₂.symm E₃.symm
    rw [GalMor.pull_symm_pull, GalMor.pull_symm_pull] at h'
    exact ⟨_, ⟨a, ha, b, hb, h'⟩, GalMor.pull_pull_symm E₁ E₃ c⟩

end Pull

end Theater

end Multiradial

end Iut
