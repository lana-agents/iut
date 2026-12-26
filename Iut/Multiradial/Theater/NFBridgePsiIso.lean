/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Theater.NFBridgePsi

/-!
# `ψ^NF` is a full poly-isomorphism; compatibility with isomorphisms (MR30 Phase I, WP-H2g)

IUT I, Example 5.4 (iv), (v), Definition 5.5 (i) (d) and Corollary 5.6 (`references/iut1.txt`,
l.9051–9142, l.9268–9310). Example 5.4 (iv) defines a poly-morphism `‡F → †F^⊚` "to be a full
poly-isomorphism `‡F ⥲ †F^⊚|δ` for some `δ ∈ LabCusp(†D^⊚)`", which "may be thought of as 'lying
over' an induced poly-morphism `‡D → †D^⊚`"; Example 5.4 (v): "there exists a unique
poly-morphism `†ψ^NF_⋇ : †F_J → †F^⊚` that lies over `†φ^NF_⋇`".

`HT.psiNF A ι j E` (WP-H2f, `Theater/NFBridgePsi.lean`) is the set of classes of isomorphisms
`‡F_j|_{V^non} ≅ F^⊚|δ|_{V^non}` whose `D`-parts, composed with the decomposition maps
`φ_v = phiNFDot D v` and `E : ‡D^⊚ ≌ D^⊚`, lie in the `D-NF`-bridge `A.phiNF j v`. WP-H2f did not
show that this set is ever nonempty.

## Contents

* **`HT.liesOverNF_twist`**: let `(f, E')` be identifications with the models for which the
  bridge `A.phiNF` is the transported model bridge (the defining condition `HT.isNF`), and let
  `γ ∈ N(π₁(C̲_K))` be an automorphism of `C̲_K` with `χ(γ) = j`. Then for
  `E = twistE E' γ = E' ⋙ (conj γ)⁻¹_*`, **every** class of isomorphisms `‡D_j ≅ D(F^⊚|δ)`
  lies over `‡φ^NF_j`. Proved from `HT.isNF` and composition lemmas for `GalMor`
  (`mk_mem_full_comp`, `isComp_mk_of_eq`); it uses that `φ^NF_j` contains `α ∘ φ_v ∘ γ` for every
  `α ∈ Aut(D_v)` and every `γ` with `χ(γ) = j` (IUT I, Example 4.3 (ii), (iv)).
* **`HT.psiNF_twist_eq_univ`**: hence for this `E`, `ψ^NF_j` is the set of **all** classes of
  isomorphisms `‡F_j|_{V^non} ≅ F^⊚|δ|_{V^non}`, i.e. the full poly-isomorphism of Example 5.4
  (iv). **`HT.psiNF_twist_nonempty`**: it is nonempty (every constituent of `‡F_j` and of
  `F^⊚|δ` is isomorphic to `C_v`, `fCircLocIso`).
* **`HT.exists_psiNF_eq_univ`**, **`HT.exists_psiNF_nonempty`**: for every `HT` `A` and every
  `j ∈ J` there is an `E` (a `δ`) with `ψ^NF_j = Isom(‡F_j, F^⊚|δ)`, nonempty: for every `j`
  from the named classical inputs of `chi_surjective` (`χ` surjective, IUT I,
  Example 4.3 (i)); for `j` with `χ`-label `1` with no inputs at all
  (`HT.exists_psiNF_eq_univ_one`).
* **`HT.psiNF_eq_empty_or_univ`**: for **every** `E`, `ψ^NF_j(E)` is empty or the full
  poly-isomorphism: `‡φ^NF_j` is stable under pre-composition with automorphisms of `‡D_{j,v}`
  (`HT.phiNF_pullCls_left_subset`, from `HT.isNF` and `phiNFStarEps_pull_left`), so if one class
  lies over `‡φ^NF_j`, all do (`HT.liesOverNF_of_liesOverNF`).
* **`HT.liesOverNF_iso`**, **`HT.Iso.mem_psiNF_iff`**, **`HT.Iso.psiNF_bijOn`**: compatibility of
  isomorphisms of `HT`s with `ψ^NF` (IUT I, Definition 5.5 (i), Corollary 5.6 (ii)): for
  `x : A.Iso h B`, a representative `e` of the induced class `†D^⊚ ≅ ‡D^⊚` and any `E` for `B`,
  pre-composition with the class `x.FJ j : †F_j ≅ ‡F_j` maps `B.psiNF ι j E` bijectively onto
  `A.psiNF ι j (e ⋙ E)`. Proved from the compatibility `x.compat_NF` of `x` with the
  `D-NF`-bridges and the functoriality of transport (`PolyMor.pullCls_trans`,
  `PolyMor.pullCls_subset_iff`). This is the sense in which `HT.Iso`, which has no `ψ^NF`-field,
  is compatible with `ψ^NF`: the compatibility follows from the `D`-compatibility, as IUT I
  Corollary 5.6 says (`ψ^NF` is determined by `φ^NF`).

## What this does and does not say (honesty)

* `HT.psiNF_eq_empty_or_univ` shows that the condition `LiesOverNF` (an **inclusion** of the
  transported `{φ_v}` in `A.phiNF j v`) constrains only `E`, not the class of isomorphisms of
  `F`-prime-strips: `A.phiNF j v` is stable under `Aut(‡D_{j,v})`. So `ψ^NF_j(E)` is either empty
  or everything. This matches Example 5.4 (iv) (`ψ^NF_j` is a *full* poly-isomorphism onto
  `F^⊚|δ`), but it also means that the uniqueness statement of WP-H2f (`psiNF_toD_injective`) is
  about distinct classes inside a full poly-isomorphism, not a uniqueness of the poly-morphism.
* Which `E` give a nonempty `ψ^NF_j` is shown only in one direction: `E' ⋙ (conj γ)⁻¹_*` with
  `χ(γ) = j` works. That other `E` (those not of this form up to `Aut_ϵ`) give the empty set is
  not proved; it would need that `φ_v` composed with an automorphism of `π₁(C̲_K)` lies in
  `φ^NF_j` only if the automorphism has `χ = j` (decomposition groups determine the label).
* "Lies over" is formalised as the inclusion of the induced morphisms in `φ^NF_j`, not as the
  equality of the induced poly-morphism with `φ^NF_j`. IUT I, Example 5.4 (iv) says a
  poly-morphism `‡F → †F^⊚` "may be thought of as 'lying over' an induced poly-morphism
  `‡D → †D^⊚`" and that it "is fixed by […] post-composition with automorphisms
  `∈ Aut_ϵ(†F^⊚)`"; the induced poly-morphism of the full poly-isomorphism is then the
  `Aut(D_v)`-orbit of `φ_v` saturated by `Aut_ϵ(D^⊚)`. That this saturation equals `φ^NF_j` is not
  formalised here.
* `V^arc` is still not covered (see `Theater/FCircLoc.lean` and `PrimeStrip/ArcLoc.lean`).
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory NumberField Iut.HodgeTheater Iut.Frobenioid PrimeStrip Iut.Anabelian
  Iut.Reconstruction Iut.Reconstruction.Thm19 Belyi.Anabelian

/-! ### Generic lemmas on presentations of morphisms -/

section Generic

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃]
  {G₁ G₂ G₃ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  [Group G₃] [TopologicalSpace G₃]

/-- Presentations with the same equivalences and pointwise equal homomorphisms are equal. -/
lemma GalMor.mk_congr_f (e₁ : C₁ ≌ OrbitObj G₁) (e₂ : C₂ ≌ OrbitObj G₂) {f f' : G₁ →ₜ* G₂}
    (h : ∀ x, f x = f' x) : GalMor.mk ⟨e₁, e₂, f⟩ = GalMor.mk ⟨e₁, e₂, f'⟩ := by
  rw [ContinuousMonoidHom.ext h]

/-- **Composites of presentations with a common middle equivalence**: `h = g ∘ f` pointwise. -/
lemma isComp_mk_of_eq (e₁ : C₁ ≌ OrbitObj G₁) (e : C₂ ≌ OrbitObj G₂) (e₃ : C₃ ≌ OrbitObj G₃)
    {f : G₁ →ₜ* G₂} {g : G₂ →ₜ* G₃} {h : G₁ →ₜ* G₃} (hfg : ∀ x, h x = g (f x)) :
    IsComp (GalMor.mk ⟨e₁, e, f⟩) (GalMor.mk ⟨e, e₃, g⟩) (GalMor.mk ⟨e₁, e₃, h⟩) := by
  rw [GalMor.mk_congr_f e₁ e₃ (f' := g.comp f) hfg]
  exact isComp_mk _ _ ⟨Iso.refl _⟩

/-- **Pre-composition with an automorphism of `B(G₁)⁰`**: the morphism presented by
`(α, e₂, f)` lies in `full ∘ {(id, e₂, f)}` (it is the composite of the isomorphism induced by
`α` with `(id, e₂, f)`). -/
lemma mk_mem_full_comp (α : OrbitObj G₁ ≌ OrbitObj G₁) (e₂ : C₂ ≌ OrbitObj G₂)
    (f : G₁ →ₜ* G₂) :
    GalMor.mk ⟨α, e₂, f⟩ ∈ (PolyMor.full (OrbitObj G₁) (OrbitObj G₁) G₁ G₁).comp
      {GalMor.mk ⟨CategoryTheory.Equivalence.refl, e₂, f⟩} :=
  ⟨GalMor.mk ⟨α, CategoryTheory.Equivalence.refl, ContinuousMonoidHom.id G₁⟩,
    ⟨α, ⟨α, CategoryTheory.Equivalence.refl, ContinuousMonoidHom.id G₁⟩,
      ContinuousMulEquiv.refl G₁, rfl, fun _ => rfl,
      ⟨Functor.isoWhiskerLeft α.functor isoFunctorRefl.symm⟩⟩,
    _, rfl, isComp_mk_of_eq _ _ _ fun _ => rfl⟩

end Generic

/-! ### Transport along composites of classes -/

section PullClsLaws

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅ u₆ v₆

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₁' : Type u₃} [Category.{v₃} C₁'] {C₂' : Type u₄} [Category.{v₄} C₂']
  {C₁'' : Type u₅} [Category.{v₅} C₁''] {C₂'' : Type u₆} [Category.{v₆} C₂'']
  {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]

/-- **Transport along classes is functorial** (`PolyMor.pull_pull`). -/
lemma PolyMor.pullCls_trans (a : CatIsom C₁'' C₁') (a' : CatIsom C₁' C₁)
    (b : CatIsom C₂'' C₂') (b' : CatIsom C₂' C₂) (P : PolyMor C₁ C₂ G₁ G₂) :
    PolyMor.pullCls (a.trans a') (b.trans b') P =
      PolyMor.pullCls a b (PolyMor.pullCls a' b' P) := by
  obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
  obtain ⟨e', rfl⟩ := CatIsom.mk_surjective a'
  obtain ⟨k, rfl⟩ := CatIsom.mk_surjective b
  obtain ⟨k', rfl⟩ := CatIsom.mk_surjective b'
  simp only [CatIsom.trans_mk, PolyMor.pullCls_mk]
  exact (PolyMor.pull_pull e k e' k' P).symm

/-- **Transport along classes preserves and reflects inclusions** (it is the image under an
injective map, `GalMor.pull_injective`). -/
lemma PolyMor.pullCls_subset_iff (a : CatIsom C₁' C₁) (b : CatIsom C₂' C₂)
    {P Q : PolyMor C₁ C₂ G₁ G₂} :
    PolyMor.pullCls a b P ⊆ PolyMor.pullCls a b Q ↔ P ⊆ Q := by
  obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
  obtain ⟨k, rfl⟩ := CatIsom.mk_surjective b
  simp only [PolyMor.pullCls_mk]
  exact Set.image_subset_image_iff (GalMor.pull_injective e k)

end PullClsLaws

/-! ### Stability under pre-composition with automorphisms -/

section PreStable

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] {C₁' : Type u₄} [Category.{v₄} C₁']
  {G₁ G₂ G₃ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  [Group G₃] [TopologicalSpace G₃]

/-- **The transport of an isomorphism along `(α, id)` is an isomorphism** (induced by
`α ⋙ E`). -/
lemma IsIsom.pull_left (α : C₁' ≌ C₁) {x : GalMor C₁ C₂ G₁ G₂} (hx : IsIsom x) :
    IsIsom (GalMor.pull α CategoryTheory.Equivalence.refl x) := by
  obtain ⟨E, t, σ, rfl, hf, ⟨i⟩⟩ := hx
  exact ⟨α.trans E, t.pull α CategoryTheory.Equivalence.refl, σ, rfl, hf,
    ⟨Functor.isoWhiskerLeft _ (Functor.leftUnitor t.e₂.functor) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft α.functor i ≪≫ (Functor.associator _ _ _).symm⟩⟩

/-- **Stability under transport along `(α, id)` passes from `P` to `P ∘ Q`** (`IsComp.pull`). -/
lemma PolyMor.pull_left_mem_comp (α : C₁ ≌ C₁) {P : PolyMor C₁ C₂ G₁ G₂}
    {Q : PolyMor C₂ C₃ G₂ G₃}
    (hP : ∀ a ∈ P, GalMor.pull α CategoryTheory.Equivalence.refl a ∈ P)
    {c : GalMor C₁ C₃ G₁ G₃} (hc : c ∈ P.comp Q) :
    GalMor.pull α CategoryTheory.Equivalence.refl c ∈ P.comp Q := by
  obtain ⟨a, ha, b, hb, h⟩ := hc
  have h' := h.pull α CategoryTheory.Equivalence.refl CategoryTheory.Equivalence.refl
  rw [GalMor.pull_refl] at h'
  exact ⟨_, hP a ha, b, hb, h'⟩

end PreStable

variable {D : InitialThetaData.{0}}

/-- The prime `ℓ` of initial Θ-data is an odd prime. -/
local instance oddPrimeEllPsi : HodgeTheater.OddPrime D.ℓ :=
  ⟨D.prime.ℓ_prime, by have := D.prime.five_le; change 2 < D.prime.ℓ; omega⟩

/-! ### `ψ^NF_j` for the twisted identification -/

/-- The identity of `C̲_K` lies in `Aut_ϵ(D^⊚)`. -/
lemma autMorN_one_mem_autEpsPoly :
    autMorN (isOpenEmbedding_iotaCK D).injective (isOpenEmbedding_iotaCK D).isEmbedding 1 ∈
      autEpsPoly D :=
  ⟨1, by rw [QuotientGroup.mk_one]; exact (AutEps D).one_mem, rfl⟩

/-- **The identification `E' ⋙ (conj γ)⁻¹_* : ‡D^⊚ ≌ D^⊚`** for `γ ∈ N(π₁(C̲_K))` (an automorphism
of `C̲_K`, `AutCK`). It plays the role of the choice of `δ` with label `χ(γ)` (IUT I, Example 5.4
(iii)). -/
def twistE {X : Type} [Category.{0} X] (E' : X ≌ dCircModel D) (γ : normCK D) :
    X ≌ dCircModel D :=
  E'.trans (OrbitObj.equivOfIso
    (conjCont (isOpenEmbedding_iotaCK D).injective (isOpenEmbedding_iotaCK D).isEmbedding γ).symm)

namespace HT

/-- **For the twisted identification, every class of `D`-isomorphisms lies over `‡φ^NF_j`.**
Let `f`, `E'` be identifications with the models for which `A.phiNF` is the transported model
bridge (`HT.isNF`), and `γ ∈ N(π₁(C̲_K))` with `χ(γ) = j`. Then every class
`b : ‡D_j|_{V^non} ≅ D(F^⊚|δ)|_{V^non}` satisfies `LiesOverNF` for `E = twistE E' γ`.

Proof: at `v`, the transported `φ_v` is presented by `(β, E' ⋙ (conj γ)⁻¹_*, φ_v)`, which is the
transport along `(f_{j,v}, E')` of `(f_{j,v}⁻¹ ⋙ β, id, conj γ ∘ φ_v)`, and this is the composite
`α ∘ φ_v ∘ id ∘ γ` with `α ∈ Aut(D_v)` (induced by `f_{j,v}⁻¹ ⋙ β`), `id ∈ Aut_ϵ(D^⊚)` and `γ`
in the `χ`-fibre of `j`, i.e. an element of the model bridge `φ^NF_⋇` at `j`. -/
theorem liesOverNF_twist (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D)
    (f : ∀ j v, (((A.FJ j).toD).non.comp v).C ≌ Dv D v)
    (E' : A.nf.Fcirc.toDCirc.C ≌ dCircModel D)
    (hE : ∀ j v, A.phiNF j v = (phiNFStarEps D (nonzeroAbsEquiv D.ℓ j) v).pull (f j v) E')
    (γ : normCK D) (hγ : chi D (QuotientGroup.mk γ) = nonzeroAbsEquiv D.ℓ j)
    (b : (A.FJ j).non.toD.IsoClass (fCircLocNon D ι).toD) :
    A.LiesOverNF ι j (twistE E' γ) b := by
  intro v
  obtain ⟨β, hβ⟩ := CatIsom.mk_surjective (b v)
  rw [← hβ, PolyMor.pullCls_mk, hE j v]
  rintro _ ⟨_, rfl, rfl⟩
  have hι := (isOpenEmbedding_iotaCK D).injective
  have he := (isOpenEmbedding_iotaCK D).isEmbedding
  let σ : PiCK D ≃ₜ* PiCK D := conjCont hι he γ
  let α : Dv D v ≌ Dv D v := (f j v).symm.trans β
  refine ⟨GalMor.mk ⟨α, CategoryTheory.Equivalence.refl,
    (ContinuousMonoidHom.toContinuousMonoidHom σ).comp (piToCK D v)⟩, ?_, ?_⟩
  · change _ ∈ (((PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier).comp
      {phiNFDot D v}).comp (autEpsPoly D)).comp (actStar D (nonzeroAbsEquiv D.ℓ j))
    refine ⟨GalMor.mk ⟨α, CategoryTheory.Equivalence.refl, piToCK D v⟩,
      ⟨_, mk_mem_full_comp α _ _, autMorN hι he 1, autMorN_one_mem_autEpsPoly,
        isComp_mk_of_eq _ _ _ fun x => (conjFun_one hι _).symm⟩,
      autMorN hι he γ, ⟨γ, hγ, rfl⟩, isComp_mk_of_eq _ _ _ fun _ => rfl⟩
  · refine GalMor.mk_eq_mk.2 ⟨ContinuousMulEquiv.refl _, σ.symm, Twist.of_iso ?_, ⟨?_⟩, 1,
      fun x => ?_⟩
    · exact Functor.rightUnitor β.functor ≪≫ (Functor.leftUnitor β.functor).symm ≪≫
        Functor.isoWhiskerRight (f j v).unitIso β.functor ≪≫ Functor.associator _ _ _
    · exact Functor.rightUnitor _ ≪≫ Functor.isoWhiskerRight (Functor.rightUnitor E'.functor).symm _
    · change piToCK D v x = 1 * σ.symm (σ (piToCK D v x)) * 1⁻¹
      rw [ContinuousMulEquiv.symm_apply_apply]
      group

/-- **An isomorphism class `‡F_j|_{V^non} ≅ F^⊚|δ|_{V^non}` exists**: every constituent of `‡F_j`
is isomorphic to `C_v` (Definition 5.2 (i)(a)) and so is `F^⊚|_v` (`fCircLocIso`). -/
theorem nonempty_isoClass_fCircLocNon (P : FStripNon D) (ι : ∀ v : Vnon D, LocEmb D v) :
    Nonempty (P.IsoClass (fCircLocNon D ι)) :=
  ⟨fun v => FrobCat.IsoClass.mk ((Classical.choice (P.comp v).equiv_model).trans
    (fCircLocIso (ι v)).symm)⟩

/-- **`ψ^NF_j` is the full poly-isomorphism `‡F_j ⥲ F^⊚|δ`** (IUT I, Example 5.4 (iv)) for the
twisted identification `E = twistE E' γ`, `χ(γ) = j`: every class of isomorphisms lies in
`ψ^NF_j` (`liesOverNF_twist`). -/
theorem psiNF_twist_eq_univ (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D)
    (f : ∀ j v, (((A.FJ j).toD).non.comp v).C ≌ Dv D v)
    (E' : A.nf.Fcirc.toDCirc.C ≌ dCircModel D)
    (hE : ∀ j v, A.phiNF j v = (phiNFStarEps D (nonzeroAbsEquiv D.ℓ j) v).pull (f j v) E')
    (γ : normCK D) (hγ : chi D (QuotientGroup.mk γ) = nonzeroAbsEquiv D.ℓ j) :
    A.psiNF ι j (twistE E' γ) = Set.univ :=
  Set.eq_univ_of_forall fun _ => liesOverNF_twist A ι j f E' hE γ hγ _

/-- **`ψ^NF_j` is nonempty** for the twisted identification. -/
theorem psiNF_twist_nonempty (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D)
    (f : ∀ j v, (((A.FJ j).toD).non.comp v).C ≌ Dv D v)
    (E' : A.nf.Fcirc.toDCirc.C ≌ dCircModel D)
    (hE : ∀ j v, A.phiNF j v = (phiNFStarEps D (nonzeroAbsEquiv D.ℓ j) v).pull (f j v) E')
    (γ : normCK D) (hγ : chi D (QuotientGroup.mk γ) = nonzeroAbsEquiv D.ℓ j) :
    (A.psiNF ι j (twistE E' γ)).Nonempty := by
  rw [psiNF_twist_eq_univ A ι j f E' hE γ hγ]
  obtain ⟨a⟩ := nonempty_isoClass_fCircLocNon (A.FJ j).non ι
  exact ⟨a, Set.mem_univ _⟩

/-- **For every `HT` and every `j` whose label is in the image of `χ`, some `δ` makes `ψ^NF_j` the
full poly-isomorphism**, hence nonempty. -/
theorem exists_psiNF_eq_univ (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D)
    (hχ : ∃ γ : normCK D, chi D (QuotientGroup.mk γ) = nonzeroAbsEquiv D.ℓ j) :
    ∃ E : A.Dcirc.C ≌ dCircModel D, A.psiNF ι j E = Set.univ ∧ (A.psiNF ι j E).Nonempty := by
  obtain ⟨f, E', hE⟩ := A.isNF
  obtain ⟨γ, hγ⟩ := hχ
  exact ⟨twistE E' γ, psiNF_twist_eq_univ A ι j f E' hE γ hγ,
    psiNF_twist_nonempty A ι j f E' hE γ hγ⟩

/-- **The label `1`: no inputs.** For `j` with `χ`-label `1` (`γ = 1`), some `δ` makes `ψ^NF_j`
the full poly-isomorphism, hence nonempty, with no named hypotheses. -/
theorem exists_psiNF_eq_univ_one (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D)
    (hj1 : nonzeroAbsEquiv D.ℓ j = 1) :
    ∃ E : A.Dcirc.C ≌ dCircModel D, A.psiNF ι j E = Set.univ ∧ (A.psiNF ι j E).Nonempty :=
  exists_psiNF_eq_univ A ι j ⟨1, by rw [QuotientGroup.mk_one, map_one, hj1]⟩

/-- **`ψ^NF_j` is nonempty for every `HT` and every `j`** (for a suitable `δ`), from the named
inputs of `chi_surjective` (IUT I, Example 4.3 (i): `Aut(C̲_K)/Aut_ϵ(C̲_K) ≅ F_ℓ^⋇`). -/
theorem exists_psiNF_nonempty (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))
    (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D) :
    ∃ E : A.Dcirc.C ≌ dCircModel D, A.psiNF ι j E = Set.univ ∧ (A.psiNF ι j E).Nonempty := by
  obtain ⟨a, ha⟩ := chi_surjective D hEl hS hDGC hj (nonzeroAbsEquiv D.ℓ j)
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective a
  exact exists_psiNF_eq_univ A ι j ⟨γ, ha⟩

/-- **`ψ^NF_j` for the `HT` built from `D`** with label `1`, the identity identification twisted
by `γ = 1`: the full poly-isomorphism. -/
theorem ofThetaData_psiNF_eq_univ (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D)
    (hj1 : nonzeroAbsEquiv D.ℓ j = 1) :
    (ofThetaData D).psiNF ι j (twistE CategoryTheory.Equivalence.refl 1) = Set.univ :=
  psiNF_twist_eq_univ (ofThetaData D) ι j (fun _ _ => CategoryTheory.Equivalence.refl)
    CategoryTheory.Equivalence.refl (fun _ _ => (PolyMor.pull_refl _).symm) 1
    (by rw [QuotientGroup.mk_one, map_one, hj1])

/-! ### `ψ^NF_j(E)` is empty or everything -/

/-- **The model bridge `φ^NF_⋇` is stable under pre-composition with automorphisms of `D_v`**:
its elements are composites `α' ∘ φ_v ∘ ε ∘ γ` with `α'` an isomorphism, and `α' ∘ α` is again one
(`IsIsom.pull_left`, `PolyMor.pull_left_mem_comp`). -/
theorem phiNFStarEps_pull_left (v : Vnon D) (j : FlStar D.ℓ) (α : Dv D v ≌ Dv D v)
    {m : GalMor (Dv D v) (dCircModel D) (Piv D v).carrier (PiCK D)}
    (hm : m ∈ phiNFStarEps D j v) :
    GalMor.pull α CategoryTheory.Equivalence.refl m ∈ phiNFStarEps D j v := by
  have hm' : m ∈ (((PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier).comp
      {phiNFDot D v}).comp (autEpsPoly D)).comp (actStar D j) := hm
  have h1 : ∀ a ∈ PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier,
      GalMor.pull α CategoryTheory.Equivalence.refl a ∈
        PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier :=
    fun _ ha => IsIsom.pull_left α ha
  have h2 : ∀ a ∈ (PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier).comp
      {phiNFDot D v}, GalMor.pull α CategoryTheory.Equivalence.refl a ∈
        (PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier).comp
          {phiNFDot D v} :=
    fun _ ha => PolyMor.pull_left_mem_comp α h1 ha
  have h3 : ∀ a ∈ ((PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier).comp
      {phiNFDot D v}).comp (autEpsPoly D), GalMor.pull α CategoryTheory.Equivalence.refl a ∈
        ((PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier).comp
          {phiNFDot D v}).comp (autEpsPoly D) :=
    fun _ ha => PolyMor.pull_left_mem_comp α h2 ha
  exact PolyMor.pull_left_mem_comp α h3 hm'

/-- **`‡φ^NF_j` is stable under pre-composition with automorphisms of `‡D_{j,v}`** (from
`HT.isNF` and `phiNFStarEps_pull_left`). -/
theorem phiNF_pullCls_left_subset (A : HT D) (j : JStar D) (v : Vnon D)
    (c : CatIsom (((A.FJ j).toD).non.comp v).C (((A.FJ j).toD).non.comp v).C) :
    PolyMor.pullCls c (CatIsom.refl _) (A.phiNF j v) ⊆ A.phiNF j v := by
  obtain ⟨f, E', hE⟩ := A.isNF
  obtain ⟨κ, rfl⟩ := CatIsom.mk_surjective c
  rw [CatIsom.refl, PolyMor.pullCls_mk, hE j v]
  rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  refine ⟨GalMor.pull ((f j v).symm.trans (κ.trans (f j v))) CategoryTheory.Equivalence.refl m,
    phiNFStarEps_pull_left v _ _ hm, ?_⟩
  have i₁ : ((f j v).trans ((f j v).symm.trans (κ.trans (f j v)))).functor ≅
      (κ.trans (f j v)).functor :=
    (Functor.associator (f j v).functor (f j v).inverse (κ.trans (f j v)).functor).symm ≪≫
      Functor.isoWhiskerRight (f j v).unitIso.symm _ ≪≫ Functor.leftUnitor _
  have i₂ : (E'.trans CategoryTheory.Equivalence.refl).functor ≅
      (CategoryTheory.Equivalence.refl.trans E').functor :=
    Functor.rightUnitor E'.functor ≪≫ (Functor.leftUnitor E'.functor).symm
  rw [GalMor.pull_pull, GalMor.pull_pull]
  exact GalMor.pull_congr i₁ i₂ m

/-- **If one class of `D`-isomorphisms lies over `‡φ^NF_j`, all do** (for the same `E`): two
classes differ by an automorphism of `‡D_j` (`phiNF_pullCls_left_subset`). -/
theorem liesOverNF_of_liesOverNF (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D)
    (E : A.Dcirc.C ≌ dCircModel D) {b : (A.FJ j).non.toD.IsoClass (fCircLocNon D ι).toD}
    (hb : A.LiesOverNF ι j E b) (b' : (A.FJ j).non.toD.IsoClass (fCircLocNon D ι).toD) :
    A.LiesOverNF ι j E b' := by
  intro v
  have key : b' v = ((b' v).trans (b v).symm).trans (b v) := by
    rw [CatIsom.trans_assoc, CatIsom.symm_trans, CatIsom.trans_refl]
  have e1 : PolyMor.pullCls (b' v) (CatIsom.mk E) {phiNFDot D v} =
      PolyMor.pullCls ((b' v).trans (b v).symm) (CatIsom.refl _)
        (PolyMor.pullCls (b v) (CatIsom.mk E) {phiNFDot D v}) := by
    rw [← PolyMor.pullCls_trans, ← key, CatIsom.refl_trans]
  exact Set.Subset.trans (Eq.subset e1) (Set.Subset.trans
    ((PolyMor.pullCls_subset_iff _ _).2 (hb v)) (A.phiNF_pullCls_left_subset j v _))

/-- **`ψ^NF_j(E)` is either empty or the full poly-isomorphism** `‡F_j ⥲ F^⊚|δ`, for every `E`
(`liesOverNF_of_liesOverNF`). So the condition "lies over `φ^NF_j`" constrains only `E`. -/
theorem psiNF_eq_empty_or_univ (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D)
    (E : A.Dcirc.C ≌ dCircModel D) : A.psiNF ι j E = ∅ ∨ A.psiNF ι j E = Set.univ := by
  by_cases h : (A.psiNF ι j E).Nonempty
  · obtain ⟨a, ha⟩ := h
    exact Or.inr (Set.eq_univ_of_forall fun _ => liesOverNF_of_liesOverNF A ι j E ha _)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 h)

/-! ### Compatibility of isomorphisms of `HT`s with `ψ^NF` -/

variable {h : ∀ v : Vnon D, ResInputs D v}

/-- **Isomorphisms of `HT`s transport the condition "lies over `φ^NF`"** (`D`-level): for
`x : A.Iso h B`, a representative `e` of the induced class `†D^⊚ ≅ ‡D^⊚` and `E : ‡D^⊚ ≌ D^⊚`,
a class `b` lies over `‡φ^NF_j` (for `E`) iff its pre-composite with the class `†D_j ≅ ‡D_j`
induced by `x` lies over `†φ^NF_j` (for `e ⋙ E`). From `x.compat_NF`. -/
theorem liesOverNF_iso {A B : HT D} (x : A.Iso h B) (ι : ∀ v : Vnon D, LocEmb D v)
    (j : JStar D) (E : B.Dcirc.C ≌ dCircModel D) (e : A.Dcirc.C ≌ B.Dcirc.C)
    (he : CatIsom.mk e = x.nf.Fcirc.toD)
    (b : (B.FJ j).non.toD.IsoClass (fCircLocNon D ι).toD) :
    A.LiesOverNF ι j (e.trans E)
        (fun v => ((FStrip.isoClassToD (x.FJ j)).1 v).trans (b v)) ↔
      B.LiesOverNF ι j E b := by
  refine forall_congr' fun v => ?_
  dsimp only
  rw [x.compat_NF j v, ← he]
  exact (congrArg (· ⊆ (B.phiNF j v).pullCls ((FStrip.isoClassToD (x.FJ j)).1 v) (CatIsom.mk e))
    (PolyMor.pullCls_trans ((FStrip.isoClassToD (x.FJ j)).1 v) (b v) (CatIsom.mk e)
      (CatIsom.mk E) {phiNFDot D v})).to_iff.trans (PolyMor.pullCls_subset_iff _ _)

/-- **Isomorphisms of `HT`s are compatible with `ψ^NF`** (IUT I, Definition 5.5 (i),
Corollary 5.6 (ii)): pre-composition with the class `†F_j ≅ ‡F_j` of `x` maps `ψ^NF_j` of `B` (for
`E`) to `ψ^NF_j` of `A` (for `e ⋙ E`), and back. From `liesOverNF_iso`. -/
theorem Iso.mem_psiNF_iff {A B : HT D} (x : A.Iso h B) (ι : ∀ v : Vnon D, LocEmb D v)
    (j : JStar D) (E : B.Dcirc.C ≌ dCircModel D) (e : A.Dcirc.C ≌ B.Dcirc.C)
    (he : CatIsom.mk e = x.nf.Fcirc.toD) (a : (B.FJ j).non.IsoClass (fCircLocNon D ι)) :
    (fun v => ((x.FJ j).1 v).trans (a v) : (A.FJ j).non.IsoClass (fCircLocNon D ι)) ∈
        A.psiNF ι j (e.trans E) ↔ a ∈ B.psiNF ι j E := by
  have hD : FStripNon.isoClassToD
      (fun v => ((x.FJ j).1 v).trans (a v) : (A.FJ j).non.IsoClass (fCircLocNon D ι)) =
      fun v => ((FStrip.isoClassToD (x.FJ j)).1 v).trans (FStripNon.isoClassToD a v) :=
    funext fun v => FrobCat.IsoClass.toD_trans _ _
  change A.LiesOverNF ι j (e.trans E) (FStripNon.isoClassToD _) ↔
    B.LiesOverNF ι j E (FStripNon.isoClassToD a)
  rw [hD]
  exact liesOverNF_iso x ι j E e he _

/-- **Pre-composition with `x.FJ j` is a bijection `ψ^NF_j(B, E) → ψ^NF_j(A, e ⋙ E)`.** -/
theorem Iso.psiNF_bijOn {A B : HT D} (x : A.Iso h B) (ι : ∀ v : Vnon D, LocEmb D v)
    (j : JStar D) (E : B.Dcirc.C ≌ dCircModel D) (e : A.Dcirc.C ≌ B.Dcirc.C)
    (he : CatIsom.mk e = x.nf.Fcirc.toD) :
    Set.BijOn (fun a v => ((x.FJ j).1 v).trans (a v) :
        (B.FJ j).non.IsoClass (fCircLocNon D ι) → (A.FJ j).non.IsoClass (fCircLocNon D ι))
      (B.psiNF ι j E) (A.psiNF ι j (e.trans E)) := by
  refine ⟨fun a ha => (x.mem_psiNF_iff ι j E e he a).2 ha, fun a _ a' _ haa' => ?_,
    fun c hc => ?_⟩
  · funext v
    have := congrArg (fun g => ((x.FJ j).1 v).symm.trans (g v)) haa'
    simpa only [← FrobCat.IsoClass.trans_assoc, FrobCat.IsoClass.symm_trans,
      FrobCat.IsoClass.refl_trans] using this
  · let a : (B.FJ j).non.IsoClass (fCircLocNon D ι) := fun v => ((x.FJ j).1 v).symm.trans (c v)
    have hca : (fun v => ((x.FJ j).1 v).trans (a v) : (A.FJ j).non.IsoClass (fCircLocNon D ι)) =
        c := funext fun v => by
      simp only [a, ← FrobCat.IsoClass.trans_assoc, FrobCat.IsoClass.trans_symm,
        FrobCat.IsoClass.refl_trans]
    refine ⟨a, (x.mem_psiNF_iff ι j E e he a).1 ?_, hca⟩
    rw [hca]
    exact hc

end HT

end Iut.Multiradial.Theater
