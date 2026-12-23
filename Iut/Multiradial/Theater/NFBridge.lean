/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.HodgeTheater.DStar
import Iut.Multiradial.PrimeStrip.ModelAutRigid
import Iut.Multiradial.PrimeStrip.Transport
import Iut.Multiradial.Theater.Global

/-!
# The global part of an NF-bridge: `‡F^⊚ ⇢ ‡F^⊛` (MR30 Phase I, WP-H2b)

IUT I, Example 5.1 (i)–(iii) and Definition 5.5 (i) (b), (c) (`references/iut1.txt`,
l.7417–7560, l.9268–9310). An NF-bridge `(‡F_J →ψ^NF ‡F^⊚ ⇢ ‡F^⊛)` contains:

* (b) categories `‡F^⊚`, `‡F^⊛` equivalent to `†F^⊚`, `†F^⊛` of Example 5.1 (iii), with their
  Frobenioid structures and base categories `‡D^⊚`, `‡D^⊛`;
* (c) the arrow `⇢`: a morphism `‡D^⊚ → ‡D^⊛` abstractly equivalent to the natural morphism
  `†D^⊚ → †D^⊛` of Example 5.1 (i), together with an isomorphism `‡F^⊚ ≅ ‡F^⊛|‡D^⊚`.

This file builds these from initial Θ-data `D` and records them at object level.

## Contents

* **`fStarFrob D`**: `F^⊛` of Example 5.1 (ii), as a Frobenioid with base
  (`PrimeStrip.FrobCat`). It is the model Frobenioid `globalFrobenioidStar D`
  (`HodgeTheater/DStar.lean`) over `†D^⊛ = B(π₁(C_{F_mod}))⁰`.
* **`fCircFrob D`**: `F^⊚ = F^⊛|D^⊚` of Example 5.1 (iii). It is the model Frobenioid of the
  monoids of `F^⊛` pulled back along the natural morphism `dCircToStar D : †D^⊚ → †D^⊛`
  (`Frobenioid/OrbitMap.lean`: `DivMonoid.comap`). **`restrictStar D : F^⊚ ⥤ F^⊛`** is the
  change-of-base functor (`Model.comapFunctor`) over `dCircToStar D`.
* **`FCircCat D`**, **`FStarCat D`**: a `‡F^⊚` (resp. `‡F^⊛`) is a Frobenioid with base that is
  isomorphic (`FrobCat.Iso`) to `fCircFrob D` (resp. `fStarFrob D`), as in Definition 5.5 (i) (b).
  `FCircCat.toDCirc`: its base category `‡D^⊚` is a `D^⊚` (`DCircCat`).
* **`NFArrow`**: the arrow `⇢` of Definition 5.5 (i) (c): a functor `‡D^⊚ ⥤ ‡D^⊛` and a functor
  `‡F^⊚ ⥤ ‡F^⊛`. The defining condition says that, through some identifications with the models,
  they are the natural morphism `dCircToStar D` and the restriction functor `restrictStar D`. So
  the isomorphism `‡F^⊚ ≅ ‡F^⊛|‡D^⊚` is encoded through the models: the functor `‡F^⊚ ⥤ ‡F^⊛`
  corresponds to the functor `F^⊛|D^⊚ ⥤ F^⊛` that defines the restriction.
* **`NFGlobal D`**: the global part `‡F^⊚ ⇢ ‡F^⊛` of an NF-bridge; `NFGlobal.ofThetaData D`
  consists of the models.
* **`NFGlobal.Iso`**: isomorphism classes (IUT I, §0) of the Frobenioids `‡F^⊚`, `‡F^⊛`,
  compatible with the arrows on the base categories (`ArrowCompat`).
* **`NFGlobal.nonempty_iso`**: any two `NFGlobal`s are isomorphic (no hypotheses).
* **`NFGlobal.Iso.toD_bijective`**: the map from isomorphisms of `NFGlobal`s to compatible pairs
  of isomorphisms of the base categories `‡D^⊚`, `‡D^⊛` is bijective, from `Cor53i D`.
  `Cor53i D` is IUT I, Corollary 5.3 (i) for the models (`AutRigid`, `AutLift` of `fCircFrob D`
  and `fStarFrob D`). It is an IUT-internal claim and is **not** proved here (named debt;
  `Plans/MR30Phase1.md` §3.2).

## Deviations and what is not done

* The compatibility of an isomorphism with the arrows `⇢` is required on the base categories
  only (`ArrowCompat`), not on the functors `‡F^⊚ ⥤ ‡F^⊛`. The Frobenioid-level compatibility is
  not part of `NFGlobal.Iso`.
* Corollary 5.3 (i) itself (`Cor53i`) is not proved. IUT I proves it from the
  category-theoreticity of the Kummer isomorphism `M^⊛(†D^⊚) ≅ †M^⊛` of Example 5.1 (v)
  ([AbsTopIII], Theorem 1.9). That isomorphism is not formalised.
* The lift `ψ^NF : ‡F_J → ‡F^⊚` of the `D-NF`-bridge (Definition 5.5 (i) (d)) is not here. Its
  target is defined through the localisations `‡F^⊚|δ` at the `δ`-valuations (Example 5.4 (iv)),
  and these need the decomposition groups and the local Frobenioids of `F^⊚`.
* The determination of the `‡D^⊛`-isomorphism by the `‡D^⊚`-isomorphism (Example 5.1 (i): `D^⊛`
  is constructed functorially from `D^⊚`) is not proved. So `toD_bijective` has compatible pairs as
  its target, not isomorphisms of `‡D^⊚` alone (Corollary 5.6 (ii) needs the latter).
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory Iut.HodgeTheater Iut.Frobenioid PrimeStrip

variable (D : InitialThetaData.{0})

/-! ### The models `F^⊛`, `F^⊚ = F^⊛|D^⊚` -/

/-- The natural morphism `†D^⊚ → †D^⊛` preserves FSM-morphisms (on `B(Π)⁰` these are the
isomorphisms). -/
lemma dCircToStar_isFSM {A B : dCircModel D} (f : A ⟶ B) (hf : IsFSM f) :
    IsFSM ((dCircToStar D).map f) :=
  isFSM_map_of_orbit _ f hf

/-- **`F^⊛` as a Frobenioid with base** (IUT I, Example 5.1 (ii)): the model Frobenioid
`globalFrobenioidStar D` over `†D^⊛ = B(π₁(C_{F_mod}))⁰`. -/
abbrev fStarFrob : FrobCat := modelFrob (phiStar D) (bStar D) (divStar D)

/-- The divisor monoid of `F^⊚`: `Φ^⊛` pulled back to `†D^⊚` along `†D^⊚ → †D^⊛`. -/
abbrev phiCirc : DivMonoid.{0} (dCircModel D) :=
  (phiStar D).comap (dCircToStar D) (dCircToStar_isFSM D)

/-- The rational functions of `F^⊚`: those of `F^⊛` pulled back to `†D^⊚`. -/
abbrev bCirc : GrpOn.{0} (dCircModel D) :=
  (bStar D).comap (dCircToStar D) (dCircToStar_isFSM D)

/-- `Div_B` of `F^⊚`. -/
abbrev divCirc : DivHom (bCirc D) (phiCirc D).toGrpOn :=
  (divStar D).comap (dCircToStar D) (dCircToStar_isFSM D)

/-- **`F^⊚ = F^⊛|D^⊚` as a Frobenioid with base** (IUT I, Example 5.1 (iii)): the model
Frobenioid of the monoids of `F^⊛` pulled back to `†D^⊚ = B(π₁(C̲_K))⁰` along the natural
morphism `†D^⊚ → †D^⊛`. -/
abbrev fCircFrob : FrobCat := modelFrob (phiCirc D) (bCirc D) (divCirc D)

/-- **The restriction functor `F^⊛|D^⊚ ⥤ F^⊛`** over `†D^⊚ → †D^⊛` (`Model.comapFunctor`):
`(A, α) ↦ (dCircToStar A, α)`. -/
def restrictStar : (fCircFrob D).C ⥤ (fStarFrob D).C :=
  Model.comapFunctor (Φ := phiStar D) (B := bStar D) (divB := divStar D) (dCircToStar D)
    (dCircToStar_isFSM D)

/-! ### Abstract `F^⊚`, `F^⊛` and the arrow `⇢` -/

/-- **A `‡F^⊛`** (IUT I, Definition 5.5 (i) (b)): a Frobenioid with base isomorphic to `F^⊛`
of Example 5.1. -/
structure FStarCat : Type 1 where
  /-- The Frobenioid `‡F^⊛`, with its base category `‡D^⊛`. -/
  X : FrobCat
  /-- It is isomorphic to `F^⊛`. -/
  iso_model : Nonempty (X.Iso (fStarFrob D))

/-- **A `‡F^⊚`** (IUT I, Definition 5.5 (i) (b)): a Frobenioid with base isomorphic to
`F^⊚ = F^⊛|D^⊚` of Example 5.1. -/
structure FCircCat : Type 1 where
  /-- The Frobenioid `‡F^⊚`, with its base category `‡D^⊚`. -/
  X : FrobCat
  /-- It is isomorphic to `F^⊚`. -/
  iso_model : Nonempty (X.Iso (fCircFrob D))

variable {D}

/-- **The base category `‡D^⊚` of a `‡F^⊚`**, a `D^⊚` (equivalent to `B(C̲_K)⁰`). -/
def FCircCat.toDCirc (A : FCircCat D) : DCircCat D :=
  ⟨A.X.D, A.iso_model.map fun m => m.D⟩

@[simp] lemma FCircCat.toDCirc_C (A : FCircCat D) : A.toDCirc.C = A.X.D := rfl

/-- **The arrow `‡F^⊚ ⇢ ‡F^⊛`** (IUT I, Definition 5.5 (i) (c)): a functor `‡D^⊚ ⥤ ‡D^⊛` and a
functor `‡F^⊚ ⥤ ‡F^⊛` which, through some isomorphisms with the models, are the natural morphism
`†D^⊚ → †D^⊛` and the restriction functor `F^⊛|D^⊚ ⥤ F^⊛` (see the module docstring). -/
structure NFArrow (Fc : FCircCat D) (Fs : FStarCat D) where
  /-- The morphism `‡D^⊚ → ‡D^⊛`. -/
  base : Fc.X.D ⥤ Fs.X.D
  /-- The functor `‡F^⊚ ⥤ ‡F^⊛` (the isomorphism `‡F^⊚ ≅ ‡F^⊛|‡D^⊚`). -/
  res : Fc.X.C ⥤ Fs.X.C
  /-- The defining condition: `base` and `res` are the models up to isomorphism. -/
  isArrow : ∃ (a : Fc.X.Iso (fCircFrob D)) (b : Fs.X.Iso (fStarFrob D)),
    Nonempty (base ⋙ b.D.functor ≅ a.D.functor ⋙ dCircToStar D) ∧
      Nonempty (res ⋙ b.C.functor ≅ a.C.functor ⋙ restrictStar D)

variable (D) in
/-- **The global part `‡F^⊚ ⇢ ‡F^⊛` of an NF-bridge** (IUT I, Definition 5.5 (i) (b), (c)). -/
structure NFGlobal : Type 1 where
  /-- `‡F^⊚`. -/
  Fcirc : FCircCat D
  /-- `‡F^⊛`. -/
  Fstar : FStarCat D
  /-- The arrow `⇢`. -/
  arrow : NFArrow Fcirc Fstar

/-- The unitors as a commutative square with identities on both sides. -/
def sqRefl {C₁ C₂ : Type} [Category.{0} C₁] [Category.{0} C₂] (F : C₁ ⥤ C₂) :
    F ⋙ 𝟭 C₂ ≅ 𝟭 C₁ ⋙ F :=
  Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm

variable (D) in
/-- **The global part of the NF-bridge built from `D`**: `F^⊚ = F^⊛|D^⊚`, `F^⊛`, the natural
morphism `†D^⊚ → †D^⊛` and the restriction functor. -/
def NFGlobal.ofThetaData : NFGlobal D where
  Fcirc := ⟨fCircFrob D, ⟨FrobCat.Iso.refl _⟩⟩
  Fstar := ⟨fStarFrob D, ⟨FrobCat.Iso.refl _⟩⟩
  arrow :=
    { base := dCircToStar D
      res := restrictStar D
      isArrow := ⟨FrobCat.Iso.refl _, FrobCat.Iso.refl _, ⟨sqRefl _⟩, ⟨sqRefl _⟩⟩ }

/-! ### Isomorphisms -/

section Compat

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ u₅ v₅ u₆ v₆

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₁' : Type u₃} [Category.{v₃} C₁'] {C₂' : Type u₄} [Category.{v₄} C₂']

/-- **Compatibility of isomorphisms (IUT I, §0) with two functors** `ι : C₁ ⥤ C₂`,
`ι' : C₁' ⥤ C₂'`: some representatives `e₁`, `e₂` of the classes `a`, `b` satisfy
`ι ⋙ e₂ ≅ e₁ ⋙ ι'`. -/
def ArrowCompat (ι : C₁ ⥤ C₂) (ι' : C₁' ⥤ C₂') (a : CatIsom C₁ C₁') (b : CatIsom C₂ C₂') :
    Prop :=
  ∃ (e₁ : C₁ ≌ C₁') (e₂ : C₂ ≌ C₂'), CatIsom.mk e₁ = a ∧ CatIsom.mk e₂ = b ∧
    Nonempty (ι ⋙ e₂.functor ≅ e₁.functor ⋙ ι')

variable {M₁ : Type u₅} [Category.{v₅} M₁] {M₂ : Type u₆} [Category.{v₆} M₂]

/-- **Two squares over the same model give a square between the two functors**: from
`ι ⋙ e₂ ≅ e₁ ⋙ G` and `ι' ⋙ e₂' ≅ e₁' ⋙ G`, `ι ⋙ (e₂ ⋙ e₂'⁻¹) ≅ (e₁ ⋙ e₁'⁻¹) ⋙ ι'`. -/
def sqOfModel (ι : C₁ ⥤ C₂) (ι' : C₁' ⥤ C₂') (G : M₁ ⥤ M₂) (e₁ : C₁ ≌ M₁) (e₂ : C₂ ≌ M₂)
    (e₁' : C₁' ≌ M₁) (e₂' : C₂' ≌ M₂) (h : ι ⋙ e₂.functor ≅ e₁.functor ⋙ G)
    (h' : ι' ⋙ e₂'.functor ≅ e₁'.functor ⋙ G) :
    ι ⋙ (e₂.trans e₂'.symm).functor ≅ (e₁.trans e₁'.symm).functor ⋙ ι' :=
  CatCommSq.iso ι (e₁.functor ⋙ e₁'.inverse) (e₂.functor ⋙ e₂'.inverse) ι'
    (self := CatCommSq.vComp' (⟨h⟩ : CatCommSq ι e₁.functor e₂.functor G)
      (CatCommSq.vInv ι' e₁' e₂' G ⟨h'⟩))

end Compat

/-- **An isomorphism of global parts of NF-bridges** (IUT I, Definition 5.5 (i), with classes of
IUT I, §0): isomorphism classes `‡F^⊚ ≅ ‡F^⊚'`, `‡F^⊛ ≅ ‡F^⊛'` of Frobenioids, compatible with the
arrows `⇢` on the base categories (see the module docstring). -/
@[ext]
structure NFGlobal.Iso (A B : NFGlobal D) where
  /-- `‡F^⊚ ≅ ‡F^⊚'`. -/
  Fcirc : FrobCat.IsoClass A.Fcirc.X B.Fcirc.X
  /-- `‡F^⊛ ≅ ‡F^⊛'`. -/
  Fstar : FrobCat.IsoClass A.Fstar.X B.Fstar.X
  /-- Compatibility with the arrows `‡D^⊚ → ‡D^⊛`. -/
  compat : ArrowCompat A.arrow.base B.arrow.base Fcirc.toD Fstar.toD

/-- **Any two global parts of NF-bridges are isomorphic**: compose the identifications with the
models given by the defining conditions of the arrows. -/
theorem NFGlobal.nonempty_iso (A B : NFGlobal D) : Nonempty (A.Iso B) := by
  obtain ⟨a, b, ⟨h⟩, -⟩ := A.arrow.isArrow
  obtain ⟨a', b', ⟨h'⟩, -⟩ := B.arrow.isArrow
  exact ⟨⟨FrobCat.IsoClass.mk (a.trans a'.symm), FrobCat.IsoClass.mk (b.trans b'.symm),
    ⟨a.D.trans a'.D.symm, b.D.trans b'.D.symm, rfl, rfl,
      ⟨sqOfModel _ _ _ a.D b.D a'.D b'.D h h'⟩⟩⟩⟩

/-- **The induced isomorphisms of the base categories** `‡D^⊚ ≅ ‡D^⊚'`, `‡D^⊛ ≅ ‡D^⊛'`,
compatible with the arrows. -/
def NFGlobal.Iso.toD {A B : NFGlobal D} (x : A.Iso B) :
    {p : CatIsom A.Fcirc.X.D B.Fcirc.X.D × CatIsom A.Fstar.X.D B.Fstar.X.D //
      ArrowCompat A.arrow.base B.arrow.base p.1 p.2} :=
  ⟨(x.Fcirc.toD, x.Fstar.toD), x.compat⟩

variable (D) in
/-- **Named debt (IUT-internal): IUT I, Corollary 5.3 (i) for the models `F^⊚`, `F^⊛`.** The
natural maps `Isom(F^⊚, F^⊚) → Isom(D^⊚, D^⊚)` and `Isom(F^⊛, F^⊛) → Isom(D^⊛, D^⊛)` are
bijective, stated as rigidity (`AutRigid`, injectivity) and lifting (`AutLift`, surjectivity) of
`fCircFrob D` and `fStarFrob D`. IUT I proves it from Example 5.1 (v) ([AbsTopIII], Theorem 1.9);
not proved here. -/
def Cor53i : Prop :=
  (fCircFrob D).AutRigid ∧ (fCircFrob D).AutLift ∧ (fStarFrob D).AutRigid ∧
    (fStarFrob D).AutLift

/-- `F ↦ D` is bijective on isomorphism classes between two Frobenioids isomorphic to a model
with `AutRigid` and `AutLift`. -/
theorem FrobCat.IsoClass.toD_bijective_of_model {X Y M : FrobCat} (a : X.Iso M) (b : Y.Iso M)
    (hrig : M.AutRigid) (hlift : M.AutLift) :
    Function.Bijective (FrobCat.IsoClass.toD : FrobCat.IsoClass X Y → CatIsom X.D Y.D) :=
  ⟨FrobCat.IsoClass.toD_injective (FrobCat.autRigid_of_iso a hrig),
    FrobCat.IsoClass.toD_surjective (FrobCat.autLift_of_iso a hlift) (a.trans b.symm)⟩

/-- **IUT I, Corollary 5.3 (i), for the global parts of NF-bridges**: the map from isomorphisms
`(‡F^⊚ ⇢ ‡F^⊛) ≅ (‡F^⊚' ⇢ ‡F^⊛')` to compatible pairs of isomorphisms `‡D^⊚ ≅ ‡D^⊚'`,
`‡D^⊛ ≅ ‡D^⊛'` is bijective, from `Cor53i D` (Corollary 5.3 (i) for the models). -/
theorem NFGlobal.Iso.toD_bijective (h : Cor53i D) (A B : NFGlobal D) :
    Function.Bijective (NFGlobal.Iso.toD : A.Iso B → _) := by
  obtain ⟨a⟩ := A.Fcirc.iso_model
  obtain ⟨a'⟩ := B.Fcirc.iso_model
  obtain ⟨b⟩ := A.Fstar.iso_model
  obtain ⟨b'⟩ := B.Fstar.iso_model
  have hc := FrobCat.IsoClass.toD_bijective_of_model a a' h.1 h.2.1
  have hs := FrobCat.IsoClass.toD_bijective_of_model b b' h.2.2.1 h.2.2.2
  constructor
  · rintro ⟨x₁, x₂, _⟩ ⟨y₁, y₂, _⟩ hxy
    simp only [NFGlobal.Iso.toD, Subtype.mk.injEq, Prod.mk.injEq] at hxy
    exact NFGlobal.Iso.ext (hc.1 hxy.1) (hs.1 hxy.2)
  · rintro ⟨⟨p₁, p₂⟩, hp⟩
    obtain ⟨x₁, rfl⟩ := hc.2 p₁
    obtain ⟨x₂, rfl⟩ := hs.2 p₂
    exact ⟨⟨x₁, x₂, hp⟩, rfl⟩

end Iut.Multiradial.Theater
