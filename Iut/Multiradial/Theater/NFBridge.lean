/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.HodgeTheater.DStarCKu
import Iut.HodgeTheater.DStarCmodAut
import Iut.HodgeTheater.TempSlotModel
import Iut.Multiradial.PrimeStrip.GalModelLift
import Iut.Multiradial.PrimeStrip.GalModelRigid
import Iut.Multiradial.PrimeStrip.ModelAutRigid
import Iut.Multiradial.PrimeStrip.Transport
import Iut.Multiradial.Theater.Global
import Iut.Multiradial.Theater.MapRigid
import Iut.Multiradial.Theater.Semilinear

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
* **`circToStar D`**: the natural morphism `†D^⊚ → †D^⊛` of Example 5.1 (i), induced by the open
  embedding `π₁(C̲_K) ↪ π₁(C_K) ↪ π₁(C_{F_mod})` (`piCKuCmod`).
* **`fCircFrob D`**: `F^⊚ = F^⊛|D^⊚` of Example 5.1 (iii). It is the model Frobenioid of the
  monoids of `F^⊛` pulled back along `circToStar D`
  (`Frobenioid/OrbitMap.lean`: `DivMonoid.comap`). **`restrictStar D : F^⊚ ⥤ F^⊛`** is the
  change-of-base functor (`Model.comapFunctor`) over `circToStar D`.
* **`FCircCat D`**, **`FStarCat D`**: a `‡F^⊚` (resp. `‡F^⊛`) is a Frobenioid with base that is
  isomorphic (`FrobCat.Iso`) to `fCircFrob D` (resp. `fStarFrob D`), as in Definition 5.5 (i) (b).
  `FCircCat.toDCirc`: its base category `‡D^⊚` is a `D^⊚` (`DCircCat`).
* **`NFArrow`**: the arrow `⇢` of Definition 5.5 (i) (c): a functor `‡D^⊚ ⥤ ‡D^⊛` and a functor
  `‡F^⊚ ⥤ ‡F^⊛`. The defining condition says that, through some identifications with the models,
  they are the natural morphism `circToStar D` and the restriction functor `restrictStar D`. So
  the isomorphism `‡F^⊚ ≅ ‡F^⊛|‡D^⊚` is encoded through the models: the functor `‡F^⊚ ⥤ ‡F^⊛`
  corresponds to the functor `F^⊛|D^⊚ ⥤ F^⊛` that defines the restriction.
* **`NFGlobal D`**: the global part `‡F^⊚ ⇢ ‡F^⊛` of an NF-bridge; `NFGlobal.ofThetaData D`
  consists of the models.
* **`NFGlobal.Iso`**: isomorphism classes (IUT I, §0) of the Frobenioids `‡F^⊚`, `‡F^⊛`,
  compatible with the arrows on the base categories (`ArrowCompat`).
* **`NFGlobal.nonempty_iso`**: any two `NFGlobal`s are isomorphic (no hypotheses).
* **`NFGlobal.Iso.toD_bijective`**: the map from isomorphisms of `NFGlobal`s to compatible pairs
  of isomorphisms of the base categories `‡D^⊚`, `‡D^⊛` is bijective, from named classical inputs.
  `Cor53i D` is IUT I, Corollary 5.3 (i) for the models (`AutRigid`, `AutLift` of `fCircFrob D`
  and `fStarFrob D`). **The rigidity half is proved** (WP-H2c: `fStarFrob_autRigid`,
  `fCircFrob_autRigid`, from `PrimeStrip/GalModelRigid.lean`, no named hypotheses). The lifting
  half for `F^⊚` is proved from the named classical inputs of `piCKu_aut_eq_conj`
  (`fCircFrob_autLift`, `PrimeStrip/GalModelLift.lean`). The lifting half for `F^⊛`
  (`fStarFrob_autLift`) is proved from `hEl`, `hDGC`, `hj` and the named absolute anabelian input
  `CmodSemiAbsConj` (`HodgeTheater/DStarCmodAut.lean`: automorphisms of `π₁(C_{F_mod})` are
  inner). So `Cor53i D` is proved from named classical inputs (`cor53i_of_cmod`).
* **`NFGlobal.exists_starIso`**, **`NFGlobal.starIso_unique`**: every isomorphism `‡D^⊚ ≅ ‡D^⊚'`
  has a unique compatible extension `‡D^⊛ ≅ ‡D^⊛'` (Example 5.1 (i): `D^⊛` is constructed
  functorially from `D^⊚`). Existence: automorphisms of `π₁(C̲_K)` are conjugations in
  `π₁(C_{F_mod})` (`piCKu_aut_eq_conj`, inputs `hEl`, `hS`, `hDGC`, `hj`). Uniqueness, with no
  inputs: rigidity of `mapFunctor` (`conj_of_mapFunctor_iso`, `Theater/MapRigid.lean`) and the
  slimness of `π₁(C_{F_mod})`.
* **`NFGlobal.Iso.toDcirc_bijective`**: hence `Isom(‡F^⊚ ⇢ ‡F^⊛, ‡F^⊚' ⇢ ‡F^⊛') → Isom(‡D^⊚, ‡D^⊚')`
  is bijective, from `CmodSemiAbsConj D` and `hEl`, `hS`, `hDGC`, `hj`.

## Deviations and what is not done

* The compatibility of an isomorphism with the arrows `⇢` is required on the base categories
  only (`ArrowCompat`), not on the functors `‡F^⊚ ⥤ ‡F^⊛`. The Frobenioid-level compatibility is
  not part of `NFGlobal.Iso`.
* Corollary 5.3 (i) for the models is not proved by IUT I's proof. IUT I proves it from the
  category-theoreticity of the Kummer isomorphism `M^⊛(†D^⊚) ≅ †M^⊛` of Example 5.1 (v)
  ([AbsTopIII], Theorem 1.9). That isomorphism is not formalised. The rigidity proof here is a
  direct Kummer argument in `F̄^×` (`Frobenioid/NFKummerRigid.lean`, no named hypotheses); the
  lifting proof transports the model along conjugations (`fCircFrob_autLift`) and, for `F^⊛`,
  uses that `Aut(π₁(C_{F_mod}))` is inner (`piCmod_aut_inner`), which rests on the named input
  `CmodSemiAbsConj` (a consequence of [AbsTopIII] Thm. 1.9 functoriality for `C_{F_mod}` together
  with an elementary field-of-moduli argument, see its docstring).
* The lift `ψ^NF : ‡F_J → ‡F^⊚` of the `D-NF`-bridge (Definition 5.5 (i) (d)) is not here. Its
  target is defined through the localisations `‡F^⊚|δ` at the `δ`-valuations (Example 5.4 (iv)),
  and these need the decomposition groups and the local Frobenioids of `F^⊚`.
* The model `†D^⊛` is `B(π₁(C_{F_mod}))⁰` with the genuine `π₁` of the algebro-geometric model
  `C_{F_mod}` (`HodgeTheater/DStar.lean`), not the group reconstructed from `π₁(†D^⊚)`
  ([AbsTopII] Cor. 3.3 (i); characterised in `HodgeTheater/DStarCore.lean`).
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory NumberField Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.Thm19
  Belyi.Anabelian Iut.HodgeTheater
  Iut.Frobenioid PrimeStrip

variable (D : InitialThetaData.{0})

/-! ### The models `F^⊛`, `F^⊚ = F^⊛|D^⊚` -/

/-- `π₁(C̲_K) ↪ π₁(C_K) ↪ π₁(C_{F_mod})` maps open subgroups to open subgroups. -/
lemma isOpen_map_piCKuCmod (U : Subgroup (PiCK D)) (hU : IsOpen (U : Set (PiCK D))) :
    IsOpen (U.map (piCKuCmod D).toMonoidHom : Set (piCmod D)) := by
  rw [Subgroup.coe_map]
  exact (isOpenEmbedding_piCKuCmod D).isOpenMap _ hU

/-- **The natural morphism `†D^⊚ → †D^⊛`** (IUT I, Example 5.1 (i)) of the models, induced by
`C̲_K → C_K → C_{F_mod}`, i.e. by the open embedding `piCKuCmod D : π₁(C̲_K) ↪ π₁(C_{F_mod})`
(`HodgeTheater/DStarCKu.lean`). `HodgeTheater/DStar.lean` has the variant `dCircToStar D`, along a
chosen embedding; `circToStar` is used here since `piCKu_aut_eq_conj` is stated for `piCKuCmod`. -/
def circToStar : dCircModel D ⥤ DStar D :=
  OrbitObj.mapFunctor (piCKuCmod D).toMonoidHom (isOpen_map_piCKuCmod D)

/-- The natural morphism `†D^⊚ → †D^⊛` preserves FSM-morphisms (on `B(Π)⁰` these are the
isomorphisms). -/
lemma circToStar_isFSM {A B : dCircModel D} (f : A ⟶ B) (hf : IsFSM f) :
    IsFSM ((circToStar D).map f) :=
  isFSM_map_of_orbit _ f hf

/-- **`F^⊛` as a Frobenioid with base** (IUT I, Example 5.1 (ii)): the model Frobenioid
`globalFrobenioidStar D` over `†D^⊛ = B(π₁(C_{F_mod}))⁰`. -/
abbrev fStarFrob : FrobCat := modelFrob (phiStar D) (bStar D) (divStar D)

/-- The divisor monoid of `F^⊚`: `Φ^⊛` pulled back to `†D^⊚` along `†D^⊚ → †D^⊛`. -/
abbrev phiCirc : DivMonoid.{0} (dCircModel D) :=
  (phiStar D).comap (circToStar D) (circToStar_isFSM D)

/-- The rational functions of `F^⊚`: those of `F^⊛` pulled back to `†D^⊚`. -/
abbrev bCirc : GrpOn.{0} (dCircModel D) :=
  (bStar D).comap (circToStar D) (circToStar_isFSM D)

/-- `Div_B` of `F^⊚`. -/
abbrev divCirc : DivHom (bCirc D) (phiCirc D).toGrpOn :=
  (divStar D).comap (circToStar D) (circToStar_isFSM D)

/-- **`F^⊚ = F^⊛|D^⊚` as a Frobenioid with base** (IUT I, Example 5.1 (iii)): the model
Frobenioid of the monoids of `F^⊛` pulled back to `†D^⊚ = B(π₁(C̲_K))⁰` along the natural
morphism `†D^⊚ → †D^⊛`. -/
abbrev fCircFrob : FrobCat := modelFrob (phiCirc D) (bCirc D) (divCirc D)

/-- **The restriction functor `F^⊛|D^⊚ ⥤ F^⊛`** over `†D^⊚ → †D^⊛` (`Model.comapFunctor`):
`(A, α) ↦ (circToStar A, α)`. -/
def restrictStar : (fCircFrob D).C ⥤ (fStarFrob D).C :=
  Model.comapFunctor (Φ := phiStar D) (B := bStar D) (divB := divStar D) (circToStar D)
    (circToStar_isFSM D)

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
    Nonempty (base ⋙ b.D.functor ≅ a.D.functor ⋙ circToStar D) ∧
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
    { base := circToStar D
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
/-- **IUT I, Corollary 5.3 (i) for the models `F^⊚`, `F^⊛`** (the statement). The natural maps
`Isom(F^⊚, F^⊚) → Isom(D^⊚, D^⊚)` and `Isom(F^⊛, F^⊛) → Isom(D^⊛, D^⊛)` are bijective, stated as
rigidity (`AutRigid`, injectivity) and lifting (`AutLift`, surjectivity) of `fCircFrob D` and
`fStarFrob D`. The rigidity half is **proved** below (`fStarFrob_autRigid`,
`fCircFrob_autRigid`, no hypotheses); the lifting half `Cor53iLift` is proved from named
classical inputs (`cor53iLift_of_cmod`), so `Cor53i D` is `cor53i_of_cmod`. -/
def Cor53i : Prop :=
  (fCircFrob D).AutRigid ∧ (fCircFrob D).AutLift ∧ (fStarFrob D).AutRigid ∧
    (fStarFrob D).AutLift

variable (D) in
/-- **IUT I, Corollary 5.3 (i), injectivity, for `F^⊛`** (proved, no named hypotheses):
every automorphism of `F^⊛` over the identity of `†D^⊛` is 2-isomorphic to the identity. This is
`galModel_autRigid` (`PrimeStrip/GalModelRigid.lean`: a Kummer argument in `F̄^×`, valuations,
Dirichlet's unit theorem and weak approximation, all from Mathlib) for `Γ = π₁(C_{F_mod})`,
`P = toGalBase D`. It is not IUT I's proof (which uses the Kummer isomorphism of Example 5.1 (v)
and [AbsTopIII], Theorem 1.9). -/
theorem fStarFrob_autRigid : (fStarFrob D).AutRigid :=
  galModel_autRigid (P := toGalBase D) (p := piCmodPr D) (continuous_piCmodPr D) (fun _ => rfl)
    (fun f => GalModel.rep_map_mem (piCmodPr D) (isOpen_map_piCmodPr D) f)

set_option maxHeartbeats 4000000 in
-- unifying `fCircFrob D` (pulled back twice) with the model over `mapFunctor ⋙ toGalBase`
variable (D) in
/-- **IUT I, Corollary 5.3 (i), injectivity, for `F^⊚ = F^⊛|D^⊚`** (proved, no named
hypotheses): `galModel_autRigid` for `Γ = π₁(C̲_K)`, `P = circToStar D ⋙ toGalBase D` (the monoids
of `F^⊚` are those of `F^⊛` pulled back along `circToStar`). -/
theorem fCircFrob_autRigid : (fCircFrob D).AutRigid :=
  galModel_autRigid
    (P := OrbitObj.mapFunctor (piCKuCmod D).toMonoidHom (isOpen_map_piCKuCmod D) ⋙ toGalBase D)
    (p := (piCmodPr D).comp (piCKuCmod D).toMonoidHom)
    ((continuous_piCmodPr D).comp (piCKuCmod D).continuous)
    (GalModel.hobj_comp _ _ (fun _ => rfl))
    (GalModel.hrep_comp _ _ (fun _ => rfl)
      (fun f => GalModel.rep_map_mem (piCmodPr D) (isOpen_map_piCmodPr D) f))

variable (D) in
/-- **IUT I, Corollary 5.3 (i), surjectivity, for the models** (the statement): every
self-equivalence of `†D^⊚` (resp. `†D^⊛`) is, up to isomorphism, the base equivalence of an
automorphism of `F^⊚` (resp. `F^⊛`) (`FrobCat.AutLift`). Proved from named classical inputs in
`cor53iLift_of_cmod` (`fCircFrob_autLift`, `fStarFrob_autLift`). -/
def Cor53iLift : Prop :=
  (fCircFrob D).AutLift ∧ (fStarFrob D).AutLift

/-- **A reduction of the `F^⊛` part of `Cor53iLift`**: if every continuous automorphism of
`π₁(C_{F_mod})` is inner (`hinn`), then `F^⊛` has `AutLift`. A self-equivalence of `†D^⊛` is
`α_*` for an automorphism `α` ([Mzk2] Prop 3.2, `orbitEquivRecon_of_profinite`); for `α` inner,
`α_* ≅ id`, which the identity of `F^⊛` lifts. `hinn` is `piCmod_aut_inner`
(`HodgeTheater/DStarCmodAut.lean`, from named classical inputs), used in `fStarFrob_autLift`. -/
theorem fStarFrob_autLift_of_inner
    (hinn : ∀ α : piCmod D ≃ₜ* piCmod D, ∃ γ : piCmod D, ∀ x, α x = γ * x * γ⁻¹) :
    (fStarFrob D).AutLift := by
  intro e
  obtain ⟨α, ⟨i⟩⟩ := (orbitEquivRecon_of_profinite : OrbitEquivRecon (piCmod D) (piCmod D)) e
  obtain ⟨γ, hγ⟩ := hinn α
  refine ⟨FrobCat.Iso.refl _, ⟨?_⟩⟩
  exact isoFunctorRefl.symm ≪≫
    (OrbitObj.mapFunctorConjIso _ _ _ _ γ (fun x => by simpa using hγ x)).symm ≪≫ i.symm

/-- **Corollary 5.3 (i) for the models from its lifting half** (the rigidity half is proved). -/
theorem cor53i_of_lift (h : Cor53iLift D) : Cor53i D :=
  ⟨fCircFrob_autRigid D, h.1, fStarFrob_autRigid D, h.2⟩

set_option maxHeartbeats 4000000 in
-- unifying `fCircFrob D` (pulled back twice) with the model over `mapFunctor ⋙ toGalBase`
/-- **IUT I, Corollary 5.3 (i), surjectivity, for `F^⊚`** (proved from the named classical inputs
of `piCKu_aut_eq_conj`). A self-equivalence of `†D^⊚` is `α_*` for an automorphism `α` of
`π₁(C̲_K)` ([Mzk2] Prop 3.2, `orbitEquivRecon_of_profinite`); `α` is conjugation by some
`γ ∈ π₁(C_{F_mod})` (`piCKu_aut_eq_conj`), so `p ∘ α = g p(−) g⁻¹` for `g` the image of `γ` in
`Gal(F̄/F_mod)`; the model is transported along `y ↦ g y` (`GalModel.liftIso`,
`PrimeStrip/GalModelLift.lean`). -/
theorem fCircFrob_autLift (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) :
    (fCircFrob D).AutLift := by
  intro e
  obtain ⟨α, ⟨i⟩⟩ := (orbitEquivRecon_of_profinite : OrbitEquivRecon (PiCK D) (PiCK D)) e
  obtain ⟨γ, hγ, -⟩ := piCKu_aut_eq_conj D hEl hS hDGC hj α
  refine ⟨GalModel.liftIso
    (P := OrbitObj.mapFunctor (piCKuCmod D).toMonoidHom (isOpen_map_piCKuCmod D) ⋙ toGalBase D)
    (p := (piCmodPr D).comp (piCKuCmod D).toMonoidHom)
    (GalModel.hobj_comp _ _ (fun _ => rfl))
    (GalModel.hrep_comp _ _ (fun _ => rfl)
      (fun f => GalModel.rep_map_mem (piCmodPr D) (isOpen_map_piCmodPr D) f))
    α (piCmodPr D γ) (fun x => by
      change piCmodPr D (piCKuCmod D (α x)) =
        piCmodPr D γ * piCmodPr D (piCKuCmod D x) * (piCmodPr D γ)⁻¹
      rw [hγ, map_mul, map_mul, map_inv]), ⟨i.symm⟩⟩

/-- **IUT I, Corollary 5.3 (i), surjectivity, for `F^⊛`** (proved from named classical inputs):
every self-equivalence of `†D^⊛` is, up to isomorphism, the base equivalence of an automorphism of
`F^⊛` (`FrobCat.AutLift`). Every continuous automorphism of `π₁(C_{F_mod})` is inner
(`piCmod_aut_inner`, `HodgeTheater/DStarCmodAut.lean`, from `hEl`, the named absolute anabelian
input `CmodSemiAbsConj` ([AbsTopIII] §5 / Thm. 1.9 functoriality for `C_{F_mod}`, see its
docstring), `RelIsomDGC.Exists` and `hj`), so `fStarFrob_autLift_of_inner` applies. Not IUT I's
proof (Example 5.1 (v)), but it uses the same anabelian input, [AbsTopIII] Thm. 1.9. -/
theorem fStarFrob_autLift (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hC : CmodSemiAbsConj D)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) :
    (fStarFrob D).AutLift :=
  fStarFrob_autLift_of_inner (piCmod_aut_inner D hEl hC hDGC hj)

/-- **IUT I, Corollary 5.3 (i), surjectivity, for the models** (`Cor53iLift`; proved from named
classical inputs): `fCircFrob_autLift` and `fStarFrob_autLift`. -/
theorem cor53iLift_of_cmod (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (hC : CmodSemiAbsConj D) : Cor53iLift D :=
  ⟨fCircFrob_autLift hEl hS hDGC hj, fStarFrob_autLift hEl hC hDGC hj⟩

/-- **IUT I, Corollary 5.3 (i) for the models `F^⊚`, `F^⊛`** (`Cor53i`; proved from named
classical inputs). The rigidity half has no hypotheses (`fCircFrob_autRigid`,
`fStarFrob_autRigid`); the lifting half (`cor53iLift_of_cmod`) uses `hEl` ([AbsTopI]
Thm. 1.7 (iii)), `hS` (proved in curves-jacobian from `hDGC`), `hDGC` (MR7), `hj` and
`CmodSemiAbsConj` (see there). -/
theorem cor53i_of_cmod (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (hC : CmodSemiAbsConj D) : Cor53i D :=
  cor53i_of_lift (cor53iLift_of_cmod hEl hS hDGC hj hC)

/-- `F ↦ D` is bijective on isomorphism classes between two Frobenioids isomorphic to a model
with `AutRigid` and `AutLift`. -/
theorem FrobCat.IsoClass.toD_bijective_of_model {X Y M : FrobCat} (a : X.Iso M) (b : Y.Iso M)
    (hrig : M.AutRigid) (hlift : M.AutLift) :
    Function.Bijective (FrobCat.IsoClass.toD : FrobCat.IsoClass X Y → CatIsom X.D Y.D) :=
  ⟨FrobCat.IsoClass.toD_injective (FrobCat.autRigid_of_iso a hrig),
    FrobCat.IsoClass.toD_surjective (FrobCat.autLift_of_iso a hlift) (a.trans b.symm)⟩

/-- **IUT I, Corollary 5.3 (i), for the global parts of NF-bridges**: the map from isomorphisms
`(‡F^⊚ ⇢ ‡F^⊛) ≅ (‡F^⊚' ⇢ ‡F^⊛')` to compatible pairs of isomorphisms `‡D^⊚ ≅ ‡D^⊚'`,
`‡D^⊛ ≅ ‡D^⊛'` is bijective, from Corollary 5.3 (i) for the models (`cor53i_of_cmod`, from the
named classical inputs `hEl`, `hS`, `hDGC`, `hj`, `CmodSemiAbsConj`). -/
theorem NFGlobal.Iso.toD_bijective (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (hC : CmodSemiAbsConj D)
    (A B : NFGlobal D) :
    Function.Bijective (NFGlobal.Iso.toD : A.Iso B → _) := by
  have h := cor53i_of_cmod hEl hS hDGC hj hC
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

/-! ### `‡D^⊛` is determined by `‡D^⊚` (IUT I, Example 5.1 (i)) -/

section Functorial

variable (D) in
/-- Composites with `piCKuCmod` map open subgroups to open subgroups. -/
lemma isOpen_map_comp_piCKuCmod (q : piCmod D →* piCmod D)
    (hq : ∀ U : Subgroup (piCmod D), IsOpen (U : Set (piCmod D)) →
      IsOpen (U.map q : Set (piCmod D)))
    (U : Subgroup (PiCK D)) (hU : IsOpen (U : Set (PiCK D))) :
    IsOpen (U.map (q.comp (piCKuCmod D).toMonoidHom) : Set (piCmod D)) := by
  rw [← Subgroup.map_map]
  exact hq _ (isOpen_map_piCKuCmod D U hU)

variable (D) in
/-- `circToStar ⋙ σ_* ≅ (σ ∘ piCKuCmod)_*`. -/
def circToStarIso (σ : piCmod D ≃ₜ* piCmod D) :
    circToStar D ⋙ OrbitObj.isoFunctor σ ≅
      OrbitObj.mapFunctor ((σ : piCmod D →* piCmod D).comp (piCKuCmod D).toMonoidHom)
        (isOpen_map_comp_piCKuCmod D _ (isOpen_map_of_continuousMulEquiv σ)) :=
  (mapFunctorComp _ _ _ _ _).symm

variable (D) in
/-- **The model square of a conjugation**: if `piCKuCmod ∘ α = γ (piCKuCmod −) γ⁻¹`, then
`circToStar ⋙ (conj γ)_* ≅ α_* ⋙ circToStar`. -/
def circToStarConjSq (α : PiCK D ≃ₜ* PiCK D) (γ : piCmod D)
    (h : ∀ x, piCKuCmod D (α x) = γ * piCKuCmod D x * γ⁻¹) :
    circToStar D ⋙ OrbitObj.isoFunctor (conjCME γ) ≅ OrbitObj.isoFunctor α ⋙ circToStar D :=
  circToStarIso D (conjCME γ) ≪≫
    mapFunctorCongr ((piCKuCmod D).toMonoidHom.comp (α : PiCK D →* PiCK D)) _
      (fun U hU => by
        rw [← Subgroup.map_map]
        exact isOpen_map_piCKuCmod D _ (isOpen_map_of_continuousMulEquiv α U hU)) _
      (fun x => (h x).symm) ≪≫
    mapFunctorComp _ _ _ _ _

/-- `x (x⁻¹ e y) y⁻¹ = e` for classes of equivalences. -/
lemma CatIsom.conj_cancel {C₁ C₂ M₁ M₂ : Type} [Category.{0} C₁] [Category.{0} C₂]
    [Category.{0} M₁] [Category.{0} M₂] (x : CatIsom C₁ M₁) (y : CatIsom C₂ M₂)
    (e : CatIsom C₁ C₂) : (x.trans ((x.symm.trans e).trans y)).trans y.symm = e := by
  rw [CatIsom.trans_assoc, CatIsom.trans_assoc, CatIsom.trans_assoc, CatIsom.trans_symm,
    CatIsom.trans_refl, ← CatIsom.trans_assoc, CatIsom.trans_symm, CatIsom.refl_trans]

/-- **Every isomorphism `‡D^⊚ ≅ ‡D^⊚'` extends to `‡D^⊛ ≅ ‡D^⊛'` compatibly with the arrows**
(IUT I, Example 5.1 (i): `†D^⊛` is constructed functorially from `†D^⊚`). Through the models,
an automorphism `α` of `π₁(C̲_K)` is conjugation by some `γ ∈ π₁(C_{F_mod})`
(`piCKu_aut_eq_conj`; inputs `hEl`, `hS`, `hDGC`, `hj`), and `conj γ` gives the extension. -/
theorem NFGlobal.exists_starIso (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) {A B : NFGlobal D}
    (a : CatIsom A.Fcirc.X.D B.Fcirc.X.D) :
    ∃ b : CatIsom A.Fstar.X.D B.Fstar.X.D, ArrowCompat A.arrow.base B.arrow.base a b := by
  obtain ⟨a₀, b₀, ⟨h₀⟩, -⟩ := A.arrow.isArrow
  obtain ⟨a₁, b₁, ⟨h₁⟩, -⟩ := B.arrow.isArrow
  obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
  let ε : dCircModel D ≌ dCircModel D := (a₀.D.symm.trans e).trans a₁.D
  obtain ⟨α, ⟨i⟩⟩ := (orbitEquivRecon_of_profinite : OrbitEquivRecon (PiCK D) (PiCK D)) ε
  obtain ⟨γ, hγ, -⟩ := piCKu_aut_eq_conj D hEl hS hDGC hj α
  let κ := OrbitObj.equivOfIso (conjCME γ)
  let S₁ : CatCommSq A.arrow.base a₀.D.functor b₀.D.functor (circToStar D) := ⟨h₀⟩
  let S₂ : CatCommSq (circToStar D) ε.functor κ.functor (circToStar D) :=
    ⟨circToStarConjSq D α γ hγ ≪≫ Functor.isoWhiskerRight i.symm _⟩
  let S₃ := CatCommSq.vInv B.arrow.base a₁.D b₁.D (circToStar D) ⟨h₁⟩
  refine ⟨CatIsom.mk ((b₀.D.trans κ).trans b₁.D.symm), (a₀.D.trans ε).trans a₁.D.symm,
    (b₀.D.trans κ).trans b₁.D.symm, ?_, rfl, ⟨(CatCommSq.vComp' S₁ (CatCommSq.vComp' S₂ S₃)).iso⟩⟩
  exact CatIsom.conj_cancel (CatIsom.mk a₀.D) (CatIsom.mk a₁.D) (CatIsom.mk e)

/-- **The extension `‡D^⊛ ≅ ‡D^⊛'` of an isomorphism `‡D^⊚ ≅ ‡D^⊚'` is unique** (IUT I,
Example 5.1 (i)). Through the models, two extensions `σ`, `σ'` (automorphisms of
`π₁(C_{F_mod})`, [Mzk2] Proposition 3.2 for profinite groups) satisfy
`circToStar ⋙ σ_* ≅ circToStar ⋙ σ'_*`, so `σ' = r σ r⁻¹` on `π₁(C̲_K)` (rigidity,
`conj_of_mapFunctor_iso`), hence everywhere since `π₁(C_{F_mod})` is slim (`isSlim_piCmod`,
`eq_of_eqOn_open₄`). No named inputs. -/
theorem NFGlobal.starIso_unique {A B : NFGlobal D} {a : CatIsom A.Fcirc.X.D B.Fcirc.X.D}
    {b b' : CatIsom A.Fstar.X.D B.Fstar.X.D} (h : ArrowCompat A.arrow.base B.arrow.base a b)
    (h' : ArrowCompat A.arrow.base B.arrow.base a b') : b = b' := by
  obtain ⟨e₁, e₂, rfl, rfl, ⟨k⟩⟩ := h
  obtain ⟨e₁', e₂', he, rfl, ⟨k'⟩⟩ := h'
  obtain ⟨j⟩ := CatIsom.mk_eq_mk.1 he
  obtain ⟨a₀, b₀, ⟨h₀⟩, -⟩ := A.arrow.isArrow
  obtain ⟨a₁, b₁, ⟨h₁⟩, -⟩ := B.arrow.isArrow
  let S₀ := CatCommSq.vInv A.arrow.base a₀.D b₀.D (circToStar D) ⟨h₀⟩
  let S₁ : CatCommSq B.arrow.base a₁.D.functor b₁.D.functor (circToStar D) := ⟨h₁⟩
  let T := CatCommSq.vComp' S₀ (CatCommSq.vComp' (⟨k⟩ : CatCommSq _ e₁.functor _ _) S₁)
  let T' := CatCommSq.vComp' S₀ (CatCommSq.vComp' (⟨k'⟩ : CatCommSq _ e₁'.functor _ _) S₁)
  let β : DStar D ≌ DStar D := (b₀.D.symm.trans e₂).trans b₁.D
  let β' : DStar D ≌ DStar D := (b₀.D.symm.trans e₂').trans b₁.D
  have hrec : OrbitEquivRecon (piCmod D) (piCmod D) := orbitEquivRecon_of_profinite
  obtain ⟨σ, ⟨iσ⟩⟩ := hrec β
  obtain ⟨σ', ⟨iσ'⟩⟩ := hrec β'
  -- `circToStar ⋙ σ_* ≅ circToStar ⋙ β ≅ … ≅ circToStar ⋙ β' ≅ circToStar ⋙ σ'_*`
  have η : circToStar D ⋙ OrbitObj.isoFunctor σ ≅ circToStar D ⋙ OrbitObj.isoFunctor σ' :=
    Functor.isoWhiskerLeft _ iσ.symm ≪≫ T.iso ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ j.symm) _) _ ≪≫
      T'.iso.symm ≪≫ Functor.isoWhiskerLeft _ iσ'
  obtain ⟨r, hr⟩ := conj_of_mapFunctor_iso _ _ _ _
    ((circToStarIso D σ).symm ≪≫ η ≪≫ circToStarIso D σ')
    (hasONSBasis_of_profinite) (isONSComplete_of_compact)
    ((σ' : piCmod D →ₜ* piCmod D).comp (piCKuCmod D)).continuous
  have hσ : ∀ m, σ' m = r * σ m * r⁻¹ := by
    have := CurvesJacobian.Cusp.eq_of_eqOn_open₄ (isSlim_piCmod D)
      (σ' : piCmod D →ₜ* piCmod D)
      ((conjCME r : piCmod D →ₜ* piCmod D).comp (σ : piCmod D →ₜ* piCmod D))
      (by
        rw [show Set.range ⇑(σ' : piCmod D →ₜ* piCmod D) = Set.univ from
          Set.range_eq_univ.2 fun y => ⟨σ'.symm y, σ'.apply_symm_apply y⟩]
        exact isOpen_univ)
      (U := (piCKuCmod D).toMonoidHom.range)
      (by rw [MonoidHom.coe_range]; exact (isOpenEmbedding_piCKuCmod D).isOpen_range)
      (by rintro _ ⟨x, rfl⟩; exact hr x)
    exact this
  have hβ : Nonempty (β.functor ≅ β'.functor) :=
    ⟨iσ ≪≫ (OrbitObj.mapFunctorConjIso _ _ _ _ r hσ).symm ≪≫ iσ'.symm⟩
  have hmk : CatIsom.mk β = CatIsom.mk β' := CatIsom.mk_eq_mk.2 hβ
  have hc := (CatIsom.conj_bijective (CatIsom.mk b₀.D) (CatIsom.mk b₁.D)).1
  apply hc
  change (CatIsom.mk b₀.D).symm.trans ((CatIsom.mk e₂).trans (CatIsom.mk b₁.D)) =
    (CatIsom.mk b₀.D).symm.trans ((CatIsom.mk e₂').trans (CatIsom.mk b₁.D))
  rw [← CatIsom.trans_assoc, ← CatIsom.trans_assoc]
  exact hmk

/-- **IUT I, Corollary 5.3 (i) with Example 5.1 (i), for the global parts of NF-bridges**: the map
`Isom((‡F^⊚ ⇢ ‡F^⊛), (‡F^⊚' ⇢ ‡F^⊛')) → Isom(‡D^⊚, ‡D^⊚')` is bijective. Inputs: `CmodSemiAbsConj D`
(for Corollary 5.3 (i) for the models, `cor53i_of_cmod`) and `hEl`, `hS`, `hDGC`, `hj` (also for
the extension `exists_starIso`); the uniqueness of the extension (`starIso_unique`) needs none. -/
theorem NFGlobal.Iso.toDcirc_bijective (hC : CmodSemiAbsConj D)
    (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (A B : NFGlobal D) :
    Function.Bijective (fun x : A.Iso B => x.Fcirc.toD) := by
  have hb := NFGlobal.Iso.toD_bijective hEl hS hDGC hj hC A B
  constructor
  · intro x y hxy
    refine hb.1 (Subtype.ext (Prod.ext hxy ?_))
    have hy : ArrowCompat A.arrow.base B.arrow.base x.Fcirc.toD y.Fstar.toD := by
      have e : x.Fcirc.toD = y.Fcirc.toD := hxy
      rw [e]
      exact y.compat
    exact NFGlobal.starIso_unique x.compat hy
  · intro a
    obtain ⟨b, hab⟩ := NFGlobal.exists_starIso hEl hS hDGC hj a
    obtain ⟨x, hx⟩ := hb.2 ⟨(a, b), hab⟩
    exact ⟨x, congrArg (fun p => p.1.1) hx⟩

end Functorial

end Iut.Multiradial.Theater
