/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.IsoClass
import Iut.Multiradial.Theater.OuterHom

/-!
# Data of `B(G)⁰` with an action of a group of automorphisms, read on an abstract category

IUT I, Remark 3.2.1 (i), Example 5.1: a datum constructed "group-theoretically" from a profinite
group `G`, functorially in automorphisms of `G`, can be read on any category `X` that is
equivalent to `B(G)⁰`. This file is the variant of `LogShell/Frame.lean` (WP-A1) in which only a
*given* group `H` of automorphisms acts: `ρ : H →* Aut(G)` (continuous automorphisms) and an
action of `H` on a type `S`. In the application (`Global/Mod.lean`), `G = π₁(C̲_K)`,
`H = N(π₁(C̲_K)) ⊆ π₁(C_{F_mod})` acting on `π₁(C̲_K)` by conjugation and on the constants
`F̄` through `π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)`; `ρ` hits every automorphism of `G` exactly under the
Phase I hypotheses of `Theater.exists_normCK_eq`, and the construction itself needs no
hypothesis.

## Construction

`HShell ρ hρ S X = {(e, x) | e : X ≌ B(G)⁰, x ∈ S} / ∼`, where `(e, x) ∼ (e', x')` iff
`e' ≅ e ⋙ (ρ h)_*` and `x' = h • x` for some `h ∈ H` (`HShell.Rel`, an equivalence relation).

* **Functoriality** (`HShell.map`): a class `c : CatIsom X Y` of equivalences induces
  `[(e, x)] ↦ [(f⁻¹ ⋙ e, x)]`, `f` any representative (`map_refl_apply`, `map_trans_apply`).
* **Invariants** (`HShell.proj`): if `H` acts trivially on `S`, then `[(e, x)] ↦ x` is well
  defined, and it is compatible with every transport (`proj_map`). It is surjective as soon as
  `X` admits an identification with `B(G)⁰`, and injective as soon as any two identifications
  differ by some `(ρ h)_*` up to isomorphism (`HShell.AllRelated`, `proj_injective`), which holds
  if every automorphism of `G` is some `ρ h` and `OrbitEquivRecon G G` holds
  (`allRelated_of_surjective`).
-/

noncomputable section

namespace Iut.Multiradial.Global

open CategoryTheory Iut.Frobenioid Iut.Multiradial.Theater Iut.Multiradial.PrimeStrip

variable {G : Type} [Group G] [TopologicalSpace G] {H : Type} [Group H]

/-- `ρ h` as a continuous automorphism of `G`. -/
def contAutOf (ρ : H →* MulAut G) (hρ : ∀ h, Continuous (ρ h)) (h : H) : G ≃ₜ* G :=
  { ρ h with
    continuous_toFun := hρ h
    continuous_invFun := by
      have hc := hρ h⁻¹
      rw [map_inv] at hc
      exact hc }

@[simp] lemma contAutOf_apply (ρ : H →* MulAut G) (hρ : ∀ h, Continuous (ρ h)) (h : H) (g : G) :
    contAutOf ρ hρ h g = ρ h g := rfl

/-- `(ρ 1)_* ≅ 𝟭`. -/
def isoFunctorOne (ρ : H →* MulAut G) (hρ : ∀ h, Continuous (ρ h)) :
    OrbitObj.isoFunctor (contAutOf ρ hρ 1) ≅ 𝟭 (OrbitObj G) :=
  isoFunctorCongr (σ := ContinuousMulEquiv.refl G) (fun g => by simp) ≪≫ isoFunctorRefl

/-- `(ρ (h' * h))_* ≅ (ρ h)_* ⋙ (ρ h')_*`. -/
def isoFunctorMul (ρ : H →* MulAut G) (hρ : ∀ h, Continuous (ρ h)) (h h' : H) :
    OrbitObj.isoFunctor (contAutOf ρ hρ (h' * h)) ≅
      OrbitObj.isoFunctor (contAutOf ρ hρ h) ⋙ OrbitObj.isoFunctor (contAutOf ρ hρ h') :=
  isoFunctorCongr (σ := (contAutOf ρ hρ h).trans (contAutOf ρ hρ h'))
    (fun g => by simp [MulAut.mul_apply]) ≪≫ isoFunctorTrans _ _

namespace HShell

variable (ρ : H →* MulAut G) (hρ : ∀ h, Continuous (ρ h)) (S : Type) [MulAction H S]
  (X : Type) [Category.{0} X]

/-- **The relation of the contracted product**: `(e, x) ∼ (e', x')` iff `e' ≅ e ⋙ (ρ h)_*` and
`x' = h • x` for some `h ∈ H`. -/
def Rel (a b : (X ≌ OrbitObj G) × S) : Prop :=
  ∃ h : H, Nonempty (b.1.functor ≅ a.1.functor ⋙ OrbitObj.isoFunctor (contAutOf ρ hρ h)) ∧
    b.2 = h • a.2

variable {ρ hρ S X}

theorem rel_of_iso {a b : (X ≌ OrbitObj G) × S} (i : b.1.functor ≅ a.1.functor)
    (hx : b.2 = a.2) : Rel ρ hρ S X a b :=
  ⟨1, ⟨i ≪≫ (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft a.1.functor (isoFunctorOne ρ hρ).symm⟩, by rw [hx, one_smul]⟩

theorem rel_refl (a : (X ≌ OrbitObj G) × S) : Rel ρ hρ S X a a :=
  rel_of_iso (Iso.refl _) rfl

theorem rel_symm {a b : (X ≌ OrbitObj G) × S} (r : Rel ρ hρ S X a b) : Rel ρ hρ S X b a := by
  obtain ⟨h, ⟨i⟩, hx⟩ := r
  refine ⟨h⁻¹, ⟨?_⟩, by rw [hx, inv_smul_smul]⟩
  exact (Functor.rightUnitor a.1.functor).symm ≪≫
    Functor.isoWhiskerLeft a.1.functor ((isoFunctorOne ρ hρ).symm ≪≫
      isoFunctorCongr (σ := contAutOf ρ hρ (h⁻¹ * h)) (fun g => by simp) ≪≫
      isoFunctorMul ρ hρ h h⁻¹) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i.symm _

theorem rel_trans {a b c : (X ≌ OrbitObj G) × S} (r : Rel ρ hρ S X a b)
    (r' : Rel ρ hρ S X b c) : Rel ρ hρ S X a c := by
  obtain ⟨h, ⟨i⟩, hx⟩ := r
  obtain ⟨h', ⟨j⟩, hy⟩ := r'
  refine ⟨h' * h, ⟨?_⟩, by rw [hy, hx, mul_smul]⟩
  exact j ≪≫ Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft a.1.functor (isoFunctorMul ρ hρ h h').symm

variable (ρ hρ S X)

/-- The setoid of the contracted product. -/
def setoid : Setoid ((X ≌ OrbitObj G) × S) :=
  ⟨Rel ρ hρ S X, ⟨rel_refl, rel_symm, rel_trans⟩⟩

end HShell

-- TODO: `HShell` nearly duplicates `Shell` of `Iut/Multiradial/LogShell/Frame.lean` (PR #43,
-- WP-A1): both are contracted products of `X ≌ B(G)⁰` with a datum, differing only in the acting
-- group. Unify once #43 lands (e.g. `Shell` as `HShell` with `H = (G ≃ₜ* G)`).
/-- **The datum `S` read on the category `X`**: the contracted product of the identifications
`X ≌ B(G)⁰` with `S` over `H`. -/
def HShell (ρ : H →* MulAut G) (hρ : ∀ h, Continuous (ρ h)) (S : Type) [MulAction H S]
    (X : Type) [Category.{0} X] : Type :=
  Quotient (HShell.setoid ρ hρ S X)

namespace HShell

variable {ρ : H →* MulAut G} {hρ : ∀ h, Continuous (ρ h)} {S : Type} [MulAction H S]
  {X Y Z : Type} [Category.{0} X] [Category.{0} Y] [Category.{0} Z]

/-- The class of `(e, x)`. -/
def mk (e : X ≌ OrbitObj G) (x : S) : HShell ρ hρ S X := Quotient.mk (HShell.setoid ρ hρ S X) (e, x)

theorem mk_eq_mk {e e' : X ≌ OrbitObj G} {x x' : S} :
    (mk e x : HShell ρ hρ S X) = mk e' x' ↔ Rel ρ hρ S X (e, x) (e', x') :=
  Quotient.eq (r := HShell.setoid ρ hρ S X)

theorem mk_surjective (s : HShell ρ hρ S X) : ∃ e x, s = mk e x := by
  obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.mk_surjective s
  exact ⟨e, x, rfl⟩

/-- **Changing the identification by `ρ h` changes the datum by `h`.** -/
theorem mk_trans (e : X ≌ OrbitObj G) (h : H) (x : S) :
    (mk (e.trans (OrbitObj.equivOfIso (contAutOf ρ hρ h))) (h • x) : HShell ρ hρ S X) =
      mk e x :=
  (mk_eq_mk.2 ⟨h, ⟨Iso.refl _⟩, rfl⟩).symm

/-! ### Transport along classes of equivalences -/

/-- Transport along an equivalence `f : X ≌ Y`: `[(e, x)] ↦ [(f⁻¹ ⋙ e, x)]`. -/
def mapEquiv (f : X ≌ Y) : HShell ρ hρ S X → HShell ρ hρ S Y :=
  Quotient.map (sa := HShell.setoid ρ hρ S X) (sb := HShell.setoid ρ hρ S Y)
    (fun a => (f.symm.trans a.1, a.2)) fun _ _ ⟨h, ⟨i⟩, hx⟩ =>
      ⟨h, ⟨Functor.isoWhiskerLeft f.inverse i ≪≫ (Functor.associator _ _ _).symm⟩, hx⟩

@[simp] theorem mapEquiv_mk (f : X ≌ Y) (e : X ≌ OrbitObj G) (x : S) :
    mapEquiv f (mk e x : HShell ρ hρ S X) = mk (f.symm.trans e) x := rfl

/-- The transport depends only on the class of the equivalence (IUT I, §0). -/
theorem mapEquiv_congr {f f' : X ≌ Y} (hf : Nonempty (f.functor ≅ f'.functor)) :
    (mapEquiv f : HShell ρ hρ S X → HShell ρ hρ S Y) = mapEquiv f' := by
  obtain ⟨i⟩ := hf
  funext s
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rw [mapEquiv_mk, mapEquiv_mk]
  exact mk_eq_mk.2 (rel_of_iso
    (Functor.isoWhiskerRight (Iso.isoInverseOfIsoFunctor i).symm e.functor) rfl)

/-- **Transport along a class of equivalences** `c : CatIsom X Y` (an isomorphism in the sense of
IUT I, §0). -/
def map (c : CatIsom X Y) : HShell ρ hρ S X → HShell ρ hρ S Y :=
  Quotient.lift (s := equivSetoid X Y) (fun f => mapEquiv f) (fun _ _ h => mapEquiv_congr h) c

@[simp] theorem map_mk (f : X ≌ Y) :
    (map (CatIsom.mk f) : HShell ρ hρ S X → HShell ρ hρ S Y) = mapEquiv f :=
  rfl

theorem map_refl_apply (s : HShell ρ hρ S X) : map (CatIsom.refl X) s = s := by
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  change mapEquiv CategoryTheory.Equivalence.refl (mk e x) = mk e x
  rw [mapEquiv_mk]
  exact mk_eq_mk.2 (rel_of_iso (Functor.leftUnitor e.functor).symm rfl)

theorem map_trans_apply (c : CatIsom X Y) (d : CatIsom Y Z) (s : HShell ρ hρ S X) :
    map (c.trans d) s = map d (map c s) := by
  obtain ⟨f, rfl⟩ := CatIsom.mk_surjective c
  obtain ⟨g, rfl⟩ := CatIsom.mk_surjective d
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rw [CatIsom.trans_mk, map_mk, map_mk, map_mk, mapEquiv_mk, mapEquiv_mk, mapEquiv_mk]
  exact mk_eq_mk.2 (rel_of_iso (Functor.associator _ _ _).symm rfl)

/-! ### The invariant reading of a trivial action -/

/-- **`H` acts trivially on `S`.** -/
def TrivialAction (H S : Type) [Group H] [MulAction H S] : Prop := ∀ (h : H) (x : S), h • x = x

/-- **The datum, read off without reference to the identification** (`H` acting trivially):
`[(e, x)] ↦ x`. -/
def proj (hS : TrivialAction H S) : HShell ρ hρ S X → S :=
  Quotient.lift (s := HShell.setoid ρ hρ S X) (fun a => a.2) fun _ _ ⟨h, _, hx⟩ =>
    (hx.trans (hS h _)).symm

@[simp] theorem proj_mk (hS : TrivialAction H S) (e : X ≌ OrbitObj G) (x : S) :
    proj hS (mk e x : HShell ρ hρ S X) = x := rfl

/-- **The invariant reading is compatible with every transport.** -/
theorem proj_map (hS : TrivialAction H S) (c : CatIsom X Y) (s : HShell ρ hρ S X) :
    proj hS (map c s) = proj hS s := by
  obtain ⟨f, rfl⟩ := CatIsom.mk_surjective c
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rfl

theorem proj_surjective (hS : TrivialAction H S) (hne : Nonempty (X ≌ OrbitObj G)) :
    Function.Surjective (proj hS : HShell ρ hρ S X → S) :=
  fun x => ⟨mk hne.some x, rfl⟩

variable (ρ hρ X) in
/-- **Any two identifications of `X` with `B(G)⁰` differ by some `(ρ h)_*`** up to isomorphism. -/
def AllRelated : Prop :=
  ∀ e e' : X ≌ OrbitObj G, ∃ h : H,
    Nonempty (e'.functor ≅ e.functor ⋙ OrbitObj.isoFunctor (contAutOf ρ hρ h))

theorem proj_injective (hS : TrivialAction H S) (hX : AllRelated ρ hρ X) :
    Function.Injective (proj hS : HShell ρ hρ S X → S) := by
  intro s t hst
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  obtain ⟨e', x', rfl⟩ := mk_surjective t
  obtain ⟨h, hi⟩ := hX e e'
  exact mk_eq_mk.2 ⟨h, hi, (hst.symm.trans (hS h x).symm)⟩

/-- **`AllRelated` from the reconstruction of equivalences and the surjectivity of `ρ`**: every
self-equivalence of `B(G)⁰` is some `σ_*` (`OrbitEquivRecon G G`) and every continuous
automorphism `σ` of `G` is some `ρ h`. -/
theorem allRelated_of_surjective (hr : OrbitEquivRecon G G)
    (hsurj : ∀ σ : G ≃ₜ* G, ∃ h : H, ∀ g, ρ h g = σ g) : AllRelated ρ hρ X := by
  intro e e'
  obtain ⟨σ, ⟨i⟩⟩ := hr (e.symm.trans e')
  obtain ⟨h, hh⟩ := hsurj σ
  refine ⟨h, ⟨(Functor.leftUnitor e'.functor).symm ≪≫ Functor.isoWhiskerRight e.unitIso _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.functor
      (i ≪≫ isoFunctorCongr (σ := contAutOf ρ hρ h) (fun g => (hh g).symm))⟩⟩

/-- **The invariant reading is a bijection** (trivial action, all identifications related, `X`
equivalent to `B(G)⁰`). -/
def projEquiv (hS : TrivialAction H S) (hX : AllRelated ρ hρ X)
    (hne : Nonempty (X ≌ OrbitObj G)) : HShell ρ hρ S X ≃ S :=
  Equiv.ofBijective (proj hS) ⟨proj_injective hS hX, proj_surjective hS hne⟩

end HShell

end Iut.Multiradial.Global
