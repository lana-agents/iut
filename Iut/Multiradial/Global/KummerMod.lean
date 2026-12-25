/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import ContinuousKummerTheory.Curve.Kummer
import Iut.Multiradial.Global.InnerH1
import Iut.Multiradial.Global.NumberField

/-!
# The étale-like `M^⊛_mod(†D^⊚)` as Kummer classes in `H¹(π₁(†D^⊛), μ_Ẑ)`, and its
transport invariance (IUT I, Example 5.1 (v); IUT III, Theorem 3.11 (iii)(d); MR30 WP-C2)

IUT I, Example 5.1 (v) (`references/iut1.txt` l.7774–7785): the isomorphism between direct limits
of cohomology modules induces `M^⊛_mod(†D^⊚) ≅ †M^⊛_mod`, i.e. the Kummer classes give the
comparison with the Frobenius-like `†M^⊛_mod`. The coricity of `F_mod` (IUT I, Example 5.1 (v);
IUT III, Theorem 3.11 (iii)(d)) rests on the fact that an automorphism of `†D^⊚` acts on these
data through an *inner* automorphism of the pair `π₁(†D^⊛) ↷ μ_Ẑ`.

This file builds this étale-like realisation on an abstract `D^⊚` `A`, at the terminal object
of `†D^⊛` (i.e. `H = π₁(†D^⊛)` itself). The transport invariance `kumFmod_map` holds **by
construction** of the transport (`HShell.map` leaves the datum unchanged; `HMod D` is the model's
`H¹`), exactly as `Mmod.proj_map`. The proved content is that the Kummer reading is independent
of the chosen identification (`ContH1.conjSMul_eq`, `Global/InnerH1.lean`: inner automorphisms
act trivially on `H¹`, so `projH` is well defined). Coricity for a `π₁(†D^⊛)` reconstructed
from the abstract `D^⊚` is **not** proved (it needs `π₁(†D^⊛)` and its `H¹` built from `D^⊚`). See
`Global/AutStar.lean` for the partial reconstruction (`π₁(†D^⊛) := Aut(Π)`) and what it holds
by construction.

## Abstract part (a profinite group `Q ↠ Gal(Ω/K)`, a subgroup `N ≤ Q` acting on `G`)

* `Coef pr`: `Ẑ(1) = lim_n μ_n(Ω)` with `Q` acting through `pr : Q → Gal(Ω/K)`;
  `HQ pr = H¹_cont(Q, Ẑ(1))`;
* `infl pr hpr : H¹(Gal(Ω/K), Ẑ(1)) → H¹(Q, Ẑ(1))`, **injective** for `pr` surjective
  (`infl_injective`), and `kummerQ = infl ∘ kummerZHat`: the Kummer map `K^× → H¹(Q, Ẑ(1))`,
  **injective** for `K` Kummer-faithful (`kummerQ_injective`; number fields:
  `NumberField.isTorallyKummerFaithful`), with no hypothesis beyond that;
* `N` acts on `H¹(Q, Ẑ(1))` by conjugation of the pair (`ContH1.conjActionOf`, a genuine
  transport of cocycles); this action is trivial (`trivialAction_HQ`, from `conjSMul_eq`);
* for a category `X`, `HShell ρ hρ (HQ pr) X` (the contracted product of `Global/Contracted.lean`)
  and its subset **`kumSet`** of the classes `[(e, κ(a))]`; `projH` (well defined *because* the
  conjugation action is trivial), `kumSet_map` (the transport along every class of equivalences
  preserves `kumSet`) and **`kumOf`**, `kumOf_map`: the element of `K^×` with this Kummer class,
  compatible with every transport; `kumOf_bijective` when any two identifications of `X` with
  `B(G)⁰` are related (`HShell.AllRelated`).

## At the initial Θ-data `D`

`Q = π₁(C_{F_mod})` (`piCmod`, `= π₁(†D^⊛)`), `pr = piCmodPr`, `K = F_mod`, `Ω = F̄`,
`G = π₁(C̲_K)` (`= π₁(†D^⊚)`), `N = N(π₁(C̲_K))` acting by conjugation (`conjCK`):

* `HMod D = H¹(π₁(C_{F_mod}), Ẑ(1))`, `kummerMod D : F_mod^× ↪ HMod D` (`kummerMod_injective`,
  unconditional);
* **`MmodEt D A`**: `H¹(π₁(†D^⊛), Ẑ(1))` read on the `D^⊚` `A`; **`MmodEtFunctor`**;
* **`MmodKum A ⊆ MmodEt D A`**: the étale-like `M^⊛_mod(†D^⊚)`, the Kummer classes of `F_mod^×`;
  **`MmodKumFunctor : DCircCat D ⥤ Type`**;
* **`kumFmod A : MmodKum A → F_mod^×`** and **`kumFmod_map`**: **transport invariance** — for every
  isomorphism `a : A ⟶ B` of `D^⊚`s (e.g. the one induced by a Θ-link, IUT III, Theorem 3.11
  (iii)(d)), `kumFmod B (a s) = kumFmod A s`. This holds by construction of the transport (as
  `Mmod.proj_map`); `conjSMul_eq` gives independence of the identification. It is not a proof of
  coricity for a reconstructed `π₁(†D^⊛)`;
* **`kumFmodEquiv`**: `kumFmod` is a bijection, given the named Phase I inputs of
  `Mmod.allRelated` (`hEl`, `hS`, `hDGC`, `hj`: every automorphism of `π₁(C̲_K)` is conjugation
  by `N(π₁(C̲_K))`, i.e. extends to an *inner* automorphism of `π₁(†D^⊛)`);
  **`aut_trivial`**: then every automorphism of `A` acts trivially on `MmodKum A`;
* **`Mmod.toKum`**: the Kummer map from `M^⊛_mod(†D^⊚)` of `Global/Mod.lean` (the invariants
  `(F̄^×)^{π₁(C_{F_mod})}`) to `MmodKum A`, natural in `A` (`Mmod.toKum_map`) and compatible with
  the identifications with `F_mod^×` (`Mmod.kumFmod_toKum`).

## What is model data here

The ambient `H¹(π₁(†D^⊛), Ẑ(1))`, the transport along `†D^⊚ ≌ B(π₁(C̲_K))⁰` and the action of
`N(π₁(C̲_K))` are group-theoretic. The **subset** of Kummer classes of `F_mod^×` is the model's
(the image of `kummerZHat` of `F_mod ⊆ F̄`); its group-theoretic characterisation is [AbsTopIII]
Thm 1.9 (d), (e) (for the function field: `Reconstruction/Thm19/RecFunctionField.lean`), which is
not applied to an abstract profinite group here. The transport invariance `kumFmod_map` does not
depend on that characterisation (it holds by construction); `conjSMul_eq` makes the reading
independent of the identification.
-/

noncomputable section

open CategoryTheory KummerTheory Iut.Frobenioid Iut.Multiradial.Theater Iut.Multiradial.PrimeStrip

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Global


/-! ### `Ẑ(1)` as a `Q`-module through `Q → Gal(Ω/K)` -/

section Abstract

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (pr : Q →* (Ω ≃ₐ[K] Ω))

/-- **`Ẑ(1) = lim_n μ_n(Ω)` with `Q` acting through `pr : Q → Gal(Ω/K)`.** -/
def Coef (_pr : Q →* (Ω ≃ₐ[K] Ω)) : Type := ZHatOne K Ω

instance : CommGroup (Coef pr) := inferInstanceAs (CommGroup (ZHatOne K Ω))

instance : TopologicalSpace (Coef pr) := inferInstanceAs (TopologicalSpace (ZHatOne K Ω))

instance : IsTopologicalGroup (Coef pr) := inferInstanceAs (IsTopologicalGroup (ZHatOne K Ω))

instance : MulDistribMulAction Q (Coef pr) := MulDistribMulAction.compHom (ZHatOne K Ω) pr

instance : ContinuousConstSMul Q (Coef pr) where
  continuous_const_smul q := by
    change Continuous fun x : ZHatOne K Ω => (pr q • x : ZHatOne K Ω)
    apply continuous_induced_rng.2
    change Continuous fun x : ZHatOne K Ω => fun i => pr q • (x : ∀ i : KummerIndex K, Mu i.n Ω) i
    exact continuous_pi fun i =>
      continuous_of_discreteTopology.comp ((continuous_apply i).comp continuous_subtype_val)

/-- **`H¹_cont(Q, Ẑ(1))`.** -/
abbrev HQ : Type := ContH1 Q (Coef pr)

/-- `Ẑ(1) → Coef pr` (the identity). -/
def toCoef : ZHatOne K Ω →* Coef pr := MonoidHom.id _

lemma continuous_toCoef : Continuous (toCoef pr) := continuous_id

variable {pr}

/-- **Inflation** `H¹(Gal(Ω/K), Ẑ(1)) → H¹(Q, Ẑ(1))` along `pr`. -/
def infl (hpr : Continuous pr) : ContH1 (Ω ≃ₐ[K] Ω) (ZHatOne K Ω) →* HQ pr :=
  ContH1.map pr hpr (toCoef pr) (continuous_toCoef pr) fun _ _ => rfl

/-- **Inflation along a surjection is injective** (inflation-restriction). -/
theorem infl_injective (hpr : Continuous pr) (hsurj : Function.Surjective pr) :
    Function.Injective (infl hpr) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using ContH1.induction_on with
  | h c =>
    rw [infl, ContH1.map_mk, ContH1.mk_eq_one_iff] at hx
    obtain ⟨m, hm⟩ := hx
    rw [ContH1.mk_eq_one_iff]
    refine ⟨m, fun σ => ?_⟩
    obtain ⟨g, rfl⟩ := hsurj σ
    exact hm g

variable [IsGalois K Ω] [IsSepClosed Ω]

/-- **The Kummer map `K^× → H¹(Q, Ẑ(1))`**: the Kummer class in `H¹(Gal(Ω/K), Ẑ(1))`
(`kummerZHat`), inflated along `pr`. -/
def kummerQ (hpr : Continuous pr) : Kˣ →* HQ pr := (infl hpr).comp (kummerZHat K Ω)

/-- **The Kummer map is injective** for `K` Kummer-faithful (`⋂_n (K^×)^n = 1`, e.g. a number
field) and `pr` surjective. -/
theorem kummerQ_injective [CharZero K] (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (hK : IsKummerFaithfulGm K) : Function.Injective (kummerQ hpr) :=
  (infl_injective hpr hsurj).comp ((kummerZHat_injective_iff K Ω).2 hK)

end Abstract

/-! ### The conjugation action on `H¹(Q, Ẑ(1))` is trivial -/

section Shell

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {pr : Q →* (Ω ≃ₐ[K] Ω)}

/-- **A subgroup `N ≤ Q`, acting on `H¹(Q, Ẑ(1))` by conjugation of the pair, acts trivially**
(inner automorphisms act trivially on cohomology, `ContH1.conjSMul_eq`). -/
theorem trivialAction_HQ (N : Subgroup Q) : HShell.TrivialAction N (HQ pr) :=
  fun γ x => ContH1.conjSMul_eq (γ : Q) x

variable {G : Type} [Group G] [TopologicalSpace G] {N : Subgroup Q} {ρ : N →* MulAut G}
  {hρ : ∀ h, Continuous (ρ h)} {X Y Z : Type} [Category.{0} X] [Category.{0} Y] [Category.{0} Z]

variable (ρ hρ) in
/-- **The reading of an element of `H¹(Q, Ẑ(1))` on `X`** without reference to the
identification: well defined because the conjugation action is trivial (`trivialAction_HQ`). -/
def projH : HShell ρ hρ (HQ pr) X → HQ pr := HShell.proj (trivialAction_HQ N)

@[simp] lemma projH_mk (e : X ≌ OrbitObj G) (x : HQ pr) :
    projH ρ hρ (HShell.mk e x : HShell ρ hρ (HQ pr) X) = x := rfl

/-- **`projH` is compatible with the transport along every class of equivalences.** -/
theorem projH_map (c : CatIsom X Y) (s : HShell ρ hρ (HQ pr) X) :
    projH ρ hρ (HShell.map c s) = projH ρ hρ s :=
  HShell.proj_map _ c s

variable [IsGalois K Ω] [IsSepClosed Ω]

variable (ρ hρ X) in
/-- **The Kummer classes read on `X`**: the classes `[(e, κ(a))]`, `a ∈ K^×`. -/
def kumSet (hpr : Continuous pr) : Set (HShell ρ hρ (HQ pr) X) :=
  {s | ∃ (e : X ≌ OrbitObj G) (a : Kˣ), s = HShell.mk e (kummerQ hpr a)}

theorem mem_kumSet_iff (hpr : Continuous pr) (s : HShell ρ hρ (HQ pr) X) :
    s ∈ kumSet ρ hρ X hpr ↔ projH ρ hρ s ∈ Set.range (kummerQ hpr) := by
  constructor
  · rintro ⟨e, a, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, ha⟩
    obtain ⟨e, x, rfl⟩ := HShell.mk_surjective s
    obtain rfl : x = kummerQ hpr a := ha.symm
    exact ⟨e, a, rfl⟩

/-- **The transport along every class of equivalences preserves the Kummer classes.** -/
theorem kumSet_map (hpr : Continuous pr) (c : CatIsom X Y) {s : HShell ρ hρ (HQ pr) X}
    (hs : s ∈ kumSet ρ hρ X hpr) : HShell.map c s ∈ kumSet ρ hρ Y hpr := by
  rw [mem_kumSet_iff] at hs ⊢
  rwa [projH_map]

variable [CharZero K]

/-- **The element of `K^×` whose Kummer class an element of `kumSet` is.** -/
def kumOf (hpr : Continuous pr) (hsurj : Function.Surjective pr) (hK : IsKummerFaithfulGm K)
    (s : kumSet ρ hρ X hpr) : Kˣ :=
  (MonoidHom.ofInjective (kummerQ_injective hpr hsurj hK)).symm
    ⟨projH ρ hρ (s : HShell ρ hρ (HQ pr) X), (mem_kumSet_iff hpr _).1 s.2⟩

theorem kummerQ_kumOf (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (hK : IsKummerFaithfulGm K) (s : kumSet ρ hρ X hpr) :
    kummerQ hpr (kumOf hpr hsurj hK s) = projH ρ hρ (s : HShell ρ hρ (HQ pr) X) := by
  have := (MonoidHom.ofInjective (kummerQ_injective hpr hsurj hK)).apply_symm_apply
    ⟨projH ρ hρ (s : HShell ρ hρ (HQ pr) X), (mem_kumSet_iff hpr _).1 s.2⟩
  exact congrArg Subtype.val this

theorem kumOf_eq_iff (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (hK : IsKummerFaithfulGm K) (s : kumSet ρ hρ X hpr) (a : Kˣ) :
    kumOf hpr hsurj hK s = a ↔ projH ρ hρ (s : HShell ρ hρ (HQ pr) X) = kummerQ hpr a := by
  constructor
  · rintro rfl
    exact (kummerQ_kumOf hpr hsurj hK s).symm
  · intro h
    apply kummerQ_injective hpr hsurj hK
    rw [kummerQ_kumOf, h]

@[simp] theorem kumOf_mk (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (hK : IsKummerFaithfulGm K) (e : X ≌ OrbitObj G) (a : Kˣ) :
    kumOf hpr hsurj hK (⟨HShell.mk e (kummerQ hpr a), e, a, rfl⟩ : kumSet ρ hρ X hpr) = a :=
  (kumOf_eq_iff hpr hsurj hK _ a).2 rfl

/-- **Transport invariance of the Kummer reading** (by construction; `projH` well defined by
`conjSMul_eq`): compatible with the transport along every class of equivalences. -/
theorem kumOf_map (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (hK : IsKummerFaithfulGm K) (c : CatIsom X Y) (s : kumSet ρ hρ X hpr) :
    kumOf hpr hsurj hK ⟨HShell.map c s, kumSet_map (ρ := ρ) (hρ := hρ) hpr c s.2⟩ =
      kumOf hpr hsurj hK s := by
  rw [kumOf_eq_iff]
  change projH ρ hρ (HShell.map c (s : HShell ρ hρ (HQ pr) X)) = _
  rw [projH_map, kummerQ_kumOf]

/-- **`kumOf` is surjective** as soon as `X` admits an identification with `B(G)⁰`. -/
theorem kumOf_surjective (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (hK : IsKummerFaithfulGm K) (hne : Nonempty (X ≌ OrbitObj G)) :
    Function.Surjective (kumOf (ρ := ρ) (hρ := hρ) (X := X) hpr hsurj hK) := fun a =>
  ⟨⟨HShell.mk hne.some (kummerQ hpr a), hne.some, a, rfl⟩, kumOf_mk hpr hsurj hK _ a⟩

/-- **`kumOf` is a bijection** if `X` admits an identification with `B(G)⁰` and any two such
identifications are related through `ρ` (`HShell.AllRelated`). -/
theorem kumOf_bijective (hpr : Continuous pr) (hsurj : Function.Surjective pr)
    (hK : IsKummerFaithfulGm K) (hX : HShell.AllRelated ρ hρ X)
    (hne : Nonempty (X ≌ OrbitObj G)) :
    Function.Bijective (kumOf (ρ := ρ) (hρ := hρ) (X := X) hpr hsurj hK) := by
  constructor
  · intro s t hst
    apply Subtype.ext
    apply HShell.proj_injective (trivialAction_HQ N) hX
    change projH ρ hρ (s : HShell ρ hρ (HQ pr) X) = projH ρ hρ (t : HShell ρ hρ (HQ pr) X)
    rw [← kummerQ_kumOf hpr hsurj hK s, ← kummerQ_kumOf hpr hsurj hK t, hst]
  · exact kumOf_surjective hpr hsurj hK hne

end Shell

/-! ### Change of datum in the contracted product -/

namespace HShell

variable {G : Type} [Group G] [TopologicalSpace G] {H : Type} [Group H] {ρ : H →* MulAut G}
  {hρ : ∀ h, Continuous (ρ h)} {S S' : Type} [MulAction H S] [MulAction H S']
  {X Y : Type} [Category.{0} X] [Category.{0} Y]

/-- **An `H`-equivariant map of data induces a map of contracted products**,
`[(e, x)] ↦ [(e, f x)]`. -/
def mapDatum (f : S → S') (hf : ∀ (h : H) x, f (h • x) = h • f x) :
    HShell ρ hρ S X → HShell ρ hρ S' X :=
  Quotient.map (sa := HShell.setoid ρ hρ S X) (sb := HShell.setoid ρ hρ S' X)
    (fun a => (a.1, f a.2)) fun _ _ ⟨h, hi, hx⟩ => ⟨h, hi, by rw [hx]; exact hf h _⟩

@[simp] theorem mapDatum_mk (f : S → S') (hf : ∀ (h : H) x, f (h • x) = h • f x)
    (e : X ≌ OrbitObj G) (x : S) :
    mapDatum (ρ := ρ) (hρ := hρ) f hf (mk e x : HShell ρ hρ S X) = mk e (f x) := rfl

/-- `mapDatum` commutes with the transport along classes of equivalences. -/
theorem mapDatum_map (f : S → S') (hf : ∀ (h : H) x, f (h • x) = h • f x) (c : CatIsom X Y)
    (s : HShell ρ hρ S X) : mapDatum f hf (map c s) = map c (mapDatum f hf s) := by
  obtain ⟨g, rfl⟩ := CatIsom.mk_surjective c
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rfl

theorem proj_mapDatum (f : S → S') (hf : ∀ (h : H) x, f (h • x) = h • f x)
    (hS : TrivialAction H S) (hS' : TrivialAction H S') (s : HShell ρ hρ S X) :
    proj hS' (mapDatum f hf s) = f (proj hS s) := by
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rfl

end HShell

/-! ### At the initial Θ-data `D` -/

section Theta

open Iut.HodgeTheater Iut.Frobenioid Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.Thm19
  Belyi.Anabelian

variable (D : InitialThetaData.{0})

/-- **`H¹(π₁(C_{F_mod}), Ẑ(1))`** (`π₁(C_{F_mod}) = π₁(†D^⊛)`, acting on `Ẑ(1) = lim μ_n(F̄)`
through `π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)`). -/
abbrev HMod : Type := HQ (piCmodPr D)

/-- **The Kummer map `F_mod^× → H¹(π₁(C_{F_mod}), Ẑ(1))`.** -/
def kummerMod : (Fmod D)ˣ →* HMod D := kummerQ (continuous_piCmodPr D)

lemma isKummerFaithfulGm_Fmod : IsKummerFaithfulGm (Fmod D) :=
  (NumberField.isTorallyKummerFaithful (Fmod D)).isKummerFaithfulGm

/-- **The Kummer map of `F_mod` is injective** (unconditional: `F_mod` is a number field, and
inflation along `π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)` is injective). -/
theorem kummerMod_injective : Function.Injective (kummerMod D) :=
  kummerQ_injective (continuous_piCmodPr D) (piCmodPr_surjective D) (isKummerFaithfulGm_Fmod D)

/-- **`H¹(π₁(†D^⊛), Ẑ(1))` read on the `D^⊚` `A`**: the contracted product of the identifications
`A ≌ B(π₁(C̲_K))⁰` with `H¹(π₁(C_{F_mod}), Ẑ(1))` over `N(π₁(C̲_K))`, acting on `π₁(C̲_K)` by
conjugation and on `H¹` by conjugation of the pair `π₁(C_{F_mod}) ↷ Ẑ(1)`. -/
def MmodEt (A : DCircCat D) : Type :=
  HShell (conjCK D) (continuous_conjCK D) (HMod D) A.C

/-- **`H¹(π₁(†D^⊛), Ẑ(1))` as a functor of the `D^⊚`.** -/
def MmodEtFunctor : DCircCat D ⥤ Type where
  obj A := MmodEt D A
  map {A B} a := TypeCat.ofHom (HShell.map (X := A.C) (Y := B.C) a)
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro s
    exact HShell.map_refl_apply s
  map_comp {A B E} a b := by
    apply ConcreteCategory.hom_ext
    intro s
    exact HShell.map_trans_apply a b s

/-- **The étale-like `M^⊛_mod(†D^⊚)`** (IUT I, Example 5.1 (v)): the Kummer classes of `F_mod^×`
in `H¹(π₁(†D^⊛), Ẑ(1))`, read on `A`. -/
def MmodKum (A : DCircCat D) : Set (MmodEt D A) :=
  kumSet (conjCK D) (continuous_conjCK D) A.C (continuous_piCmodPr D)

variable {D}

theorem MmodKum_map {A B : DCircCat D} (a : A ⟶ B) {s : MmodEt D A} (hs : s ∈ MmodKum D A) :
    HShell.map (X := A.C) (Y := B.C) a s ∈ MmodKum D B :=
  kumSet_map (X := A.C) (Y := B.C) _ a hs

variable (D) in
/-- **The étale-like `M^⊛_mod` as a functor of the `D^⊚`.** -/
def MmodKumFunctor : DCircCat D ⥤ Type where
  obj A := MmodKum D A
  map {A B} a := TypeCat.ofHom fun s =>
    ⟨HShell.map (X := A.C) (Y := B.C) a (s : MmodEt D A), MmodKum_map a s.2⟩
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (HShell.map_refl_apply (s : MmodEt D A))
  map_comp {A B E} a b := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (HShell.map_trans_apply a b (s : MmodEt D A))

/-- **The element of `F_mod^×` with a given Kummer class in `M^⊛_mod(†D^⊚)`.** -/
def kumFmod (A : DCircCat D) (s : MmodKum D A) : (Fmod D)ˣ :=
  kumOf (X := A.C) (continuous_piCmodPr D) (piCmodPr_surjective D) (isKummerFaithfulGm_Fmod D) s

theorem kummerMod_kumFmod (A : DCircCat D) (s : MmodKum D A) :
    kummerMod D (kumFmod A s) =
      projH (conjCK D) (continuous_conjCK D) (X := A.C) (s : MmodEt D A) :=
  kummerQ_kumOf _ _ _ s

/-- **Transport invariance of `F_mod^×` (cf. IUT I, Example 5.1 (v); IUT III, Theorem 3.11
(iii)(d), at the level of `D^⊚`s)**: for every isomorphism `a : A ⟶ B` of `D^⊚`s, the element of
`F_mod^×` underlying a Kummer class is unchanged by the transport along `a`. This holds by
construction (`HShell.map` leaves the datum unchanged), as `Mmod.proj_map`; `ContH1.conjSMul_eq`
(inner automorphisms act trivially on `H¹`) only makes `projH` well defined. It is not a proof of
coricity for a `π₁(†D^⊛)` reconstructed from the abstract `D^⊚`. -/
theorem kumFmod_map {A B : DCircCat D} (a : A ⟶ B) (s : MmodKum D A) :
    kumFmod B ⟨HShell.map (X := A.C) (Y := B.C) a (s : MmodEt D A), MmodKum_map a s.2⟩ =
      kumFmod A s :=
  kumOf_map (X := A.C) (Y := B.C) (continuous_piCmodPr D)
    (piCmodPr_surjective D) (isKummerFaithfulGm_Fmod D) a s

/-- Every element of `F_mod^×` has its Kummer class in `M^⊛_mod(†D^⊚)` (unconditional). -/
theorem kumFmod_surjective (A : DCircCat D) : Function.Surjective (kumFmod A) :=
  kumOf_surjective (X := A.C) (continuous_piCmodPr D)
    (piCmodPr_surjective D) (isKummerFaithfulGm_Fmod D) A.equiv_model

/-- **`M^⊛_mod(†D^⊚) ≅ F_mod^×` through Kummer classes**, given the named Phase I inputs of
`Mmod.allRelated` (`hEl` = [AbsTopI] Thm 1.7 (iii), `hDGC` = [LocAn] Thm A, `hS` derived from
`hDGC`, `hj` the `j`-condition of IUT I, Def 3.1): every automorphism of `π₁(C̲_K)` extends to an
inner automorphism of `π₁(†D^⊛)`. -/
def kumFmodEquiv (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (A : DCircCat D) :
    MmodKum D A ≃ (Fmod D)ˣ :=
  Equiv.ofBijective (kumFmod A)
    (kumOf_bijective (continuous_piCmodPr D) (piCmodPr_surjective D)
      (isKummerFaithfulGm_Fmod D) (Mmod.allRelated hEl hS hDGC hj A) A.equiv_model)

/-- **Every automorphism of a `D^⊚` acts trivially on `M^⊛_mod(†D^⊚)`** (given the Phase I inputs
of `kumFmodEquiv`). -/
theorem aut_trivial (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) {A : DCircCat D} (a : A ⟶ A)
    (s : MmodKum D A) :
    (⟨HShell.map (X := A.C) (Y := A.C) a (s : MmodEt D A), MmodKum_map a s.2⟩ : MmodKum D A) = s :=
  (kumOf_bijective (X := A.C) (continuous_piCmodPr D) (piCmodPr_surjective D)
    (isKummerFaithfulGm_Fmod D) (Mmod.allRelated hEl hS hDGC hj A) A.equiv_model).1
    (kumFmod_map a s)

/-! ### Comparison with the invariant model `M^⊛_mod(†D^⊚)` of `Global/Mod.lean` -/

namespace Mmod

/-- The Kummer map on the invariants `(F̄^×)^{π₁(C_{F_mod})} ≅ F_mod^×`. -/
def kumDatum (x : MmodModel D) : HMod D := kummerMod D ((mmodModelEquiv D).symm x)

lemma kumDatum_equivariant (γ : normCK D) (x : MmodModel D) :
    kumDatum (γ • x) = γ • kumDatum x := by
  rw [show γ • x = x from invUnits.smul_eq (piCmodPr D) (γ : piCmod D) x]
  exact (trivialAction_HQ (normCK D) γ _).symm

/-- **The Kummer map `M^⊛_mod(†D^⊚) → H¹(π₁(†D^⊛), Ẑ(1))` read on `A`.** -/
def toEt (A : DCircCat D) : Mmod D A → MmodEt D A :=
  HShell.mapDatum (X := A.C) kumDatum kumDatum_equivariant

theorem toEt_mem (A : DCircCat D) (s : Mmod D A) : toEt A s ∈ MmodKum D A := by
  obtain ⟨e, x, rfl⟩ := HShell.mk_surjective s
  exact ⟨e, (mmodModelEquiv D).symm x, rfl⟩

/-- **The Kummer map from `M^⊛_mod(†D^⊚)` to its étale-like realisation.** -/
def toKum (A : DCircCat D) (s : Mmod D A) : MmodKum D A := ⟨toEt A s, toEt_mem A s⟩

/-- `toKum` is natural in the isomorphisms of `D^⊚`s. -/
theorem toKum_map {A B : DCircCat D} (a : A ⟶ B) (s : Mmod D A) :
    toKum B (HShell.map (X := A.C) (Y := B.C) a s) =
      ⟨HShell.map (X := A.C) (Y := B.C) a (toKum A s : MmodEt D A), MmodKum_map a (toKum A s).2⟩ :=
  Subtype.ext (HShell.mapDatum_map (X := A.C) (Y := B.C) kumDatum kumDatum_equivariant a s)

/-- `toKum` is compatible with the identifications with `F_mod^×`. -/
theorem kumFmod_toKum (A : DCircCat D) (s : Mmod D A) : kumFmod A (toKum A s) = toFmod A s := by
  apply kummerMod_injective D
  rw [kummerMod_kumFmod]
  obtain ⟨e, x, rfl⟩ := HShell.mk_surjective s
  rfl

end Mmod

end Theta

end Iut.Multiradial.Global
