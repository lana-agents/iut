/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Global.KummerOpen

/-!
# `π₁(†D^⊛)` as `Aut(π₁(†D^⊚))`, its `H¹(−, Ẑ(1))`, and the transport along isomorphisms of
`D^⊚`s (MR30 WP-C3)

**Paper.** IUT I, Example 5.1 (i) (`references/iut1.txt`): from `π₁(†D^⊚)` "one may construct
group-theoretically [...] a profinite group corresponding to "`C_{F_mod}`" [...] which contains
`π₁(†D^⊚)` as an open subgroup; write `†D^⊛` for `B(−)⁰` of this profinite group". Example 5.1 (v)
then reads `M^⊛_mod` as Kummer classes in cohomology modules `H¹(H, μ_Ẑ)` of open subgroups `H` of
`π₁(†D^⊛)`. The coricity of `F_mod` (IUT I, Example 5.1 (v); IUT III, Theorem 3.11 (iii)(d)) comes
down to the fact that an automorphism of `†D^⊚` acts on these data through an *inner* automorphism
of the pair `π₁(†D^⊛) ↷ μ_Ẑ`, and inner automorphisms act trivially on `H¹`.

**What WP-C2 did and what changes here.** In `Global/KummerMod.lean` (WP-C2) the datum is the
model `H¹(π₁(C_{F_mod}), Ẑ(1))` (`HMod D`, built from the algebro-geometric `π₁(C_{F_mod})`). The
transport along `a : A ⟶ B` is `HShell.map`, which leaves the datum unchanged, so `kumFmod_map` holds
by construction. Here:

1. **`π₁(†D^⊛)` is built group-theoretically from `Π = π₁(†D^⊚)`.** It is `AutStar Π`, the group of
   continuous automorphisms of `Π`, with `Π → Aut(Π)` the inner automorphisms (`innStar`). An
   isomorphism `φ : Π ≅ Π'` induces `Aut(Π) ≅ Aut(Π')`, `β ↦ φ β φ⁻¹` (`autCongr`). For `φ` an
   automorphism of `Π` this is conjugation by `φ ∈ Aut(Π)` (`autCongr_self`, **by definition**), so
   in this construction every automorphism of `Π` extends to an inner automorphism of `π₁(†D^⊛)` by
   construction of `Aut`, not by an anabelian theorem.
2. **The transport along `a : A ⟶ B` is a map of cohomology groups computed from `a`.**
   `sigmaOf a : Π ≃ₜ* Π` is reconstructed from `a` and the chosen identifications
   `A ≌ B(Π)⁰`, `B ≌ B(Π)⁰` (`chosenId`) by `orbitEquivRecon_profinite` ([Mzk2], Prop 3.2 for
   profinite groups, **proved** in `Theater/OuterHom.lean`). `transport a` is the map on
   `H¹(π₁(†D^⊛), Ẑ(1))` induced by the automorphism `(autCongr σ, σ·)` of the pair
   `π₁(†D^⊛) ↷ Ẑ(1)`, i.e. `ContH1.conjSMul σ`, a genuine transport of cocycles
   `c ↦ (g ↦ σ • c(σ⁻¹ g σ))`.
3. **Coricity is a theorem.** `transport_eq` says that `transport a` is the identity on `H¹`. It
   follows from `ContH1.conjSMul_eq` (inner automorphisms act trivially on cohomology, proved in
   `Global/InnerH1.lean`, Serre, *Galois Cohomology*, I.2.4). Hence `kumFmodStar_transport`: the
   element of `F_mod^×` underlying a Kummer class is unchanged by every transport.

**What each construction depends on** (honesty requirement (1) of WP-C3).
* `AutStar Π`, `innStar`, `autCongr`: only the topological group `Π`. Group theory, no
  hypotheses. *Deviation:* `AutStar Π` carries the **discrete** topology, so `H¹` here is the
  cohomology of the abstract group `Aut(Π)` (all cocycles are continuous). The paper uses the
  profinite topology and the direct limit over open subgroups. The Kummer classes inject in both
  cases. The congruence topology on `Aut(Π)` is **not done**.
* `sigmaOf a`: `a` and the chosen identifications `chosenId A`, `chosenId B`
  (`Classical.choice` of `A.equiv_model`). It is determined up to an inner automorphism of `Π`.
  The induced map on `H¹` does not depend on that choice, because it is the identity (`transport_eq`).
* `autStarEquiv`, `prStar` (**model data through Phase I**): the comparison
  `N(π₁(C̲_K)) ≅ Aut(π₁(C̲_K))` by conjugation. Injectivity holds with no hypothesis (`π₁(C_{F_mod})`
  is slim, `autStarHom_injective`). Surjectivity is `Theater.exists_normCK_eq`, i.e. the named
  Phase I inputs `hEl` ([AbsTopI] Thm 1.7 (iii)), `hDGC` ([LocAn] Thm A), `hS` (derived from
  `hDGC`, plan §3.1 row 4) and the condition `hj` on `D`. `prStar : Aut(Π) → Gal(F̄/F_mod)` is the
  composite with `π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)`. It defines the action of `π₁(†D^⊛)` on
  `Ẑ(1) = lim μ_n(F̄)`.
* **Not reconstructed (not done):** the cyclotome. The paper uses `μ^Θ_Ẑ(π₁(†D^⊚))` of [AbsTopIII]
  Thm 1.9 (b). Here the coefficients are the model `Ẑ(1)` of `F̄`, with the action through `prStar`
  (model data). The group-theoretic cyclotome `M_X = Hom(H²(Δ_X, Ẑ), Ẑ)` exists generically in
  `Reconstruction/Thm19/CycloIso.lean`, but `Δ_X` is not reconstructed from `Π` here.
* **Deviation (open subgroup):** `Aut(π₁(C̲_K)) ≅ N(π₁(C̲_K))` is an open subgroup of
  `π₁(C_{F_mod})`. It is not necessarily all of `π₁(C_{F_mod})`, which is the paper's `π₁(†D^⊛)`.
  Its image in `Gal(F̄/F_mod)` is open, which is enough for the injectivity of the Kummer map
  (`kummerStar_injective`, via `kummerQ_injective_of_isOpen`). Reaching `π₁(C_{F_mod})` itself would
  need `π₁(C_K)` from `π₁(C̲_K)`, after which `Iut.HodgeTheater.piCmodAutEquiv`
  (`π₁(C_{F_mod}) ≅ Aut(π₁(C_K))`) applies. This is **not done**.
* `kummerStar`: the inflation of the model Kummer class `kummerZHat` along `prStar`. The *set* of
  Kummer classes (`MmodStar`) is therefore model data through `prStar`, as in WP-C2. Its
  group-theoretic characterisation ([AbsTopIII] Thm 1.9 (d), (e)) is **not done**.

## Main results

* `kummerStar_injective`: `F_mod^× ↪ H¹(Aut(π₁(C̲_K)), Ẑ(1))` (needs only the Phase I inputs that
  define `prStar`);
* `transport_eq`, `transport_kummerStar`, `kumFmodStar_transport`: **coricity** (IUT I, Example
  5.1 (v); IUT III, Theorem 3.11 (iii)(d), at the level of `D^⊚`s), proved from
  `ContH1.conjSMul_eq` for the transport induced by `a`;
* `MmodStarFunctor : DCircCat D ⥤ Type`. Its functor laws hold because every transport is the
  identity (`transport_eq`);
* `resStar_kummerMod`: the restriction `H¹(π₁(C_{F_mod}), Ẑ(1)) → H¹(Aut(π₁(C̲_K)), Ẑ(1))` along
  `Aut(π₁(C̲_K)) ≅ N(π₁(C̲_K)) ⊆ π₁(C_{F_mod})` maps the Kummer classes of WP-C2 (`kummerMod`) to
  those of this file.
-/

noncomputable section

open CategoryTheory KummerTheory Iut.Frobenioid Iut.Multiradial.Theater Iut.Multiradial.PrimeStrip

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Global

/-! ### `Aut(Π)`, group-theoretically -/

section Aut

open Iut.HodgeTheater

variable (P : Type) [Group P] [TopologicalSpace P]

/-- **`Aut(Π)`**: the continuous automorphisms of a topological group `Π`, as a group, with the
discrete topology. For `Π = π₁(†D^⊚)` this is the group-theoretic `π₁(†D^⊛)` of WP-C3 (module
docstring; deviations: discrete topology; `N(π₁(C̲_K))` rather than `π₁(C_{F_mod})`). -/
def AutStar : Type := contAut P

instance : Group (AutStar P) := inferInstanceAs (Group (contAut P))

instance : TopologicalSpace (AutStar P) := ⊥

instance : DiscreteTopology (AutStar P) := ⟨rfl⟩

variable {P}

/-- A continuous automorphism as an element of `Aut(Π)`. -/
def AutStar.ofCont (σ : P ≃ₜ* P) : AutStar P :=
  ⟨σ.toMulEquiv, σ.continuous, σ.symm.continuous⟩

/-- The underlying automorphism. -/
def AutStar.toMulAut : AutStar P →* MulAut P := (contAut P).subtype

@[simp] lemma AutStar.toMulAut_ofCont (σ : P ≃ₜ* P) (x : P) :
    AutStar.toMulAut (AutStar.ofCont σ) x = σ x := rfl

/-- **Functoriality of `Aut`**: an isomorphism `φ : Π ≅ Π'` induces `Aut(Π) ≅ Aut(Π')`,
`β ↦ φ ∘ β ∘ φ⁻¹`. -/
def autCongr {P' : Type} [Group P'] [TopologicalSpace P'] (φ : P ≃ₜ* P') :
    AutStar P ≃* AutStar P' where
  toFun β := ⟨(φ.toMulEquiv.symm.trans (β.1 : P ≃* P)).trans φ.toMulEquiv,
    φ.continuous.comp (β.2.1.comp φ.symm.continuous),
    φ.continuous.comp (β.2.2.comp φ.symm.continuous)⟩
  invFun β := ⟨(φ.toMulEquiv.trans (β.1 : P' ≃* P')).trans φ.toMulEquiv.symm,
    φ.symm.continuous.comp (β.2.1.comp φ.continuous),
    φ.symm.continuous.comp (β.2.2.comp φ.continuous)⟩
  left_inv β := Subtype.ext (MulEquiv.ext fun x => by simp)
  right_inv β := Subtype.ext (MulEquiv.ext fun x => by simp)
  map_mul' β γ := Subtype.ext (MulEquiv.ext fun x => by
    change φ ((β.1 : P ≃* P) ((γ.1 : P ≃* P) x)) =
      φ ((β.1 : P ≃* P) (φ.symm (φ ((γ.1 : P ≃* P) (φ.symm (φ x))))))
    simp)

/-- **For an automorphism `σ` of `Π`, `Aut(σ)` is conjugation by `σ ∈ Aut(Π)`** — the extension of
`σ` to the group-theoretic `π₁(†D^⊛) = Aut(Π)` is *inner*. This holds **by definition** of `Aut`
(both sides are `β ↦ σ β σ⁻¹`); it is the reason why no anabelian input is needed for the
extension step in this construction. -/
theorem autCongr_self (σ : P ≃ₜ* P) (β : AutStar P) :
    autCongr σ β = AutStar.ofCont σ * β * (AutStar.ofCont σ)⁻¹ :=
  Subtype.ext (MulEquiv.ext fun _ => rfl)

/-- **The inner automorphisms `Π → Aut(Π)`.** -/
def innStar [IsTopologicalGroup P] : P →* AutStar P where
  toFun g := ⟨MulAut.conj g, by
      change Continuous fun x => g * x * g⁻¹
      fun_prop, by
      change Continuous fun x => g⁻¹ * x * g
      fun_prop⟩
  map_one' := Subtype.ext (map_one MulAut.conj)
  map_mul' g h := Subtype.ext (map_mul MulAut.conj g h)

end Aut

/-! ### At the initial Θ-data `D` -/

section Theta

open Iut.HodgeTheater Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.Thm19 Belyi.Anabelian

variable {D : InitialThetaData.{0}}

/-- `conjCK γ` is a continuous automorphism. -/
lemma continuous_conjCK_symm (γ : normCK D) : Continuous (conjCK D γ).symm := by
  have h := continuous_conjCK D γ⁻¹
  rwa [map_inv] at h

variable (D) in
/-- **Conjugation `N(π₁(C̲_K)) → Aut(π₁(C̲_K))`** (model side of the comparison). -/
def autStarHom : normCK D →* AutStar (PiCK D) where
  toFun γ := ⟨conjCK D γ, continuous_conjCK D γ, continuous_conjCK_symm γ⟩
  map_one' := Subtype.ext (map_one (conjCK D))
  map_mul' γ δ := Subtype.ext (map_mul (conjCK D) γ δ)

/-- **`N(π₁(C̲_K)) → Aut(π₁(C̲_K))` is injective** (no hypothesis: `π₁(C_{F_mod})` is slim,
`isSlim_piCmod`, and `π₁(C̲_K)` is open in it). -/
theorem autStarHom_injective : Function.Injective (autStarHom D) := by
  rw [injective_iff_map_eq_one]
  intro γ hγ
  have h : ∀ x, (γ : piCmod D) * iotaCK D x = iotaCK D x * (γ : piCmod D) := fun x => by
    have hx : conjCK D γ x = x := by
      have := congrArg (fun β : AutStar (PiCK D) => AutStar.toMulAut β x) hγ
      exact this
    have e := iotaCK_conjCK D γ x
    rw [hx] at e
    calc (γ : piCmod D) * iotaCK D x
        = (γ : piCmod D) * iotaCK D x * (γ : piCmod D)⁻¹ * (γ : piCmod D) := by group
      _ = iotaCK D x * (γ : piCmod D) := by rw [← e]
  exact Subtype.ext (CurvesJacobian.Cusp.eq_one_of_commute_open₄ (isSlim_piCmod D) (iotaCK D)
    (isOpenEmbedding_iotaCK D).isOpen_range (U := ⊤) isOpen_univ fun u _ => h u)

/-- The inner automorphism by `x ∈ π₁(C̲_K)` comes from `ι(x) ∈ N(π₁(C̲_K))`. -/
lemma autStarHom_iotaCK (x : PiCK D) :
    autStarHom D ⟨iotaCK D x, Subgroup.le_normalizer ⟨x, rfl⟩⟩ = innStar x := by
  apply Subtype.ext
  apply MulEquiv.ext
  intro y
  apply (isOpenEmbedding_iotaCK D).injective
  change iotaCK D (conjCK D _ y) = iotaCK D (x * y * x⁻¹)
  rw [iotaCK_conjCK, map_mul, map_mul, map_inv]

variable (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
  (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
  (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
  (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))

/-- **`N(π₁(C̲_K)) ≅ Aut(π₁(C̲_K))`** (model data through Phase I): injective with no hypothesis
(`autStarHom_injective`); surjective by `Theater.exists_normCK_eq`, with the named Phase I inputs
`hEl` ([AbsTopI] Thm 1.7 (iii)), `hDGC` ([LocAn] Thm A), `hS` (derived from `hDGC`) and the
condition `hj` on `D`. -/
def autStarEquiv : normCK D ≃* AutStar (PiCK D) :=
  MulEquiv.ofBijective (autStarHom D) ⟨autStarHom_injective, fun β => by
    obtain ⟨γ, hγ⟩ := exists_normCK_eq D hEl hS hDGC hj
      ⟨(β.1 : PiCK D ≃* PiCK D), β.2.1, β.2.2⟩
    exact ⟨γ, Subtype.ext (MulEquiv.ext hγ)⟩⟩

/-- **`π₁(†D^⊛) = Aut(π₁(C̲_K)) → Gal(F̄/F_mod)`** (model data through Phase I): the inverse of
`autStarEquiv`, followed by `N(π₁(C̲_K)) ⊆ π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)`. It gives the action of
`π₁(†D^⊛)` on `Ẑ(1) = lim μ_n(F̄)`. -/
def prStar : AutStar (PiCK D) →* GalG (Fmod D) D.Fbar :=
  (piCmodPr D).comp ((normCK D).subtype.comp (autStarEquiv hEl hS hDGC hj).symm.toMonoidHom)

lemma continuous_prStar : Continuous (prStar hEl hS hDGC hj) := continuous_of_discreteTopology

lemma prStar_innStar (x : PiCK D) : prStar hEl hS hDGC hj (innStar x) = piCmodPr D (iotaCK D x) := by
  rw [← autStarHom_iotaCK]
  change piCmodPr D ((autStarEquiv hEl hS hDGC hj).symm (autStarEquiv hEl hS hDGC hj _) : piCmod D) = _
  rw [MulEquiv.symm_apply_apply]

/-- **The image of `π₁(†D^⊛)` in `Gal(F̄/F_mod)` is open**: it contains the image of the open
subgroup `π₁(C̲_K)` of the compact group `π₁(C_{F_mod})`. -/
theorem isOpen_range_prStar :
    IsOpen ((prStar hEl hS hDGC hj).range : Set (GalG (Fmod D) D.Fbar)) := by
  refine Subgroup.isOpen_mono (H₁ := ((iotaCK D).toMonoidHom.range).map (piCmodPr D)) ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨innStar x, prStar_innStar hEl hS hDGC hj x⟩
  · exact isOpen_map_of_isOpen (piCmodPr D) (continuous_piCmodPr D) (piCmodPr_surjective D) _
      (isOpenEmbedding_iotaCK D).isOpen_range

/-- **`H¹(π₁(†D^⊛), Ẑ(1))`** with `π₁(†D^⊛) = Aut(π₁(C̲_K))` acting on `Ẑ(1) = lim μ_n(F̄)` through
`prStar`. -/
abbrev HStar : Type := HQ (prStar hEl hS hDGC hj)

/-- **The Kummer map `F_mod^× → H¹(π₁(†D^⊛), Ẑ(1))`**: the Kummer class `kummerZHat`, inflated
along `prStar` (model Kummer classes, see the module docstring). -/
def kummerStar : (Fmod D)ˣ →* HStar hEl hS hDGC hj := kummerQ (continuous_prStar hEl hS hDGC hj)

/-- **The Kummer map into `H¹(Aut(π₁(C̲_K)), Ẑ(1))` is injective** (`F_mod` is a number field and
the image of `prStar` is open, `kummerQ_injective_of_isOpen`). -/
theorem kummerStar_injective : Function.Injective (kummerStar hEl hS hDGC hj) :=
  kummerQ_injective_of_isOpen _ (isOpen_range_prStar hEl hS hDGC hj)

/-! ### Transport along isomorphisms of `D^⊚`s -/

variable (D) in
/-- **The chosen identification `A ≌ B(π₁(C̲_K))⁰`** of a `D^⊚` (`Classical.choice`). The data of
this file are read on `A` through it. Any other identification differs from it by an automorphism
of `π₁(C̲_K)` (`orbitEquivRecon_profinite`), which acts trivially on `H¹` (`transport_eq`). -/
def chosenId (A : DCircCat D) : A.C ≌ dCircModel D := A.equiv_model.some

/-- **The automorphism `σ_a` of `π₁(C̲_K)` induced by an isomorphism `a : A ⟶ B` of `D^⊚`s**:
`chosenId B ∘ a ∘ (chosenId A)⁻¹` is a self-equivalence of `B(π₁(C̲_K))⁰`, hence isomorphic to
`σ_*` for some continuous automorphism `σ` (`orbitEquivRecon_profinite`, [Mzk2] Prop 3.2,
**proved**). `σ_a` is determined up to an inner automorphism (`conj_of_isoFunctor_iso`). Depends on
`a` (through a representative equivalence) and on `chosenId A`, `chosenId B`. -/
def sigmaOf {A B : DCircCat D} (a : A ⟶ B) : PiCK D ≃ₜ* PiCK D :=
  (orbitEquivRecon_profinite (PiCK D) (PiCK D)
    (((chosenId D A).symm.trans (Quotient.out (s := equivSetoid A.C B.C) a)).trans
      (chosenId D B))).choose

lemma sigmaOf_spec {A B : DCircCat D} (a : A ⟶ B) :
    Nonempty ((((chosenId D A).symm.trans (Quotient.out (s := equivSetoid A.C B.C) a)).trans
      (chosenId D B)).functor ≅ OrbitObj.isoFunctor (sigmaOf a)) :=
  (orbitEquivRecon_profinite (PiCK D) (PiCK D)
    (((chosenId D A).symm.trans (Quotient.out (s := equivSetoid A.C B.C) a)).trans
      (chosenId D B))).choose_spec

/-- **The transport `H¹(π₁(†D^⊛)(A), Ẑ(1)) → H¹(π₁(†D^⊛)(B), Ẑ(1))` along `a : A ⟶ B`**: the map
induced by the automorphism of the pair `π₁(†D^⊛) ↷ Ẑ(1)` that extends `σ_a`. On
`π₁(†D^⊛) = Aut(π₁(C̲_K))` it is `Aut(σ_a)`, which is conjugation by `σ_a` (`autCongr_self`); on
`Ẑ(1)` it is the action of `σ_a ∈ π₁(†D^⊛)`. On cocycles: `c ↦ (g ↦ σ_a • c(σ_a⁻¹ g σ_a))`
(`ContH1.conjSMul`). -/
def transport {A B : DCircCat D} (a : A ⟶ B) : HStar hEl hS hDGC hj →* HStar hEl hS hDGC hj :=
  ContH1.conjSMul (AutStar.ofCont (sigmaOf a))

/-- **The transport along every isomorphism of `D^⊚`s is the identity on `H¹(π₁(†D^⊛), Ẑ(1))`**:
`σ_a` acts on the pair through an inner automorphism, and inner automorphisms act trivially on
`H¹` (`ContH1.conjSMul_eq`, a cocycle computation). -/
theorem transport_eq {A B : DCircCat D} (a : A ⟶ B) (x : HStar hEl hS hDGC hj) :
    transport hEl hS hDGC hj a x = x :=
  ContH1.conjSMul_eq _ x

/-- **Coricity of the Kummer classes of `F_mod^×`** (IUT I, Example 5.1 (v); IUT III, Theorem 3.11
(iii)(d), at the level of `D^⊚`s): the transport along every isomorphism `a : A ⟶ B` maps the
Kummer class of `f ∈ F_mod^×` read on `A` to the Kummer class of `f` read on `B`. -/
theorem transport_kummerStar {A B : DCircCat D} (a : A ⟶ B) (f : (Fmod D)ˣ) :
    transport hEl hS hDGC hj a (kummerStar hEl hS hDGC hj f) = kummerStar hEl hS hDGC hj f :=
  transport_eq hEl hS hDGC hj a _

/-- **The étale-like `M^⊛_mod`** in `H¹(π₁(†D^⊛), Ẑ(1))`: the Kummer classes of `F_mod^×`
(model data through `prStar`, see the module docstring). -/
def MmodStar : Set (HStar hEl hS hDGC hj) := Set.range (kummerStar hEl hS hDGC hj)

theorem transport_mem {A B : DCircCat D} (a : A ⟶ B) {x : HStar hEl hS hDGC hj}
    (hx : x ∈ MmodStar hEl hS hDGC hj) : transport hEl hS hDGC hj a x ∈ MmodStar hEl hS hDGC hj := by
  rwa [transport_eq]

/-- **The element of `F_mod^×` with a given Kummer class** (well defined by
`kummerStar_injective`). -/
def kumFmodStar : MmodStar hEl hS hDGC hj ≃ (Fmod D)ˣ :=
  (Equiv.ofInjective _ (kummerStar_injective hEl hS hDGC hj)).symm

theorem kummerStar_kumFmodStar (s : MmodStar hEl hS hDGC hj) :
    kummerStar hEl hS hDGC hj (kumFmodStar hEl hS hDGC hj s) = s := by
  have := (Equiv.ofInjective _ (kummerStar_injective hEl hS hDGC hj)).apply_symm_apply s
  exact congrArg Subtype.val this

/-- **Coricity of `F_mod^×`**: the element of `F_mod^×` underlying a Kummer class is unchanged by
the transport along every isomorphism of `D^⊚`s. Proved from `transport_eq`, i.e. from
`ContH1.conjSMul_eq` for the transport computed from `a`. -/
theorem kumFmodStar_transport {A B : DCircCat D} (a : A ⟶ B) (s : MmodStar hEl hS hDGC hj) :
    kumFmodStar hEl hS hDGC hj ⟨transport hEl hS hDGC hj a s, transport_mem hEl hS hDGC hj a s.2⟩ =
      kumFmodStar hEl hS hDGC hj s := by
  congr 1
  exact Subtype.ext (transport_eq hEl hS hDGC hj a s)

/-- **`M^⊛_mod` with the transports as a functor of the `D^⊚`.** The objects are the reading on `A`
through `chosenId A`. The functor laws hold because every transport is the identity
(`transport_eq`, a theorem). -/
def MmodStarFunctor : DCircCat D ⥤ Type where
  obj _ := MmodStar hEl hS hDGC hj
  map a := TypeCat.ofHom fun s => ⟨transport hEl hS hDGC hj a s, transport_mem hEl hS hDGC hj a s.2⟩
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (transport_eq hEl hS hDGC hj _ _)
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change transport hEl hS hDGC hj (a ≫ b) s =
      transport hEl hS hDGC hj b (transport hEl hS hDGC hj a s)
    rw [transport_eq, transport_eq, transport_eq]

/-! ### Comparison with WP-C2 -/

/-- **Restriction `H¹(π₁(C_{F_mod}), Ẑ(1)) → H¹(Aut(π₁(C̲_K)), Ẑ(1))`** along
`Aut(π₁(C̲_K)) ≅ N(π₁(C̲_K)) ⊆ π₁(C_{F_mod})`. -/
def resStar : HMod D →* HStar hEl hS hDGC hj :=
  ContH1.map ((normCK D).subtype.comp (autStarEquiv hEl hS hDGC hj).symm.toMonoidHom)
    continuous_of_discreteTopology (MonoidHom.id _) continuous_id fun _ _ => rfl

/-- **The restriction maps the Kummer classes of WP-C2 to those of this file.** -/
theorem resStar_kummerMod (f : (Fmod D)ˣ) :
    resStar hEl hS hDGC hj (kummerMod D f) = kummerStar hEl hS hDGC hj f := by
  obtain ⟨c, hc⟩ := ContH1.mk_surjective (kummerZHat (Fmod D) D.Fbar f)
  change resStar hEl hS hDGC hj (infl (continuous_piCmodPr D) (kummerZHat (Fmod D) D.Fbar f)) =
    infl (continuous_prStar hEl hS hDGC hj) (kummerZHat (Fmod D) D.Fbar f)
  rw [← hc]
  rfl

end Theta

end Iut.Multiradial.Global
