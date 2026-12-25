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
`π₁(†D^⊛)`. The coricity of `F_mod` (IUT I, Example 5.1 (v); IUT III, Theorem 3.11 (iii)(d))
requires, among other things, the fact that an automorphism of `†D^⊚` acts on these data through an
*inner* automorphism of the pair `π₁(†D^⊛) ↷ μ_Ẑ`, and inner automorphisms act trivially on `H¹`;
cyclotomic rigidity is needed as well.

**What WP-C2 did and what changes here.** In `Global/KummerMod.lean` (WP-C2) the datum is the
model `H¹(π₁(C_{F_mod}), Ẑ(1))` (`HMod D`, built from the algebro-geometric `π₁(C_{F_mod})`). The
transport along `a : A ⟶ B` is `HShell.map`, which leaves the datum unchanged, so `kumFmod_map`
holds by construction. Here:

1. **`π₁(†D^⊛)` is built group-theoretically from `Π = π₁(†D^⊚)`.** It is `AutStar Π`, the group of
   continuous automorphisms of `Π`, with `Π → Aut(Π)` the inner automorphisms (`innStar`). An
   isomorphism `φ : Π ≅ Π'` induces `Aut(Π) ≅ Aut(Π')`, `β ↦ φ β φ⁻¹` (`autCongr`). For `φ` an
   automorphism of `Π` this is conjugation by `φ ∈ Aut(Π)` (`autCongr_self`, **by definition**), so
   in this construction every automorphism of `Π` extends to an inner automorphism of `π₁(†D^⊛)` by
   construction of `Aut`, not by an anabelian theorem.
2. **The transport along `a : A ⟶ B`: what holds by construction.**
   `sigmaOf a : Π ≃ₜ* Π` is reconstructed from `a` and the chosen identifications
   `A ≌ B(Π)⁰`, `B ≌ B(Π)⁰` (`chosenId`; any identifications: `sigmaOfIds`) by
   `orbitEquivRecon_profinite` ([Mzk2], Prop 3.2 for profinite groups, **proved**:
   `Theater/OuterHom.lean`, `orbitEquivRecon_of_profinite`). `transport a` is the map on
   `H¹(π₁(†D^⊛), Ẑ(1))` induced by the automorphism `(autCongr σ, σ·)` of the pair
   `π₁(†D^⊛) ↷ Ẑ(1)`, i.e. `ContH1.conjSMul σ`, `c ↦ (g ↦ σ • c(σ⁻¹ g σ))`.
   **However `sigmaOfIds` enters no proof**: `transport_eq`, `transport_kummerStar` and
   `kumFmodStar_transport` hold with `σ_a` replaced by **any** element of `Aut(Π)`; their content
   is `ContH1.conjSMul_eq` (WP-C2). The reconstruction of `σ_a` from `a` is therefore not used.
   Moreover the coefficient leg `σ·` on the model `Ẑ(1)` is a **choice**. It fixes *by
   construction* the `Ẑ^×` indeterminacy that the paper removes by cyclotomic rigidity (IUT I,
   Ex 5.1 (v): the unique isomorphism of cyclotomes; [AbsTopIII], Thm 1.9). That reconstruction
   of the cyclotome is **not done** here. (WP-C5, `Global/CycloRigidStar.lean`: relative to the
   model Kummer classes, `σ·` is the *unique* Kummer-compatible leg over `conj σ`, by WP-C4's
   rigidity theorem; the cyclotome is still the model's.)
3. **What is claimed: transport invariance (inner by definition of `Aut`; model cyclotome).**
   `transport_eq` says that `transport a` is the identity on `H¹`. That the transport comes from
   an *inner* automorphism of the pair holds by definition (item 1); that inner automorphisms act
   trivially on `H¹` is the proved input (`ContH1.conjSMul_eq`, a cocycle computation in
   `Global/InnerH1.lean`; Serre, *Galois Cohomology*, I.2.4). Hence `kumFmodStar_transport`: the
   element of `F_mod^×` underlying a Kummer class is unchanged by every transport. This is **not**
   coricity in the paper's sense, which also depends on the cyclotome reconstruction. The Phase I
   inputs enter only through the action `prStar` of `π₁(†D^⊛)` on `Ẑ(1)` (and the open image
   needed for injectivity).

**What each construction depends on** (honesty requirement (1) of WP-C3).
* `AutStar Π`, `innStar`, `autCongr`: only the topological group `Π`. Group theory, no
  hypotheses. `AutStar Π` carries the **congruence topology** (`congrBasis`): the subgroups
  `U_N = {β : β(x) x⁻¹ ∈ N ∀ x}`, `N ≤ Π` open, form a basis of neighbourhoods of `1`; it is a
  topological group, Hausdorff for `Π` profinite (`AutStar.t2Space`). For `Π = π₁(C̲_K)` the
  comparison `N(π₁(C̲_K)) ≅ Aut(π₁(C̲_K))` is a homeomorphism (`continuous_autStarHom`, no
  hypothesis; `continuous_autStarEquiv_symm`, compact to Hausdorff), so `H¹` here is continuous
  cohomology of a profinite group. *Deviation:* the paper (IUT I, Example 5.1 (v)) uses the
  cohomology of all open subgroups of `π₁(†D^⊛)` (direct limit); here only the whole group,
  where the Kummer classes of `F_mod^×` live.
* `π₁(†D^⊚)` itself: represented by the profinite group `Π = π₁(C̲_K)` together with an
  identification `A ≌ B(Π)⁰`. This is how IUT I, §0 (`references/iut1.txt` l.1854–1863) defines
  `π₁(C⁰)`: a group with `C ≌ B(Π)⁰`, "up to inner automorphism", by [Mzk2]-type reconstruction.
  Here the comparison of two identifications is `orbitEquivRecon_profinite` (proved), and the
  ambiguity is an automorphism of `Π`, which acts trivially on `H¹(Aut(Π), Ẑ(1))`
  (`transportIds_eq`). *Not done:* a construction of `Π` from the category `A` alone, without a
  given identification (e.g. as the automorphism group of a fibre functor).
* `sigmaOfIds eA eB a`: `a` (through a representative equivalence) and the identifications
  `eA`, `eB`. It is determined up to an inner automorphism of `Π`. `sigmaOf a` is the instance at
  the chosen identifications `chosenId A`, `chosenId B` (`Classical.choice` of `A.equiv_model`).
  The induced map on `H¹` does not depend on these choices, because it is the identity for all of
  them (`transportIds_eq`, `transport_eq`).
* `autStarEquiv`, `prStar` (**model data through Phase I**): the comparison
  `N(π₁(C̲_K)) ≅ Aut(π₁(C̲_K))` by conjugation. Injectivity holds with no hypothesis
  (`π₁(C_{F_mod})` is slim, `autStarHom_injective`). Surjectivity is `Theater.exists_normCK_eq`,
  i.e. the named Phase I inputs `hEl` ([AbsTopI] Thm 1.7 (iii)), `hDGC` ([LocAn] Thm A), `hS`
  (derived from `hDGC`, plan §3.1 row 4) and the condition `hj` on `D`.
  `prStar : Aut(Π) → Gal(F̄/F_mod)` is the composite with `π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)`. It
  defines the action of `π₁(†D^⊛)` on `Ẑ(1) = lim μ_n(F̄)`.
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
* `transport_eq`, `transport_kummerStar`, `kumFmodStar_transport`: **transport invariance**,
  proved from `ContH1.conjSMul_eq`; it holds for any `σ ∈ Aut(Π)` in place of the transport
  induced by `a`, and for the model cyclotome `Ẑ(1)`; it is not the paper's coricity (IUT I,
  Example 5.1 (v); IUT III, Theorem 3.11 (iii)(d)), which needs the cyclotome reconstruction;
* `MmodStarFunctor : DCircCat D ⥤ Type`. Its functor laws hold because every transport is the
  identity (`transport_eq`);
* `continuous_autStarHom`, `continuous_prStar`: the congruence topology is the right one (the
  comparison with `N(π₁(C̲_K))` is a homeomorphism);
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
congruence topology (`congrBasis`). For `Π = π₁(†D^⊚)` this is the group-theoretic `π₁(†D^⊛)` of
WP-C3 (module docstring; deviation: `N(π₁(C̲_K))` rather than `π₁(C_{F_mod})`). -/
def AutStar : Type := contAut P

instance : Group (AutStar P) := inferInstanceAs (Group (contAut P))

variable {P}

/-- A continuous automorphism as an element of `Aut(Π)`. -/
def AutStar.ofCont (σ : P ≃ₜ* P) : AutStar P :=
  ⟨σ.toMulEquiv, σ.continuous, σ.symm.continuous⟩

/-- The underlying automorphism. -/
def AutStar.toMulAut : AutStar P →* MulAut P := (contAut P).subtype

@[simp] lemma AutStar.toMulAut_ofCont (σ : P ≃ₜ* P) (x : P) :
    AutStar.toMulAut (AutStar.ofCont σ) x = σ x := rfl

lemma AutStar.continuous_toMulAut (β : AutStar P) : Continuous (AutStar.toMulAut β) := β.2.1

/-! #### The congruence topology on `Aut(Π)` -/

variable (P) in
/-- **The congruence subgroup** `U_N = {β ∈ Aut(Π) : β(x) x⁻¹ ∈ N for all x ∈ Π}` of a subgroup
`N ≤ Π`. -/
def congrSub (N : Subgroup P) : Subgroup (AutStar P) where
  carrier := {β | ∀ x, AutStar.toMulAut β x * x⁻¹ ∈ N}
  one_mem' x := by
    rw [map_one, MulAut.one_apply, mul_inv_cancel]
    exact one_mem N
  mul_mem' {β γ} hβ hγ x := by
    have e : AutStar.toMulAut (β * γ) x * x⁻¹ =
        (AutStar.toMulAut β (AutStar.toMulAut γ x) * (AutStar.toMulAut γ x)⁻¹) *
          (AutStar.toMulAut γ x * x⁻¹) := by
      rw [map_mul, MulAut.mul_apply]
      group
    rw [e]
    exact mul_mem (hβ _) (hγ x)
  inv_mem' {β} hβ x := by
    set y := AutStar.toMulAut β⁻¹ x
    have hy : AutStar.toMulAut β y = x := by
      change AutStar.toMulAut β (AutStar.toMulAut β⁻¹ x) = x
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    have h := inv_mem (hβ y)
    rw [hy, mul_inv_rev, inv_inv] at h
    exact h

variable (P) in
/-- **The congruence filter basis** of `Aut(Π)`: the subgroups `U_N` for `N` an open subgroup of
`Π`. Conjugation by `β₀` maps `U_{β₀⁻¹(N)}` into `U_N`. -/
@[reducible] def congrBasis : GroupFilterBasis (AutStar P) where
  sets := {S | ∃ N : OpenSubgroup P, S = (congrSub P N.toSubgroup : Set (AutStar P))}
  nonempty := ⟨_, ⊤, rfl⟩
  inter_sets := by
    rintro _ _ ⟨N, rfl⟩ ⟨M, rfl⟩
    exact ⟨_, ⟨N ⊓ M, rfl⟩, fun β hβ => ⟨fun x => (hβ x).1, fun x => (hβ x).2⟩⟩
  one' := by
    rintro _ ⟨N, rfl⟩
    exact one_mem _
  mul' := by
    rintro _ ⟨N, rfl⟩
    refine ⟨_, ⟨N, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_mem ha hb
  inv' := by
    rintro _ ⟨N, rfl⟩
    exact ⟨_, ⟨N, rfl⟩, fun β hβ => inv_mem hβ⟩
  conj' := by
    intro β₀
    rintro _ ⟨N, rfl⟩
    refine ⟨_, ⟨N.comap (AutStar.toMulAut β₀).toMonoidHom β₀.continuous_toMulAut, rfl⟩,
      fun γ hγ x => ?_⟩
    set y := AutStar.toMulAut β₀⁻¹ x
    have hy : AutStar.toMulAut β₀ y = x := by
      change AutStar.toMulAut β₀ (AutStar.toMulAut β₀⁻¹ x) = x
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    have h : AutStar.toMulAut β₀ (AutStar.toMulAut γ y * y⁻¹) ∈ N := hγ y
    have e1 : AutStar.toMulAut (β₀ * γ * β₀⁻¹) x =
        AutStar.toMulAut β₀ (AutStar.toMulAut γ y) := rfl
    have e : AutStar.toMulAut (β₀ * γ * β₀⁻¹) x * x⁻¹ =
        AutStar.toMulAut β₀ (AutStar.toMulAut γ y * y⁻¹) := by
      rw [e1, map_mul, map_inv, hy]
    change AutStar.toMulAut (β₀ * γ * β₀⁻¹) x * x⁻¹ ∈ N
    rw [e]
    exact h

/-- **The congruence topology on `Aut(Π)`**: `U_N` (`N ≤ Π` open) is a basis of neighbourhoods of
`1`. -/
instance : TopologicalSpace (AutStar P) := (congrBasis P).topology

instance : IsTopologicalGroup (AutStar P) := (congrBasis P).isTopologicalGroup

/-- **A homomorphism into `Aut(Π)` is continuous** if the preimages of the congruence subgroups
`U_N` are neighbourhoods of `1`. -/
theorem AutStar.continuous_of_congrSub {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (f : G →* AutStar P)
    (h : ∀ N : OpenSubgroup P, f ⁻¹' (congrSub P N.toSubgroup : Set (AutStar P)) ∈ nhds 1) :
    Continuous f := by
  refine continuous_of_continuousAt_one f ?_
  rw [ContinuousAt, map_one, ((congrBasis P).nhds_one_hasBasis).tendsto_right_iff]
  rintro _ ⟨N, rfl⟩
  exact h N

/-- **`Aut(Π)` is Hausdorff for `Π` profinite**: an element of every `U_N` fixes every `x`, since
the open (normal) subgroups of `Π` intersect in `1`. -/
theorem AutStar.t2Space [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    [T2Space P] : T2Space (AutStar P) := by
  rw [(congrBasis P).t2Space_iff_sInter_subset rfl]
  intro β hβ
  have hx : ∀ x, AutStar.toMulAut β x = x := fun x => by
    have h1 : AutStar.toMulAut β x * x⁻¹ = 1 :=
      Iut.Frobenioid.OrbitObj.eq_one_of_forall_mem fun N =>
        hβ _ ⟨N.toOpenSubgroup, rfl⟩ x
    rwa [mul_inv_eq_one] at h1
  exact Set.mem_singleton_iff.2 (Subtype.ext (MulEquiv.ext hx))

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
    change φ ((β.1 : P ≃* P) ((γ.1 : P ≃* P) (φ.symm x))) =
      φ ((β.1 : P ≃* P) (φ.symm (φ ((γ.1 : P ≃* P) (φ.symm x)))))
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

/-- **Conjugation `N(π₁(C̲_K)) → Aut(π₁(C̲_K))` is continuous** for the congruence topology: for
`N ≤ π₁(C̲_K)` open, choose `M ⊆ N` open normal; conjugation by `ι(m)`, `m ∈ M`, lies in `U_N`
(`m x m⁻¹ x⁻¹ ∈ M`), and `ι(M) ∩ N(π₁(C̲_K))` is open. -/
theorem continuous_autStarHom : Continuous (autStarHom D) := by
  have hι := isOpenEmbedding_iotaCK D
  refine AutStar.continuous_of_congrSub _ fun N => ?_
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one N.isOpen
    (one_mem N)
  let S : Set (normCK D) := Subtype.val ⁻¹' (iotaCK D '' (M : Set (PiCK D)))
  have hS : IsOpen S :=
    (hι.isOpenMap _ M.isOpen).preimage continuous_subtype_val
  have h1 : (1 : normCK D) ∈ S := ⟨1, one_mem M, map_one (iotaCK D)⟩
  refine Filter.mem_of_superset (hS.mem_nhds h1) ?_
  rintro γ ⟨m, hm, hγ⟩ x
  have e : conjCK D γ x = m * x * m⁻¹ := by
    apply hι.injective
    rw [iotaCK_conjCK, ← hγ, map_mul, map_mul, map_inv]
  change conjCK D γ x * x⁻¹ ∈ N
  rw [e]
  have hmx : x * m⁻¹ * x⁻¹ ∈ M := M.isNormal'.conj_mem _ (inv_mem hm) x
  have : m * x * m⁻¹ * x⁻¹ ∈ M := by
    have := mul_mem hm hmx
    rwa [← mul_assoc, ← mul_assoc] at this
  exact hM this

/-- `N(π₁(C̲_K))` is compact: it is open (it contains the open subgroup `ι(π₁(C̲_K))`), hence
closed in the compact group `π₁(C_{F_mod})`. -/
instance : CompactSpace (normCK D) := by
  have ho : IsOpen (normCK D : Set (piCmod D)) :=
    Subgroup.isOpen_mono (H₁ := (iotaCK D).toMonoidHom.range)
      (fun _ hy => Subgroup.le_normalizer hy) (isOpenEmbedding_iotaCK D).isOpen_range
  exact isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ ho).isCompact

instance : T2Space (AutStar (PiCK D)) := AutStar.t2Space

/-! ### Transport along isomorphisms of `D^⊚`s, for any action on `Ẑ(1)` through `Gal(F̄/F_mod)`

The constructions and theorems of this part are stated for an arbitrary homomorphism
`pr : Aut(π₁(C̲_K)) → Gal(F̄/F_mod)`, the action of `π₁(†D^⊛)` on `Ẑ(1) = lim μ_n(F̄)`. They use
no hypothesis; injectivity of the Kummer map needs the image of `pr` to be open. The Phase I
instance is `prStar` below. -/

section Transport

variable (pr : AutStar (PiCK D) →* GalG (Fmod D) D.Fbar) (hc : Continuous pr)

/-- **`H¹(π₁(†D^⊛), Ẑ(1))`**, `π₁(†D^⊛) = Aut(π₁(C̲_K))` acting on `Ẑ(1) = lim μ_n(F̄)` through
`pr`. -/
abbrev HStar : Type := HQ pr

/-- **The Kummer map `F_mod^× → H¹(π₁(†D^⊛), Ẑ(1))`**: the Kummer class `kummerZHat`, inflated
along `pr` (model Kummer classes, see the module docstring). -/
def kummerStar : (Fmod D)ˣ →* HStar pr := kummerQ (pr := pr) hc

/-- **The Kummer map into `H¹(Aut(π₁(C̲_K)), Ẑ(1))` is injective** if the image of `pr` is open
(`F_mod` is a number field, `kummerQ_injective_of_isOpen`). -/
theorem kummerStar_injective (hpr : IsOpen (pr.range : Set (GalG (Fmod D) D.Fbar))) :
    Function.Injective (kummerStar pr hc) :=
  kummerQ_injective_of_isOpen _ hpr

variable (D) in
/-- **The chosen identification `A ≌ B(π₁(C̲_K))⁰`** of a `D^⊚` (`Classical.choice`). The data of
this file are read on `A` through it. Any other identification differs from it by an automorphism
of `π₁(C̲_K)` (`orbitEquivRecon_profinite`), which acts trivially on `H¹` (`transport_eq`). -/
def chosenId (A : DCircCat D) : A.C ≌ dCircModel D := A.equiv_model.some

/-- **The automorphism of `π₁(C̲_K)` induced by an isomorphism `a : A ⟶ B` of `D^⊚`s, read
through arbitrary identifications** `eA : A ≌ B(π₁(C̲_K))⁰`, `eB : B ≌ B(π₁(C̲_K))⁰`:
`eB ∘ a ∘ eA⁻¹` is a self-equivalence of `B(π₁(C̲_K))⁰`, hence isomorphic to `σ_*` for some
continuous automorphism `σ` (`orbitEquivRecon_profinite`, [Mzk2] Prop 3.2, **proved**). `σ` is
determined up to an inner automorphism (`conj_of_isoFunctor_iso`). Depends on `a` (through a
representative equivalence, `Quotient.out`), `eA` and `eB` only. This is the group-theoretic
content of "`π₁(†D^⊚)`, up to inner automorphism" (IUT I, §0, `references/iut1.txt`
l.1854–1863: "one can reconstruct [...] the topological group `Π`, up to inner automorphism,
category-theoretically from [...] `B^temp(Π)⁰`"). -/
def sigmaOfIds {A B : DCircCat D} (eA : A.C ≌ dCircModel D) (eB : B.C ≌ dCircModel D)
    (a : A ⟶ B) : PiCK D ≃ₜ* PiCK D :=
  (orbitEquivRecon_profinite D.orb.CKu.genuinePi1 D.orb.CKu.genuinePi1
    ((eA.symm.trans (Quotient.out (s := equivSetoid A.C B.C) a)).trans eB)).choose

lemma sigmaOfIds_spec {A B : DCircCat D} (eA : A.C ≌ dCircModel D) (eB : B.C ≌ dCircModel D)
    (a : A ⟶ B) :
    Nonempty (((eA.symm.trans (Quotient.out (s := equivSetoid A.C B.C) a)).trans eB).functor ≅
      OrbitObj.isoFunctor (sigmaOfIds eA eB a)) :=
  (orbitEquivRecon_profinite D.orb.CKu.genuinePi1 D.orb.CKu.genuinePi1
    ((eA.symm.trans (Quotient.out (s := equivSetoid A.C B.C) a)).trans eB)).choose_spec

/-- **The automorphism `σ_a` of `π₁(C̲_K)` induced by an isomorphism `a : A ⟶ B` of `D^⊚`s**,
read through the chosen identifications: `sigmaOfIds (chosenId A) (chosenId B) a` (by
definition). -/
def sigmaOf {A B : DCircCat D} (a : A ⟶ B) : PiCK D ≃ₜ* PiCK D :=
  sigmaOfIds (chosenId D A) (chosenId D B) a

lemma sigmaOf_spec {A B : DCircCat D} (a : A ⟶ B) :
    Nonempty ((((chosenId D A).symm.trans (Quotient.out (s := equivSetoid A.C B.C) a)).trans
      (chosenId D B)).functor ≅ OrbitObj.isoFunctor (sigmaOf a)) :=
  sigmaOfIds_spec _ _ a

/-- **The transport along `a : A ⟶ B`, read through arbitrary identifications `eA`, `eB`**: the
map on `H¹(π₁(†D^⊛), Ẑ(1))` induced by the automorphism `(Aut(σ), σ·)` of the pair
`π₁(†D^⊛) ↷ Ẑ(1)` for `σ = sigmaOfIds eA eB a` (`ContH1.conjSMul`; `Aut(σ)` is conjugation by
`σ`, `autCongr_self`). -/
def transportIds {A B : DCircCat D} (eA : A.C ≌ dCircModel D) (eB : B.C ≌ dCircModel D)
    (a : A ⟶ B) : HStar pr →* HStar pr :=
  ContH1.conjSMul (AutStar.ofCont (sigmaOfIds eA eB a))

/-- **The transport is the identity for every choice of identifications** (`ContH1.conjSMul_eq`).
In particular the Kummer classes and `kumFmodStar` below do not depend on the identifications
`A ≌ B(π₁(C̲_K))⁰` used to read them, i.e. on the choice of `π₁(†D^⊚)` within its class up to
inner automorphism. -/
theorem transportIds_eq {A B : DCircCat D} (eA : A.C ≌ dCircModel D) (eB : B.C ≌ dCircModel D)
    (a : A ⟶ B) (x : HStar pr) : transportIds pr eA eB a x = x :=
  ContH1.conjSMul_eq _ x

/-- **The transport `H¹(π₁(†D^⊛)(A), Ẑ(1)) → H¹(π₁(†D^⊛)(B), Ẑ(1))` along `a : A ⟶ B`**: the map
induced by the automorphism of the pair `π₁(†D^⊛) ↷ Ẑ(1)` that extends `σ_a`. (The result below
holds for any `σ ∈ Aut(Π)` in place of `σ_a`; the coefficient leg `σ·` is a choice, see the
module docstring, item 2.) On
`π₁(†D^⊛) = Aut(π₁(C̲_K))` it is `Aut(σ_a)`, which is conjugation by `σ_a` (`autCongr_self`); on
`Ẑ(1)` it is the action of `σ_a ∈ π₁(†D^⊛)`. On cocycles: `c ↦ (g ↦ σ_a • c(σ_a⁻¹ g σ_a))`
(`ContH1.conjSMul`). -/
def transport {A B : DCircCat D} (a : A ⟶ B) : HStar pr →* HStar pr :=
  transportIds pr (chosenId D A) (chosenId D B) a

/-- **Transport invariance: the transport along every isomorphism of `D^⊚`s is the identity on
`H¹(π₁(†D^⊛), Ẑ(1))`** (inner by definition of `Aut`; model cyclotome). `σ_a` acts on the pair
through an inner automorphism (`Aut(σ_a)` is conjugation by `σ_a ∈ Aut(Π)`, `autCongr_self`), and
inner automorphisms act trivially on `H¹` (`ContH1.conjSMul_eq`, a cocycle computation). This holds
with `σ_a` replaced by any element of `Aut(Π)`; `sigmaOfIds` enters no proof. -/
theorem transport_eq {A B : DCircCat D} (a : A ⟶ B) (x : HStar pr) : transport pr a x = x :=
  transportIds_eq pr _ _ a x

/-- **Transport invariance of the Kummer classes of `F_mod^×`** (the statement underlying IUT I,
Example 5.1 (v); IUT III, Theorem 3.11 (iii)(d), at the level of `D^⊚`s; not the paper's coricity,
which needs the cyclotome reconstruction, see the module docstring): the transport along
every isomorphism `a : A ⟶ B` maps the Kummer class of `f ∈ F_mod^×` read on `A` to the Kummer
class of `f` read on `B`. -/
theorem transport_kummerStar {A B : DCircCat D} (a : A ⟶ B) (f : (Fmod D)ˣ) :
    transport pr a (kummerStar pr hc f) = kummerStar pr hc f :=
  transport_eq pr a _

/-- **The étale-like `M^⊛_mod`** in `H¹(π₁(†D^⊛), Ẑ(1))`: the Kummer classes of `F_mod^×`
(model data through `pr`, see the module docstring). -/
def MmodStar : Set (HStar pr) := Set.range (kummerStar pr hc)

theorem transport_mem {A B : DCircCat D} (a : A ⟶ B) {x : HStar pr} (hx : x ∈ MmodStar pr hc) :
    transport pr a x ∈ MmodStar pr hc := by
  rwa [transport_eq]

variable {pr} in
/-- **The element of `F_mod^×` with a given Kummer class** (well defined by
`kummerStar_injective`, for `pr` with open image). -/
def kumFmodStar (hpr : IsOpen (pr.range : Set (GalG (Fmod D) D.Fbar))) :
    MmodStar pr hc ≃ (Fmod D)ˣ :=
  (Equiv.ofInjective _ (kummerStar_injective pr hc hpr)).symm

variable {pr} in
theorem kummerStar_kumFmodStar (hpr : IsOpen (pr.range : Set (GalG (Fmod D) D.Fbar)))
    (s : MmodStar pr hc) : kummerStar pr hc (kumFmodStar hc hpr s) = s := by
  have := (Equiv.ofInjective _ (kummerStar_injective pr hc hpr)).apply_symm_apply s
  exact congrArg Subtype.val this

variable {pr} in
/-- **Transport invariance for `F_mod^×`**: the element of `F_mod^×` underlying a Kummer class is
unchanged by the transport along every isomorphism of `D^⊚`s. Proved from `transport_eq`, i.e. from
`ContH1.conjSMul_eq`; it holds for any `σ ∈ Aut(Π)` in place of `σ_a` (`sigmaOfIds` enters no
proof) and for the model cyclotome `Ẑ(1)` with the chosen coefficient leg `σ·`, so it is not
coricity in the paper's sense (no cyclotomic rigidity: IUT I Ex 5.1 (v), [AbsTopIII] Thm 1.9). -/
theorem kumFmodStar_transport (hpr : IsOpen (pr.range : Set (GalG (Fmod D) D.Fbar)))
    {A B : DCircCat D} (a : A ⟶ B) (s : MmodStar pr hc) :
    kumFmodStar hc hpr ⟨transport pr a s, transport_mem pr hc a s.2⟩ = kumFmodStar hc hpr s := by
  congr 1
  exact Subtype.ext (transport_eq pr a s)

variable (D) in
/-- **`M^⊛_mod` with the transports as a functor of the `D^⊚`.** The objects are the reading on `A`
through `chosenId A`. The functor laws hold because every transport is the identity
(`transport_eq`, a theorem). -/
def MmodStarFunctor : DCircCat D ⥤ Type where
  obj _ := MmodStar pr hc
  map a := TypeCat.ofHom fun s => ⟨transport pr a s, transport_mem pr hc a s.2⟩
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (transport_eq pr _ _)
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change transport pr (a ≫ b) s = transport pr b (transport pr a s)
    rw [transport_eq, transport_eq, transport_eq]

/-- **Restriction `H¹(π₁(C_{F_mod}), Ẑ(1)) → H¹(Aut(π₁(C̲_K)), Ẑ(1))`** along a homomorphism
`φ : Aut(π₁(C̲_K)) → π₁(C_{F_mod})` over `Gal(F̄/F_mod)` (`pr = π ∘ φ`). -/
def resStar (φ : AutStar (PiCK D) →* piCmod D) (hφc : Continuous φ)
    (hφ : ∀ β, piCmodPr D (φ β) = pr β) : HMod D →* HStar pr :=
  ContH1.map φ hφc (MonoidHom.id _) continuous_id fun β m =>
    congrArg (fun g : GalG (Fmod D) D.Fbar => g • (show ZHatOne (Fmod D) D.Fbar from m)) (hφ β)

/-- **The restriction maps the Kummer classes of WP-C2 to those of this file.** -/
theorem resStar_kummerMod (φ : AutStar (PiCK D) →* piCmod D) (hφc : Continuous φ)
    (hφ : ∀ β, piCmodPr D (φ β) = pr β) (f : (Fmod D)ˣ) :
    resStar pr φ hφc hφ (kummerMod D f) = kummerStar pr hc f := by
  obtain ⟨c, hcf⟩ := ContH1.mk_surjective (kummerZHat (Fmod D) D.Fbar f)
  change resStar pr φ hφc hφ (infl (continuous_piCmodPr D) (kummerZHat (Fmod D) D.Fbar f)) =
    infl (pr := pr) hc (kummerZHat (Fmod D) D.Fbar f)
  rw [← hcf]
  simp only [resStar, infl, ContH1.map_mk]
  congr 1
  apply Subtype.ext
  funext β
  simp only [ContH1.cocyclesMap_apply]
  rw [hφ]
  rfl

end Transport

/-! ### The Phase I instance: `Aut(π₁(C̲_K)) ≅ N(π₁(C̲_K)) → Gal(F̄/F_mod)` -/

section Phase1

variable (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
  (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
  (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
  (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))

/-- **`N(π₁(C̲_K)) ≅ Aut(π₁(C̲_K))`** (model data through Phase I): injective with no hypothesis
(`autStarHom_injective`); surjective by `Theater.exists_normCK_eq`, from the named Phase I inputs
of plan §3.1 (rows 1, 2, 4) and the condition on `j`. -/
def autStarEquiv : normCK D ≃* AutStar (PiCK D) :=
  MulEquiv.ofBijective (autStarHom D) ⟨autStarHom_injective, fun β => by
    obtain ⟨γ, hγ⟩ := exists_normCK_eq D hEl hS hDGC hj ⟨(β.1 : PiCK D ≃* PiCK D), β.2.1, β.2.2⟩
    exact ⟨γ, Subtype.ext (MulEquiv.ext hγ)⟩⟩

/-- **`Aut(π₁(C̲_K)) ≅ N(π₁(C̲_K)) ⊆ π₁(C_{F_mod})`.** -/
def autToCmod : AutStar (PiCK D) →* piCmod D :=
  (normCK D).subtype.comp (autStarEquiv hEl hS hDGC hj).symm.toMonoidHom

/-- **`N(π₁(C̲_K)) ≅ Aut(π₁(C̲_K))` is a homeomorphism** for the congruence topology: a continuous
bijection (`continuous_autStarHom`) from a compact space to a Hausdorff space
(`AutStar.t2Space`). -/
theorem continuous_autStarEquiv_symm : Continuous (autStarEquiv hEl hS hDGC hj).symm :=
  (continuous_autStarHom (D := D)).homeoOfEquivCompactToT2
    (f := (autStarEquiv hEl hS hDGC hj).toEquiv) |>.symm.continuous

theorem continuous_autToCmod : Continuous (autToCmod hEl hS hDGC hj) :=
  continuous_subtype_val.comp (continuous_autStarEquiv_symm hEl hS hDGC hj)

/-- **`π₁(†D^⊛) = Aut(π₁(C̲_K)) → Gal(F̄/F_mod)`** (model data through Phase I): `autToCmod`
followed by `π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)`. It gives the action of `π₁(†D^⊛)` on
`Ẑ(1) = lim μ_n(F̄)`. -/
def prStar : AutStar (PiCK D) →* GalG (Fmod D) D.Fbar :=
  (piCmodPr D).comp (autToCmod hEl hS hDGC hj)

theorem continuous_prStar : Continuous (prStar hEl hS hDGC hj) :=
  (continuous_piCmodPr D).comp (continuous_autToCmod hEl hS hDGC hj)

lemma prStar_innStar (x : PiCK D) :
    prStar hEl hS hDGC hj (innStar x) = piCmodPr D (iotaCK D x) := by
  rw [← autStarHom_iotaCK]
  change piCmodPr D ((autStarEquiv hEl hS hDGC hj).symm (autStarEquiv hEl hS hDGC hj _) :
    piCmod D) = _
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

/-- **Transport invariance for `F_mod^×`, Phase I instance**: with `π₁(†D^⊛) = Aut(π₁(C̲_K))`
acting on `Ẑ(1)` through `prStar`, the Kummer reading `M^⊛_mod ≅ F_mod^×` exists, and it is
invariant under the transport along every isomorphism of `D^⊚`s. This holds for any `σ ∈ Aut(Π)`
and the model cyclotome `Ẑ(1)`; it is not the paper's coricity (IUT I, Example 5.1 (v); IUT III,
Theorem 3.11 (iii)(d)), which also needs cyclotomic rigidity. -/
theorem kumFmodStar_transport_phase1 {A B : DCircCat D} (a : A ⟶ B)
    (s : MmodStar (prStar hEl hS hDGC hj) (continuous_prStar hEl hS hDGC hj)) :
    kumFmodStar (continuous_prStar hEl hS hDGC hj) (isOpen_range_prStar hEl hS hDGC hj)
        ⟨transport _ a s, transport_mem _ (continuous_prStar hEl hS hDGC hj) a s.2⟩ =
      kumFmodStar (continuous_prStar hEl hS hDGC hj) (isOpen_range_prStar hEl hS hDGC hj) s :=
  kumFmodStar_transport _ _ a s

/-- **The restriction from WP-C2's `H¹(π₁(C_{F_mod}), Ẑ(1))` maps Kummer classes to Kummer
classes** (Phase I instance of `resStar_kummerMod`). -/
theorem resStar_kummerMod_phase1 (f : (Fmod D)ˣ) :
    resStar _ (autToCmod hEl hS hDGC hj) (continuous_autToCmod hEl hS hDGC hj) (fun _ => rfl)
        (kummerMod D f) =
      kummerStar (prStar hEl hS hDGC hj) (continuous_prStar hEl hS hDGC hj) f :=
  resStar_kummerMod _ _ _ _ _ f

end Phase1

end Theta

end Iut.Multiradial.Global
