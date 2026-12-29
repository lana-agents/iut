/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.GalFibreCounter
import Iut.Multiradial.PrimeStrip.GalOI

/-!
# The WP-GFS2 counterexample is not in `galOI` (WP-GALOI)

WP-GFS2's refutation `not_galFibreSurj_of_cover` (`PrimeStrip/GalFibreCounter.lean`) uses the
object `H = OrbGal.obj D hX …` over the universal object of the level
`coverTateLevel T R' = (R', 𝒯_T, j = Spec(R → R') ≫ j_T)`: the level is a topological double
cover `R'` of `R`, the model is the Tate model of the **base**. Its `j` is not injective on
`Ω`-points: the two geometric points `t`, `t ∘ σ` of `R'` over the same point of `R` have the same
image. This file proves (standard axioms):

* `not_mono_ind_j` (generic): if two `Ω`-points `t ≠ t'` of the level `B'` of `X'` have the same
  image under `X'.Lv.j`, the model map `D.j` of every induced level `D` is not a monomorphism;
* `not_galClassOI_obj` (generic): then no object `OrbGal.obj D hX hp hc` over `X'` is in
  `galClassOI`, since tfg's `isOpenImmersion_j_of_galClassOI` makes its `j` an open immersion,
  hence a monomorphism;
* `specMap_comp_coverTateLevel_j`: the two points `t, t ∘ σ` of `coverTateLevel T R'` have the
  same image under its `j` (the Tate level has a unique `R`-point);
* **`not_galOI_coverTateObj`**: every object `OrbGal.obj D hX …` over the universal object of
  `coverTateLevel T R'` (in particular WP-GFS2's `H`, which is of this form) is **not** in tfg's
  `galOI`, as soon as `σ` moves a geometric point of `R'` (the hypothesis `hne` of
  `not_galFibreSurj_of_cover`).

So the refutation of `GalFibreSurj` does not apply to `GalFibreSurjOI` (`PrimeStrip/GalOI.lean`):
its counterexample object is excluded by the open-immersion condition. This does **not** prove
`GalFibreSurjOI`; it only shows that this route to a refutation is closed.
-/

universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.GaloisLimit TemperedFundamentalGroups.TempObj

set_option linter.unusedSectionVars false

namespace Iut

namespace Multiradial

namespace PrimeStrip

noncomputable section

open OrbGal

/-! ### Induced levels of a non-injective model map -/

section Ind

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]
  {A₁ : Type u} [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R]
  {Ω : Type u} [Field Ω] [Algebra R Ω]

/-- The evaluation `ev x : B → B'` of an induced level at a coset is surjective (the family
`indConst b` with all entries `b` is a preimage of `b`). -/
lemma ev_surjective_ind {X' : TempObj O R A₁} (D : IndData (μ₁ A A₁) X') (x : D.S) :
    Function.Surjective (D.ev x) := fun b =>
  ⟨D.E.symm (indConst b), by rw [IndData.ev_apply, AlgEquiv.apply_symm_apply]; rfl⟩

/-- **The model map of an induced level is not a monomorphism when that of `X'` identifies two
geometric points** (proved). -/
theorem not_mono_ind_j {X' : TempObj O R A₁} (D : IndData (μ₁ A A₁) X')
    (t t' : X'.Lv.L.B →ₐ[R] Ω) (htt : t ≠ t')
    (hj : Spec.map (CommRingCat.ofHom (t : X'.Lv.L.B →+* Ω)) ≫ X'.Lv.j =
      Spec.map (CommRingCat.ofHom (t' : X'.Lv.L.B →+* Ω)) ≫ X'.Lv.j) :
    ¬ Mono D.j := by
  intro hm
  have h1 : Spec.map (CommRingCat.ofHom (t : X'.Lv.L.B →+* Ω)) ≫
      Spec.map (CommRingCat.ofHom (D.ev 1)) =
      Spec.map (CommRingCat.ofHom (t' : X'.Lv.L.B →+* Ω)) ≫
        Spec.map (CommRingCat.ofHom (D.ev 1)) := by
    rw [← cancel_mono D.j, Category.assoc, Category.assoc, IndData.specMap_ev_j,
      ← Category.assoc, hj, Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp] at h1
  have h2 := congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  apply htt
  refine AlgHom.ext fun b => ?_
  obtain ⟨y, rfl⟩ := ev_surjective_ind D 1 b
  exact RingHom.congr_fun h2 y

variable [Algebra K Ω] [IsScalarTower K R Ω]

/-- **No object over a non-injective model map is in `galClassOI`** (proved): if `X'.Lv.j`
identifies two distinct geometric points, then no `OrbGal.obj D hX hp hc` over `X'` lies in
`galClassOI` (tfg's `isOpenImmersion_j_of_galClassOI`: its `j` would be an open immersion, hence a
monomorphism, contradicting `not_mono_ind_j`). -/
theorem not_galClassOI_obj {X₁ : TempObj O R A₁} (D : IndData (μ₁ A A₁) X₁)
    [Subsingleton X₁.Lv.L.H] (hX : IndFaithful X₁) {E : Type u} [TopologicalSpace E]
    {p : E → X₁.Lv.Z} (hp : IsUniversalCovering.{u, u, u, u} p)
    (hc : ∀ z, (p ⁻¹' {z}).Countable)
    (t t' : X₁.Lv.L.B →ₐ[R] Ω) (htt : t ≠ t')
    (hj : Spec.map (CommRingCat.ofHom (t : X₁.Lv.L.B →+* Ω)) ≫ X₁.Lv.j =
      Spec.map (CommRingCat.ofHom (t' : X₁.Lv.L.B →+* Ω)) ≫ X₁.Lv.j) :
    ¬ galClassOI O R A Ω OrbGal.Unit₁ (OrbGal.obj D hX hp hc) := by
  intro h
  have hOI : IsOpenImmersion (OrbGal.obj D hX hp hc).Lv.j :=
    isOpenImmersion_j_of_galClassOI O R A Ω OrbGal.Unit₁ h
  have : IsOpenImmersion D.j := hOI
  exact not_mono_ind_j D t t' htt hj inferInstance

end Ind

/-! ### The level of WP-GFS2's counterexample -/

section Cover

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Finite A]
  [Subsingleton A]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (T : TateObject.Data O R) (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra.Etale R R']
  [Module.Finite R R'] [Algebra R' Ω] [IsScalarTower R R' Ω]

/-- The geometric point `R' → Ω` of the level `coverTateLevel T R'`, twisted by `σ`. -/
def coverTatePt (σ : R' ≃ₐ[R] R') : (coverTateLevel T R').L.B →ₐ[R] Ω :=
  ((IsScalarTower.toAlgHom R R' Ω).comp σ.toAlgHom).comp
    (coverE R OrbGal.Unit₁ R').toAlgHom

/-- **The model map of `coverTateLevel T R'` identifies the geometric points `t` and `t ∘ σ`**
(proved: both restrict to the unique `R`-point of the Tate level). -/
theorem specMap_comp_coverTateLevel_j (σ : R' ≃ₐ[R] R') :
    Spec.map (CommRingCat.ofHom (coverTatePt (Ω := Ω) T R' (AlgEquiv.refl) :
        (coverTateLevel T R').L.B →+* Ω)) ≫ (coverTateLevel T R').j =
      Spec.map (CommRingCat.ofHom (coverTatePt (Ω := Ω) T R' σ :
        (coverTateLevel T R').L.B →+* Ω)) ≫ (coverTateLevel T R').j := by
  have e : ∀ τ : R' ≃ₐ[R] R', Spec.map (CommRingCat.ofHom (coverTatePt (Ω := Ω) T R' τ :
        (coverTateLevel T R').L.B →+* Ω)) ≫ (coverTateLevel T R').j =
      Spec.map (CommRingCat.ofHom (((coverTatePt (Ω := Ω) T R' τ).comp (m₁ T R')) :
        (tateLevel₁ T).L.B →+* Ω)) ≫ (tateLevel₁ T).j := fun τ => by
    rw [AlgHom.comp_toRingHom, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    rfl
  rw [e, e]
  haveI hsub : Subsingleton ((tateLevel₁ T).L.B →ₐ[R] Ω) :=
    inferInstanceAs (Subsingleton ((TateObject.unitLevel R OrbGal.Unit₁).B →ₐ[R] Ω))
  rw [Subsingleton.elim ((coverTatePt (Ω := Ω) T R' AlgEquiv.refl).comp (m₁ T R'))
    ((coverTatePt (Ω := Ω) T R' σ).comp (m₁ T R'))]

/-- **WP-GFS2's counterexample is not in `galOI`** (proved). Let `σ` be an `R`-automorphism of
`R'` moving a geometric point (`hne`, as in `not_galFibreSurj_of_cover`). Then no object
`OrbGal.obj D hX hp hc` over the universal object of the level `coverTateLevel T R'` lies in tfg's
`galOI`; WP-GFS2's object `H` is of this form. -/
theorem not_galOI_coverTateObj (σ : R' ≃ₐ[R] R')
    (hne : ∃ b : R', algebraMap R' Ω (σ b) ≠ algebraMap R' Ω b)
    [TopologicalSpace.NoetherianSpace (coverTateLevel T R').Z]
    [T0Space (coverTateLevel T R').Z] [QuasiSober (coverTateLevel T R').Z]
    (hdim : topologicalKrullDim (coverTateLevel T R').Z ≤ 1) (z₀ : (coverTateLevel T R').Z)
    [Subsingleton (coverTateLevel T R').L.H]
    (D : IndData (μ₁ A OrbGal.Unit₁) (GaloisObject.universalObj (coverTateLevel T R') hdim z₀))
    (hX : IndFaithful (GaloisObject.universalObj (coverTateLevel T R') hdim z₀)) :
    ¬ galOI O R A Ω (OrbGal.obj D hX (universalCovering.isUniversalCovering.{u, u, u} hdim z₀)
      (universalCovering.isUniversalCovering.{u, u, u} hdim z₀).countable_fibre) := by
  haveI : Subsingleton
      (GaloisObject.universalObj (coverTateLevel T R') hdim z₀).Lv.L.H :=
    inferInstanceAs (Subsingleton (coverTateLevel T R').L.H)
  refine not_galClassOI_obj D hX _ _ (coverTatePt (Ω := Ω) T R' AlgEquiv.refl)
    (coverTatePt (Ω := Ω) T R' σ)
    (fun h => ?_) (specMap_comp_coverTateLevel_j T R' σ)
  obtain ⟨b, hb⟩ := hne
  apply hb
  have := DFunLike.congr_fun h ((coverE R OrbGal.Unit₁ R').symm b)
  have h1 : IsScalarTower.toAlgHom R R' Ω
      (σ (coverE R OrbGal.Unit₁ R' ((coverE R OrbGal.Unit₁ R').symm b))) =
      IsScalarTower.toAlgHom R R' Ω
        (coverE R OrbGal.Unit₁ R' ((coverE R OrbGal.Unit₁ R').symm b)) := this.symm
  rw [AlgEquiv.apply_symm_apply] at h1
  exact h1

end Cover

end

end PrimeStrip

end Multiradial

end Iut
