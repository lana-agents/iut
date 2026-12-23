/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Global.KummerMod

/-!
# The Kummer map into `H¹(Q, Ẑ(1))` through a homomorphism `Q → Gal(Ω/K)` with open image
(MR30 WP-C3)

`Global/KummerMod.lean` proves that the Kummer map `K^× → H¹(Q, Ẑ(1))`, `a ↦ pr^*(κ(a))`, is
injective for `pr : Q ↠ Gal(Ω/K)` **surjective** (`kummerQ_injective`). In WP-C3 the group `Q` is
`Aut(π₁(C̲_K))` (`Global/AutStar.lean`), whose image in `Gal(F̄/F_mod)` is an open subgroup, but
not necessarily all of `Gal(F̄/F_mod)`. This file proves injectivity in that case.

* `exists_root_fixed_of_kummerQ_eq_one`: if `pr^*(κ(a)) = 1`, then for every `n` invertible in
  `K` there is an `n`-th root `β` of `a` in `Ω` that is fixed by the image of `pr`. This is a
  cocycle computation: compare the `μ_n`-component of a representative of `κ(a)` with the Kummer
  cocycle `σ ↦ σ(α)/α` of an `n`-th root `α`;
* `kummerQ_injective_of_isOpen`: for `K` a number field and `pr(Q)` open, the Kummer map is
  injective. The fixed field `L` of `pr(Q)` is a finite extension of `K` (infinite Galois theory,
  `InfiniteGalois.isOpen_iff_finite`), so `L` is a number field, hence Kummer-faithful, and `a`
  is an `n`-th power in `L` for every `n`;
* `isOpen_map_of_isOpen`: the image of an open subgroup under a continuous surjection from a
  compact group to a Hausdorff group is open (it is closed and of finite index).

All results are about abstract groups and fields. They use no hypothesis beyond those stated.
-/

noncomputable section

open KummerTheory groupCohomology

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Global

/-- **The image of an open subgroup under a continuous surjection from a compact group onto a
Hausdorff group is open** (closed, as the image of a compact set, and of finite index). -/
theorem isOpen_map_of_isOpen {G Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
    (f : G →* Γ) (hf : Continuous f) (hs : Function.Surjective f) (U : Subgroup G)
    (hU : IsOpen (U : Set G)) : IsOpen (U.map f : Set Γ) := by
  have hfin : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have hUi : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (U.map f).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero hUi.index_ne_zero (Subgroup.index_map_dvd (H := U) hs)⟩
  apply Subgroup.isOpen_of_isClosed_of_finiteIndex
  rw [Subgroup.coe_map]
  exact ((Subgroup.isClosed_of_isOpen U hU).isCompact.image hf).isClosed

section Abstract

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {pr : Q →* (Ω ≃ₐ[K] Ω)}

variable [IsGalois K Ω] [IsSepClosed Ω]

/-- **A trivial Kummer class gives roots fixed by the image of `pr`**: if `pr^*(κ(a)) = 1` in
`H¹(Q, Ẑ(1))`, then for every `n` invertible in `K`, `a` has an `n`-th root in `Ω` fixed by
`pr(Q)`. -/
theorem exists_root_fixed_of_kummerQ_eq_one (hpr : Continuous pr) {a : Kˣ}
    (ha : kummerQ hpr a = 1) (i : KummerIndex K) :
    ∃ β : Ωˣ, (∀ q : Q, pr q • β = β) ∧ β ^ i.n = Units.map (algebraMap K Ω : K →* Ω) a := by
  obtain ⟨c, hc⟩ := ContH1.mk_surjective (kummerZHat K Ω a)
  -- the coboundary on `Q`
  have h1 : IsMulCoboundary₁ (fun q : Q => (toCoef pr) (c (pr q))) := by
    rw [kummerQ, MonoidHom.comp_apply, ← hc, infl, ContH1.map_mk, ContH1.mk_eq_one_iff] at ha
    exact ha
  obtain ⟨m, hm⟩ := h1
  -- the `μ_n`-component
  set α := kummerRoot i.n K Ω a with hα_def
  have hα : α ^ i.n = Units.map (algebraMap K Ω : K →* Ω) a := kummerRoot_pow i.n K Ω a
  have h2 := h1Proj_kummerZHat K Ω i a
  rw [← hc, h1Proj, ContH1.map_mk, kummer_eq a α hα, ContH1.mk_eq_mk_iff] at h2
  obtain ⟨ζ, hζ⟩ := h2
  set μm : Mu i.n Ω := ZHatOne.proj i (m : ZHatOne K Ω) with hμm
  refine ⟨α * Mu.val ζ / Mu.val μm, fun q => ?_, ?_⟩
  · -- at `σ = pr q`: `σ α / α = (σ m / m) / (σ ζ / ζ)`
    have e1 : ZHatOne.proj i (c (pr q)) = pr q • μm / μm := by
      have := congrArg (ZHatOne.proj (Ω := Ω) i) (hm q)
      exact this.symm.trans (map_div (ZHatOne.proj (Ω := Ω) i) (q • m : ZHatOne K Ω) m)
    have e2 := hζ (pr q)
    change pr q • ζ / ζ = ZHatOne.proj i (c (pr q)) /
      kummerFun (n := i.n) α (smul_pow_of_pow_eq hα) (pr q) at e2
    rw [e1] at e2
    have e3 := congrArg Mu.val e2
    simp only [map_div, Mu.val_smul, val_kummerFun] at e3
    rw [smul_div', smul_mul']
    -- `e3 : σζ/ζ = (σm/m) / (σα/α)` in `Ωˣ`
    have e4 : pr q • α = α * (pr q • Mu.val μm / Mu.val μm) / (pr q • Mu.val ζ / Mu.val ζ) := by
      apply Additive.ofMul.injective
      rw [e3]
      simp only [ofMul_mul, ofMul_div]
      abel
    rw [e4]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  · rw [div_pow, mul_pow, hα, Mu.val_pow_n, Mu.val_pow_n, mul_one, div_one]

/-- **The Kummer map `K^× → H¹(Q, Ẑ(1))` is injective if `K` is a number field and the image of
`pr : Q → Gal(Ω/K)` is open.** The fixed field `L` of `pr(Q)` is finite over `K`; a class with
trivial image gives `n`-th roots of `a` in `L` for every `n`, and `L` is Kummer-faithful. -/
theorem kummerQ_injective_of_isOpen [NumberField K] (hpr : Continuous pr)
    (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[K] Ω))) : Function.Injective (kummerQ hpr) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  let H : ClosedSubgroup (Ω ≃ₐ[K] Ω) := ⟨pr.range, Subgroup.isClosed_of_isOpen _ hopen⟩
  let L : IntermediateField K Ω := IntermediateField.fixedField pr.range
  have hLfix : L.fixingSubgroup = pr.range := InfiniteGalois.fixingSubgroup_fixedField H
  have : FiniteDimensional K L := by
    rw [← InfiniteGalois.isOpen_iff_finite]
    change IsOpen (L.fixingSubgroup : Set (Ω ≃ₐ[K] Ω))
    rw [hLfix]
    exact hopen
  have : NumberField L := NumberField.of_module_finite K L
  have hL : IsKummerFaithfulGm L := (NumberField.isTorallyKummerFaithful L).isKummerFaithfulGm
  have hx : Units.map (algebraMap K L : K →* L) a = 1 := by
    refine hL _ fun n hn => ?_
    let i : KummerIndex K := ⟨n, by exact_mod_cast hn.ne'⟩
    obtain ⟨β, hβ, hβn⟩ := exists_root_fixed_of_kummerQ_eq_one hpr ha i
    have hmem : (β : Ω) ∈ L := by
      rw [IntermediateField.mem_fixedField_iff]
      rintro σ ⟨q, rfl⟩
      exact congrArg Units.val (hβ q)
    have hne : (⟨(β : Ω), hmem⟩ : L) ≠ 0 := fun h => β.ne_zero (congrArg Subtype.val h)
    refine ⟨Units.mk0 _ hne, Units.ext (Subtype.ext ?_)⟩
    have := congrArg Units.val hβn
    simp only [Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe] at this
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.coe_map, MonoidHom.coe_coe,
      IntermediateField.coe_pow]
    rw [this]
    rfl
  have := congrArg Units.val hx
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_one] at this
  exact Units.ext ((algebraMap K L).injective (by rw [this, Units.val_one, map_one]))

end Abstract

end Iut.Multiradial.Global
