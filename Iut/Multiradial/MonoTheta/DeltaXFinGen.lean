/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import CurvesJacobian.Kummer.ConstantExtension
import Iut.EtaleTheta.ThetaDelta
import Iut.Multiradial.MonoTheta.GenuineRigidity
import Iut.Multiradial.PrimeStrip.PivEtaleCountable
import Iut.Util.SkipPremiseIndex
import Pi1.FundamentalGroup.FiberFunctorIso
import Pi1.Orbifold.EtaleGalois

/-!
# `DeltaXFinGenV` from `SmoothCurvePi1TFG` (MR30 Phase I, WP-DXF)
-/

open CategoryTheory AlgebraicGeometry AffOrbicurve Pi1.Orbifold KummerTheory KummerTheory.Curve
open CurvesJacobian.Kummer

noncomputable section

universe u

namespace Iut.EtaleTheta

/-- **Topological finite generation passes to continuous surjective images** (proved). -/
theorem topFG_of_surjective {A B : Type*} [Group A] [TopologicalSpace A] [Group B]
    [TopologicalSpace B] (f : A →* B) (hf : Continuous f) (hs : Function.Surjective f)
    (hA : Belyi.TopologicallyFinitelyGenerated A) : Belyi.TopologicallyFinitelyGenerated B := by
  classical
  obtain ⟨S, hS⟩ := hA
  refine ⟨S.image f, ?_⟩
  have h := hs.denseRange.dense_image hf hS
  rw [← MonoidHom.coe_map, MonoidHom.map_closure] at h
  simpa using h

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]

omit [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω] in
@[simp]
lemma mem_baseChange_HL {σ : Ω ≃ₐ[K₀ (kbar k Ω) t] Ω} :
    σ ∈ (baseChange D).HL ↔ resK₀ k t σ ∈ D.HL := by
  unfold baseChange
  exact Subgroup.mem_comap

omit [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω] in
/-- `H ≤ H_L` passes to the base change `D_{k̄}` (proved). -/
lemma baseChange_H_le_HL (hH : D.H ≤ D.HL) : (baseChange D).H ≤ (baseChange D).HL :=
  fun _ hσ => (mem_baseChange_HL D).2 (hH ((mem_baseChange_H D).1 hσ))

omit [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω] in
/-- **Inertia elements of `D_{k̄}` restrict to inertia elements of `D`** (proved): a place of `Ω`
containing `k̄` and `t` contains `k` and `t`. -/
lemma resK₀_mem_S {σ : Ω ≃ₐ[K₀ (kbar k Ω) t] Ω} (hσ : σ ∈ (baseChange D).S) :
    resK₀ k t σ ∈ D.S := by
  obtain ⟨hσL, W, hkW, htW, hσW⟩ := hσ
  refine ⟨(mem_baseChange_HL D).1 hσL, W, fun c => ?_, htW, fun a ha => hσW a ha⟩
  have := hkW (algebraMap k (kbar k Ω) c)
  rwa [← IsScalarTower.algebraMap_apply] at this

omit [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω] in
/-- `⟨⟨S_{k̄}⟩⟩_{H_{k̄}}` restricts into `⟨⟨S⟩⟩_H` (proved; closure argument). -/
lemma ambientKernel_baseChange_le :
    GaloisPi1.ambientKernel (baseChange D).H (baseChange D).S ≤
      (GaloisPi1.ambientKernel D.H D.S).comap (resK₀ k t) := by
  refine Subgroup.topologicalClosure_minimal _ ?_
    ((GaloisPi1.isClosed_ambientKernel _ _).preimage (continuous_resK₀ (k := k) (t := t)))
  rw [Subgroup.closure_le]
  rintro _ ⟨h, hh, s, hs, rfl⟩
  refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ?_)
  exact ⟨resK₀ k t h, (mem_baseChange_H D).1 hh, resK₀ k t s, resK₀_mem_S D hs, by simp⟩

/-- `H_{k̄} → H`, `σ ↦ σ|_{k(t)}` (by construction). -/
def bcToH : (baseChange D).H →* D.H :=
  ((resK₀ k t).comp (baseChange D).H.subtype).codRestrict D.H
    fun σ => (mem_baseChange_H D).1 σ.2

omit [CharZero k] [IsAlgClosed Ω] in
lemma continuous_bcToH : Continuous (bcToH D) :=
  ((continuous_resK₀ (k := k) (t := t)).comp continuous_subtype_val).subtype_mk _

/-- `H_{k̄} → Π_U` (by construction). -/
def bcToPi : (baseChange D).H →* Pi D :=
  (QuotientGroup.mk' _).comp (bcToH D)

omit [CharZero k] [IsAlgClosed Ω] in
lemma continuous_bcToPi : Continuous (bcToPi D) :=
  QuotientGroup.continuous_mk.comp (continuous_bcToH D)

omit [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω] in
lemma kernel_baseChange_le_ker :
    GaloisPi1.kernel (baseChange D).H (baseChange D).S ≤ (bcToPi D).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker, bcToPi, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  exact Subgroup.mem_subgroupOf.2 (ambientKernel_baseChange_le D (Subgroup.mem_subgroupOf.1 hσ))

/-- **`Π_{U_{k̄}} → Π_U`** induced by restriction (by construction). -/
def piBcToPi : Pi (baseChange D) →* Pi D :=
  QuotientGroup.lift _ (bcToPi D) (kernel_baseChange_le_ker D)

omit [CharZero k] [IsAlgClosed Ω] in
lemma continuous_piBcToPi : Continuous (piBcToPi D) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_bcToPi D)

lemma piBcToPi_mem_deltaPi (x : Pi (baseChange D)) : piBcToPi D x ∈ deltaPi D := by
  induction x using QuotientGroup.induction_on with
  | H σ =>
    change ((bcToH D σ : D.H) : Pi D) ∈ deltaPi D
    rw [mk_mem_deltaPi_iff, deltaH, MonoidHom.mem_ker, hToGk_eq_one_iff]
    intro x hx
    exact σ.1.commutes ⟨x, (K₀ (kbar k Ω) t).algebraMap_mem ⟨x, hx⟩⟩

/-- **`Π_{U_{k̄}} ↠ Δ_U`** (by construction; surjective by `piBcToDelta_surjective`). -/
def piBcToDelta : Pi (baseChange D) →* deltaPi D :=
  (piBcToPi D).codRestrict _ (piBcToPi_mem_deltaPi D)

lemma continuous_piBcToDelta : Continuous (piBcToDelta D) :=
  (continuous_piBcToPi D).subtype_mk _

/-- **`Π_{U_{k̄}} → Δ_U` is surjective** (proved): an element of `Δ_U` is the class of some
`h ∈ H` fixing `k̄`, which is the restriction of an automorphism over `k̄(t)`. -/
theorem piBcToDelta_surjective : Function.Surjective (piBcToDelta D) := by
  rintro ⟨x, hx⟩
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  have hh : hToGk D h = 1 := (mk_mem_deltaPi_iff (D := D)).1 hx
  obtain ⟨σ, hσ⟩ := exists_resK₀_eq ((hToGk_eq_one_iff D h).1 hh)
  have hσH : σ ∈ (baseChange D).H := by rw [mem_baseChange_H, hσ]; exact h.2
  refine ⟨((⟨σ, hσH⟩ : (baseChange D).H) : Pi (baseChange D)), Subtype.ext ?_⟩
  change ((bcToH D ⟨σ, hσH⟩ : D.H) : Pi D) = _
  congr 1
  exact Subtype.ext hσ

end Iut.EtaleTheta
