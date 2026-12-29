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

`DeltaXFinGenV D v` (introduced by WP-TCT as a named debt, `MonoTheta/ThetaCommTempV.lean`, an
input of the reduction `thetaCommTempV_of_top`) says that the geometric group
`Δ_X = deltaPi (DGXv D v)` of `X_v = E_v ∖ {O}` is topologically finitely generated. Here `Δ_X` is
continuous-kummer-theory's **Galois model** `Ker(Π_U ↠ G_{K_v})`, `Π_U = H ⧸ ⟨⟨S⟩⟩`
(`H ≤ Aut(Ω/K_v(x))`, `S` the inertia elements at the places of `Ω` centred on `Spec R`); WP-TCT
recorded the caveat that it was not compared with the étale `π₁`. This file **proves** it
(`deltaXFinGenV_of_published`) from WP-ETC's named published statement `SmoothCurvePi1TFG`
(`PrimeStrip/PivEtaleCountable.lean`: `π₁ᵉᵗ` of a smooth affine curve over an algebraically closed
field of characteristic `0` is topologically finitely generated; [SGA1] Exp. XIII, Cor. 2.12,
**not verbatim**, see there). No other named statement is used.

## The proof (everything below is proved; standard axioms only)

For Galois data `D : GaloisData k t` (`char k = 0`, `Ω` algebraically closed) let `D_{k̄}` be
curves-jacobian's base change `CurvesJacobian.Kummer.baseChange D` to the algebraic closure
`k̄ = kbar k Ω` of `k` in `Ω` (`H_{k̄} = H ∩ Aut(Ω/k̄(t))`, `H_{L,k̄} = H_L ∩ Aut(Ω/k̄(t))`).

1. **`Π_{U_{k̄}} ↠ Δ_U`** (`piBcToDelta`, `piBcToDelta_surjective`): restriction
   `H_{k̄} → H` maps the inertia elements of `D_{k̄}` to inertia elements of `D`
   (`resK₀_mem_S`), hence `⟨⟨S_{k̄}⟩⟩` into `⟨⟨S⟩⟩` (`ambientKernel_baseChange_le`), and descends
   to a continuous map `Π(D_{k̄}) → Π(D)` with image in `Δ_U` (elements of `H_{k̄}` fix `k̄`). It is
   onto `Δ_U`: an element of `H` fixing `k̄` is an automorphism over `k̄(t)`
   (`CurvesJacobian.Kummer.exists_resK₀_eq`). (It is in fact an isomorphism, as
   curves-jacobian's `deltaXEquivPiBc` shows for the inertia at all places; only surjectivity is
   needed and proved here.)
2. **`π₁ᵉᵗ(Spec R_{k̄}) ≃ₜ* Π(D_{k̄})`** for `H ≤ H_L`: pi1's `GaloisData.equivPi1Spec` (SGA 1
   V.8.2 for `Spec R`, proved in pi1), at the geometric point `Spec Ω ⟶ Spec R_{k̄}`
   (`topFG_deltaPi_of_etale`).
3. **`SmoothCurvePi1TFG` applies to `R_{k̄}`** (`topFG_deltaPi_of_smoothCurvePi1TFG`): the
   coordinate ring `R_{k̄}` of `D_{k̄}` is a smooth `k̄`-algebra (`GaloisData.smooth_R`), a domain,
   of Krull dimension `1` (`GaloisData.ringKrullDim_R`), and has a `k̄`-rational point
   (Nullstellensatz); the change of base point is pi1's
   `FiniteEtale.nonempty_fundamentalGroup_continuousMulEquiv` (`Spec R_{k̄}` is irreducible).
4. Topological finite generation passes to continuous surjective images (`topFG_of_surjective`).

At `X_v`: `DGXv D v = galoisData E_v 1 ⊥ false` has `H = H_L` by definition (`DGXv_H_le_HL`).
`deltaXFinGenV_of_published` depends on `D` only through `K_v` and `E_v`. The curve
`Spec R_{K̄_v}` to which `SmoothCurvePi1TFG` is applied is the coordinate ring of the base change
of the Galois data (the normalisation of the `x`-line in the function field of `E_v ⊗ K̄_v`); it is
**not** identified here with the scheme `E_v ⊗ K̄_v ∖ {O}`, and this is not needed, since
`SmoothCurvePi1TFG` is stated for every smooth affine curve. Consequently the model caveat of
WP-TCT is void: the statement is proved for the model group itself.

`DeltaXFinGenV` is defined here (moved from `MonoTheta/ThetaCommTempV.lean`); it is no longer a
named debt, and the consumers in `ThetaCommTempV.lean` take `SmoothCurvePi1TFG` instead.
-/

open CategoryTheory AlgebraicGeometry AffOrbicurve Pi1.Orbifold KummerTheory KummerTheory.Curve
open CurvesJacobian.Kummer AlgebraicGeometry.FiniteEtale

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
  rw [← Subgroup.coe_map, MonoidHom.map_closure] at h
  simpa using h

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]

omit [CharZero k] [IsAlgClosed Ω] in
@[simp]
lemma mem_baseChange_HL {σ : Ω ≃ₐ[K₀ (kbar k Ω) t] Ω} :
    σ ∈ (baseChange D).HL ↔ resK₀ k t σ ∈ D.HL := by
  unfold baseChange
  exact Subgroup.mem_comap

omit [CharZero k] [IsAlgClosed Ω] in
/-- `H ≤ H_L` passes to the base change `D_{k̄}` (proved). -/
lemma baseChange_H_le_HL (hH : D.H ≤ D.HL) : (baseChange D).H ≤ (baseChange D).HL :=
  fun _ hσ => (mem_baseChange_HL D).2 (hH ((mem_baseChange_H D).1 hσ))

omit [CharZero k] [IsAlgClosed Ω] in
/-- **Inertia elements of `D_{k̄}` restrict to inertia elements of `D`** (proved): a place of `Ω`
containing `k̄` and `t` contains `k` and `t`. -/
lemma resK₀_mem_S {σ : Ω ≃ₐ[K₀ (kbar k Ω) t] Ω} (hσ : σ ∈ (baseChange D).S) :
    resK₀ k t σ ∈ D.S := by
  obtain ⟨hσL, W, hkW, htW, hσW⟩ := hσ
  refine ⟨(mem_baseChange_HL D).1 hσL, W, fun c => ?_, htW, fun a ha => hσW a ha⟩
  have := hkW (algebraMap k (kbar k Ω) c)
  rwa [← IsScalarTower.algebraMap_apply] at this

omit [CharZero k] [IsAlgClosed Ω] in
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

omit [CharZero k] [IsAlgClosed Ω] in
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

/-! ### `Δ_U` and the étale `π₁` of `U_{k̄}` -/

/-- **`Δ_U` is topologically finitely generated if `π₁ᵉᵗ(Spec R_{k̄})` is** (proved), for Galois
data with `H ≤ H_L` (no orbifold structure), at the generic geometric point `Spec Ω ⟶ Spec R_{k̄}`.
Uses pi1's comparison `GaloisData.equivPi1Spec` (SGA 1 V.8.2 for `Spec R`, proved in pi1) for the
base change `D_{k̄}` and the surjection `piBcToDelta`. -/
theorem topFG_deltaPi_of_etale (hH : D.H ≤ D.HL)
    (h : Belyi.TopologicallyFinitelyGenerated π₁ᵉᵗ(specPoint (baseChange D).R Ω)) :
    Belyi.TopologicallyFinitelyGenerated (deltaPi D) := by
  let e := (baseChange D).equivPi1Spec (baseChange_H_le_HL D hH)
  let f : π₁ᵉᵗ(specPoint (baseChange D).R Ω) →* Pi (baseChange D) := e.toMulEquiv.toMonoidHom
  have hf : Continuous f := e.continuous
  have hfs : Function.Surjective f := e.surjective
  exact topFG_of_surjective (piBcToDelta D) (continuous_piBcToDelta D) (piBcToDelta_surjective D)
    (topFG_of_surjective f hf hfs h)

open Iut.Multiradial.PrimeStrip in
/-- **`Δ_U` is topologically finitely generated, from `SmoothCurvePi1TFG`** (proved), for Galois
data with `H ≤ H_L`. `R_{k̄}` (the coordinate ring of `D_{k̄}`) is a smooth domain of Krull
dimension `1` over the algebraically closed `k̄` (`GaloisData.smooth_R`, `ringKrullDim_R`), so
`SmoothCurvePi1TFG` applies at a `k̄`-rational point (Nullstellensatz); the change of base point
to `Spec Ω ⟶ Spec R_{k̄}` is pi1's `nonempty_fundamentalGroup_continuousMulEquiv`, and
`topFG_deltaPi_of_etale` concludes. -/
theorem topFG_deltaPi_of_smoothCurvePi1TFG (hH : D.H ≤ D.HL) (hC : SmoothCurvePi1TFG.{u}) :
    Belyi.TopologicallyFinitelyGenerated (deltaPi D) := by
  refine topFG_deltaPi_of_etale D hH ?_
  haveI : Algebra.Smooth (kbar k Ω) (baseChange D).R := GaloisData.smooth_R _
  obtain ⟨χ, -⟩ := Algebra.exists_algHom_ne_zero_of_isAlgClosed (k := kbar k Ω)
    (A := (baseChange D).R) (one_ne_zero (α := (baseChange D).R))
  let x : Spec (.of (kbar k Ω)) ⟶ Spec (.of (baseChange D).R) :=
    Spec.map (CommRingCat.ofHom χ.toRingHom)
  have hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap (kbar k Ω) (baseChange D).R)) =
      Spec.map (CommRingCat.ofHom (algebraMap (kbar k Ω) (kbar k Ω))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact χ.comp_algebraMap
  have h1 := hC (kbar k Ω) (baseChange D).R (GaloisData.ringKrullDim_R _) x hx
  haveI hdom : IsDomain (baseChange D).R :=
    inferInstanceAs (IsDomain (CoordRing (kbar k Ω) t (baseChange D).L))
  haveI : IrreducibleSpace (PrimeSpectrum (baseChange D).R) :=
    @PrimeSpectrum.irreducibleSpace _ _ hdom
  haveI : ConnectedSpace (Spec (.of (baseChange D).R)) :=
    IrreducibleSpace.connectedSpace (PrimeSpectrum (baseChange D).R)
  obtain ⟨e⟩ := FiniteEtale.nonempty_fundamentalGroup_continuousMulEquiv x
    (specPoint (baseChange D).R Ω)
  exact topFG_of_surjective e.toMulEquiv.toMonoidHom e.continuous e.surjective h1

end Iut.EtaleTheta

/-! ### Instantiation at `X_v` -/

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.Multiradial.PrimeStrip NumberField

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **`DeltaXFinGenV`** (WP-TCT; since WP-DXF **proved** from `SmoothCurvePi1TFG`,
`deltaXFinGenV_of_published`): the geometric group `Δ_X = deltaPi (DGXv D v)` of
`X_v = E_v ∖ {O}` (continuous-kummer-theory's Galois model `Ker(Π_U ↠ G_{K_v})`) is topologically
finitely generated. -/
def DeltaXFinGenV : Prop :=
  ∃ s : Finset (deltaPi (DGXv D v)),
    Dense (Subgroup.closure (s : Set (deltaPi (DGXv D v))) : Set (deltaPi (DGXv D v)))

/-- `H = H_L` for the Galois data of `X_v` (by definition: `DGXv D v` is
`galoisData E_v 1 ⊥ false`, whose `H` and `H_L` are both `Hgp E_v 1 ⊥ false` pulled back). -/
lemma DGXv_H_le_HL : (DGXv D v).H ≤ (DGXv D v).HL := le_rfl

/-- **`DeltaXFinGenV D v` from `SmoothCurvePi1TFG`** (proved; `topFG_deltaPi_of_smoothCurvePi1TFG`
at `DGXv D v`). Depends on `D` only through `K_v` and `E_v` (the Galois data of
`X_v = E_v ∖ {O}`). -/
theorem deltaXFinGenV_of_published (hC : SmoothCurvePi1TFG.{0}) : DeltaXFinGenV D v :=
  topFG_deltaPi_of_smoothCurvePi1TFG (DGXv D v) (DGXv_H_le_HL D v) hC

end Iut.Multiradial.MonoTheta

skip_premise_index
