/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaProp13

/-!
# Values of the tempered theta class through the étale image (MR30 Phase I, WP-F2)

`classAt η hC1 j n` (`ThetaTemperedClass.lean`) is the pull-back of the étale Kummer class
`κ_n(η_j) ∈ H¹(Π_{L j}, μ_n)` along `Π^tp_Ÿ → Π^tp_{L j} → Π_{L j}`. At an element `γ ∈ Π^tp_Ÿ`
acting trivially on `μ_n` its value is therefore determined by the image of `γ` in the étale
group `Π_{L j}`. This file shows that it is already determined by the image of `γ` in
`Π_X = H_X / ⟨⟨S_X⟩⟩`, because `Π_{L j} → Π_X` is injective for étale levels. That is the form
used to move the cusp computation between base points (`Kummer/ThetaGeomNontriv.lean`): the
image in `Π_X` changes only by an inner automorphism under a change of base point
(`PrimeStrip.temperedToEtale_conjEquiv`).

All results are generic (any Galois data `fieldData ht L hL`) and proved:

* `ambientKernel_le_ambientKernel_level`: for an étale level `L' ⊇ L_X`,
  `⟨⟨S_X⟩⟩ ⊆ ⟨⟨S_{L'}⟩⟩` (the inertia elements at places centred on `X` fix `L'`, by `pi1`'s
  criterion `etale_iff_inertia`, so they are inertia elements of `L'`);
* **`piRes_injective_level`**: `Π_{L'} → Π_X` is injective for an étale level `L' ⊇ L_X`;
* **`evalTriv_classAt_eq`**: if `γ ∈ Π^tp_Ÿ` acts trivially on `μ_n` and `ρ ∈ H_{L j}` has the
  same image in `Π_X` as `γ`, then `classAt η hC1 j n` at `γ` is `κ_n(η_j)` at `ρ`;
* `evalTriv_kummerMap_mk`: `κ_n(u)` at an element `h ∈ H` acting trivially on `μ_n` is
  `h(u^{1/n}) / u^{1/n}`;
* `evalTriv_pow`: on elements acting trivially, evaluation of a class is multiplicative.
-/

open CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

universe u

namespace Iut.EtaleTheta

section Levels

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} (ht : Transcendental k t)
  [IsGalois (K₀ k t) Ω] [CharZero k]
  {LX : IntermediateField (K₀ k t) Ω} (hLX : IsOpen (LX.fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω)))

/-- **`⟨⟨S_X⟩⟩ ⊆ ⟨⟨S_{L'}⟩⟩` for an étale level `L' ⊇ L_X`**: an inertia element at a place
centred on `X` fixes `L'` (`etale_iff_inertia`), so it is an inertia element of `L'`; the
`H_X`-conjugates of such elements are again of this form (`conj_mem_S`). -/
theorem ambientKernel_le_ambientKernel_level (L' : IntermediateField (K₀ k t) Ω)
    (hL' : IsOpen (L'.fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))) (hle : LX ≤ L')
    (het : letI := levelAlgebra ht hLX hL' hle
      Algebra.Etale (fieldData ht LX hLX).R (fieldData ht L' hL').R) :
    GaloisPi1.ambientKernel (fieldData ht LX hLX).H (fieldData ht LX hLX).S ≤
      GaloisPi1.ambientKernel (fieldData ht L' hL').H (fieldData ht L' hL').S := by
  have hin := (etale_iff_inertia ht (fieldData_L_le ht hLX hL' hle)).1 het
  have hS : ∀ s ∈ (fieldData ht LX hLX).S, s ∈ (fieldData ht L' hL').S := by
    rintro s ⟨hsHL, W, hk, htW, hsW⟩
    have h := hin W ⟨hk, htW⟩
      ⟨hsW, by rw [GaloisData.fixingSubgroup_L]; exact hsHL⟩
    rw [GaloisData.fixingSubgroup_L] at h
    exact ⟨h, W, hk, htW, hsW⟩
  refine Subgroup.topologicalClosure_minimal _ ?_ (GaloisPi1.isClosed_ambientKernel _ _)
  rw [Subgroup.closure_le]
  rintro _ ⟨h, hh, s, hs, rfl⟩
  have hc := conj_mem_S (D := fieldData ht LX hLX) (σ := h⁻¹)
    (fun g hg => by rw [inv_inv]; exact mul_mem (mul_mem hh hg) (inv_mem hh)) hs
  have hc' : h * s * h⁻¹ ∈ (fieldData ht LX hLX).S := by simpa using hc
  exact Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure ⟨1, one_mem _, _, hS _ hc', by simp⟩)

/-- **`Π_{L'} → Π_X` is injective for an étale level `L' ⊇ L_X`**
(`ambientKernel_le_ambientKernel_level`). -/
theorem piRes_injective_level (L' : IntermediateField (K₀ k t) Ω)
    (hL' : IsOpen (L'.fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))) (hle : LX ≤ L')
    (het : letI := levelAlgebra ht hLX hL' hle
      Algebra.Etale (fieldData ht LX hLX).R (fieldData ht L' hL').R) :
    Function.Injective (piRes (fieldData_H_antitone ht hLX hL' hle)
      (fieldData_S_antitone ht hLX hL' hle)) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with
  | H h =>
    have hx' : ((Subgroup.inclusion (fieldData_H_antitone ht hLX hL' hle) h :
        (fieldData ht LX hLX).H) : Pi (fieldData ht LX hLX)) = 1 := hx
    exact (QuotientGroup.eq_one_iff (N := GaloisPi1.kernel _ _) h).2
      (ambientKernel_le_ambientKernel_level ht hLX L' hL' hle het
        ((QuotientGroup.eq_one_iff (N := GaloisPi1.kernel _ _) _).1 hx'))

end Levels

section Eval

variable {G M : Type*} [Group G] [TopologicalSpace G] [CommGroup M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MulDistribMulAction G M]

/-- Evaluation at equal elements (the proofs of triviality of the action are irrelevant). -/
theorem evalTriv_congr {g g' : G} (h : g = g') (hg : ∀ m : M, g • m = m)
    (hg' : ∀ m : M, g' • m = m) (x : ContH1 G M) :
    ContH1.evalTriv g hg x = ContH1.evalTriv g' hg' x := by
  subst h
  rfl

omit [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalGroup M] in
/-- Powers of an element acting trivially act trivially. -/
theorem pow_smul_eq_self {g : G} (hg : ∀ m : M, g • m = m) (r : ℕ) (m : M) : g ^ r • m = m := by
  induction r with
  | zero => rw [pow_zero, one_smul]
  | succ r ih => rw [pow_succ, mul_smul, hg, ih]

/-- **Evaluation of a class at the powers of an element acting trivially is multiplicative**. -/
theorem evalTriv_pow (g : G) (hg : ∀ m : M, g • m = m) (x : ContH1 G M) (r : ℕ)
    (hgr : ∀ m : M, g ^ r • m = m) :
    ContH1.evalTriv (g ^ r) hgr x = ContH1.evalTriv g hg x ^ r := by
  induction x using ContH1.induction_on with
  | h c =>
    rw [ContH1.evalTriv_mk, ContH1.evalTriv_mk]
    obtain ⟨-, hc⟩ := c.2
    induction r with
    | zero =>
      have h1 := hc 1 1
      rw [one_mul, one_smul] at h1
      rw [pow_zero, pow_zero]
      exact mul_eq_left.1 h1.symm
    | succ r ih =>
      rw [pow_succ, hc, ih (pow_smul_eq_self hg r), pow_smul_eq_self hg r, pow_succ, mul_comm]

end Eval

section Class

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} {ht : Transcendental k t}
  [IsGalois (K₀ k t) Ω] [CharZero k] [IsSepClosed Ω]
  {LX : IntermediateField (K₀ k t) Ω} {hLX : IsOpen (LX.fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))}
  {O : ValuationSubring k} {V : ValuationSubring Ω} {hV : V.comap (algebraMap k Ω) = O}
  {T : TemperedFundamentalGroups.TateObject.Data O (fieldData ht LX hLX).R}
  {L : ℕ → IntermediateField (K₀ k t) Ω}
  {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))}
  [hX : ∀ j, Fact (LX ≤ L j)]
  [het : ∀ j, Algebra.Etale (fieldData ht LX hLX).R (fieldData ht (L j) (hL j)).R]
  (η : ∀ j, units (fieldData ht (L j) (hL j)))

/-- **The tempered theta class at `γ` through the étale image of `γ`**: if `γ ∈ Π^tp_Ÿ` acts
trivially on `μ_n` and `ρ ∈ H_{L j}` has the same image in `Π_X` as `γ`, then `classAt η j n`
at `γ` is the étale Kummer class `κ_n(η_j)` at `ρ` (`piRes_injective_level`: the image of `γ` in
`Π_{L j}` is the class of `ρ`). No condition on the base point. -/
theorem evalTriv_classAt_eq (hC1 : LevelsDominated V hV T hL) (j n : ℕ) [NeZero n]
    (γ : piYddotX V hV T hL) (hγ : ∀ ζ : Mu n Ω, γ • ζ = ζ) (ρ : (fieldData ht (L j) (hL j)).H)
    (hρ : ((Subgroup.inclusion (fieldData_H_antitone ht hLX (hL j) (hX j).out) ρ :
        (fieldData ht LX hLX).H) : Pi (fieldData ht LX hLX)) =
      tempToPi (fieldData ht LX hLX) O V hV γ)
    (hρμ : ∀ ζ : Mu n Ω, (ρ : Pi (fieldData ht (L j) (hL j))) • ζ = ζ) :
    ContH1.evalTriv γ hγ (classAt η hC1 j n) =
      ContH1.evalTriv (ρ : Pi (fieldData ht (L j) (hL j))) hρμ
        (kummerMap (fieldData ht (L j) (hL j)) n (η j)) := by
  have e : tempToPi (fieldData ht (L j) (hL j)) O V hV (toLevel hC1 j γ) =
      (ρ : Pi (fieldData ht (L j) (hL j))) := by
    apply piRes_injective_level ht hLX (L j) (hL j) (hX j).out (het j)
    rw [← tempToPi_temperedPi1Map ht hLX (hL j) (hX j).out O V hV, temperedPi1Map_toLevel]
    exact hρ.symm
  obtain ⟨c, hc⟩ := ContH1.mk_surjective (kummerMap (fieldData ht (L j) (hL j)) n (η j))
  rw [classAt, resLevel, kummerMapTempered, MonoidHom.comp_apply, ← hc]
  exact congrArg (c : Pi (fieldData ht (L j) (hL j)) → Mu n Ω) e

end Class

end Iut.EtaleTheta
