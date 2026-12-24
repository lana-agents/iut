/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.ThetaSystem

/-!
# The theta quotient of a cover `X̲ → X`: `l·Δ_Θ` ([EtTh] §2, Prop. 2.12)

For the curve `X̲` of type `(1, ℓ-tors)` ([EtTh] Def. 2.1, 2.5) the cyclotome of the mono-theta
environment is **not** computed from the geometric fundamental group `Δ_X̲` of `X̲` alone.
[EtTh] (l.2318–2335, before Prop. 2.12) writes a superscript `Θ` for the quotients of the
fundamental groups of the coverings of `X` (`X = E ∖ {O}`, the once-punctured curve) by
`Ker(Δ_X ↠ Δ_X^Θ)`, the kernel taken **in `Δ_X`**:

  `Π_X̲^Θ := Π_X̲ / Ker(Δ_X ↠ Δ_X^Θ)`,

and the commutator subgroup `[Δ_X̲^Θ, Δ_X̲^Θ]` is `l·Δ_Θ ⊆ Δ_Θ ⊆ Δ_X^Θ`: Prop. 2.12(i) (stated for
`X̿`) gives `l·Δ_Θ ⊆ [Δ, Δ]` for `X̿ ⊆ X̲`, the reverse inclusion is the theta-group / Weil
pairing structure, and Rem. 2.12.1 (`Ker(Δ^Θ ↠ Δ^ell) = Δ_Θ` on `X̲`, cusp inertia) is why one
must use `l·Δ_Θ`.
The inputs `Π|_{l·Δ_Θ}` and `Ker(Π_Y̲ ↠ (Π_Y̲)^Θ)` of the cyclotomic rigidity algorithm ([EtTh]
Cor. 2.18(i), 2.19(i)) are the preimages of `l·Δ_Θ` and of `1` in `Π_X̲`.

The intrinsic theta quotient of `Δ_X̲` (`ThetaDelta.lean`, `thetaSubTemp`, `thetaKernelTemp` for
the Galois data of `X̲`) is a different object: `Δ_X̲` is free on `l + 1` generators (`X̲` has `l`
cusps), so `[Δ_X̲, Δ_X̲] / [Δ_X̲, [Δ_X̲, Δ_X̲]] ≅ ∧² Ẑ^{l+1}` is not a cyclotome, and
`[Δ_X̲, [Δ_X̲, Δ_X̲]]` is strictly smaller than `Δ_X̲ ∩ [Δ_X, [Δ_X, Δ_X]]` (e.g. for `Δ_X` free on
`a, b` and `Δ_X̲ = ⟨a, b^l⟩^{norm}`, the commutator `[b, [a, b]]` lies in `[Δ_X, [Δ_X, Δ_X]]`
but its class in `Δ_X̲^{ab} ≅ Ẑ^{l+1}` is `2e₁ − e₀ − e₂ ≠ 0`). The two versions agree only for
`l = 1`. This file builds the [EtTh] version from a cover.

## Setting

Two Galois data `D₁` (the cover `X̲`) and `D₂` (the base `X`) of the same `t`-line in the same `Ω`,
with `D₁.H ≤ D₂.H` and `D₁.H_L ≤ D₂.H_L` (for the model orbicurves: `Genuine.Hgp_le`).

## Main definitions

* `coverPiMap : Π_X̲ → Π_X` (the map induced by the inclusions `H₁ ≤ H₂`, `S₁ ⊆ S₂`), continuous,
  over `G_k` (`piToGk_coverPiMap`); `coverDeltaMap : Δ_X̲ → Δ_X`.
* `coverThetaSub`: **`l·Δ_Θ = [Δ_X̲^Θ, Δ_X̲^Θ] ⊆ Δ_X^Θ`**, `Δ_X̲^Θ` the image of `Δ_X̲` in `Δ_X^Θ`.
* `coverThetaSubTemp`, `coverDeltaThetaSubTemp`, `coverThetaKernelTemp`: the preimages in
  `Π^tp_X̲` of `l·Δ_Θ`, of `Δ_Θ` and of `Ker(Δ_X ↠ Δ_X^Θ)` (through `Π^tp_X̲ → Π_X̲ → Π_X`). With
  the ambient group `Π^tp_X̲`, the cyclotome seen by the cyclotomic rigidity algorithm
  (commutators of `Δ_X̲`) is `l·Δ_Θ`, whatever the class: the `l`-th root of the theta class
  ([EtTh] §2) or the theta class of `X` itself restricted to a cover through which `Ÿ → X`
  factors (then the pairing is `l` times an isomorphism). `Δ_Θ` (the case `l = 1`) is the
  cyclotome only for the ambient group `Π_X`.

## Main results

* `coverThetaKernelTemp_le_coverThetaSubTemp`, `coverThetaSubTemp_le_coverDeltaThetaSubTemp`,
  `augT_eq_one_of_mem_coverDeltaThetaSubTemp`;
* `coverThetaSub_le_thetaSubD`: `l·Δ_Θ ⊆ Δ_Θ`;
* `thetaKernelTemp_le_coverThetaKernelTemp`, `thetaSubTemp_le_coverThetaSubTemp`: the intrinsic
  subgroups of `X̲` are contained in the [EtTh] ones.
-/

open scoped commutatorElement

open AffOrbicurve Pi1.Orbifold KummerTheory KummerTheory.Curve TemperedFundamentalGroups
  TemperedFundamentalGroups.Kummer

noncomputable section

universe u

namespace Iut.EtaleTheta.Env

/-- A homomorphism maps `[[G, G], G]` into `[[H, H], H]`. -/
theorem map_thetaKernel_le {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (thetaKernel G).map f ≤ thetaKernel H := by
  simp only [thetaKernel, commutator_def, Subgroup.map_commutator]
  exact Subgroup.commutator_mono (Subgroup.commutator_mono le_top le_top) le_top

section Cover

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  {D₁ D₂ : GaloisData k t} [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  (hH : D₁.H ≤ D₂.H) (hHL : D₁.HL ≤ D₂.HL)

omit [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω] in
include hHL in
/-- The inertia generators of the cover are inertia generators of the base. -/
theorem S_subset_of_HL_le : D₁.S ⊆ D₂.S := fun _ hσ => ⟨hHL hσ.1, hσ.2⟩

/-- **`Π_X̲ → Π_X`**, induced by `H₁ ≤ H₂` and `S₁ ⊆ S₂`. -/
def coverPiMap : Pi D₁ →* Pi D₂ :=
  QuotientGroup.map _ _ (Subgroup.inclusion hH)
    (GaloisPi1.kernel_le_comap hH (S_subset_of_HL_le hHL))

omit [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω] in
theorem coverPiMap_mk (h : D₁.H) :
    coverPiMap hH hHL (h : Pi D₁) = (Subgroup.inclusion hH h : Pi D₂) := rfl

omit [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω] in
theorem continuous_coverPiMap : Continuous (coverPiMap hH hHL) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
  exact QuotientGroup.continuous_mk.comp (continuous_inclusion hH)

/-- `Π_X̲ → Π_X` lies over `G_k`. -/
theorem piToGk_coverPiMap (γ : Pi D₁) : piToGk D₂ (coverPiMap hH hHL γ) = piToGk D₁ γ := by
  induction γ using QuotientGroup.induction_on with
  | H h =>
    change hToGk D₂ (Subgroup.inclusion hH h) = hToGk D₁ h
    ext x
    change algebraMap (kbar k Ω) Ω (hToGk D₂ (Subgroup.inclusion hH h) x) =
      algebraMap (kbar k Ω) Ω (hToGk D₁ h x)
    rw [algebraMap_hToGk_apply, algebraMap_hToGk_apply]
    rfl

/-- **`Δ_X̲ → Δ_X`**. -/
def coverDeltaMap : deltaPi D₁ →* deltaPi D₂ :=
  ((coverPiMap hH hHL).comp (deltaPi D₁).subtype).codRestrict (deltaPi D₂) fun γ => by
    change piToGk D₂ (coverPiMap hH hHL γ) = 1
    rw [piToGk_coverPiMap]
    exact γ.2

theorem coe_coverDeltaMap (γ : deltaPi D₁) :
    (coverDeltaMap hH hHL γ : Pi D₂) = coverPiMap hH hHL γ := rfl

/-- **`Δ_X̲^Θ ⊆ Δ_X^Θ`**: the image of `Δ_X̲` in the theta quotient of the base. -/
def coverDeltaTheta : Subgroup (deltaTheta D₂) :=
  ((toDeltaTheta D₂).comp (coverDeltaMap hH hHL)).range

/-- **`l·Δ_Θ := [Δ_X̲^Θ, Δ_X̲^Θ] ⊆ Δ_X^Θ`** ([EtTh] Prop. 2.12(i) for `X̿ ⊆ X̲`; Rem. 2.12.1). -/
def coverThetaSub : Subgroup (deltaTheta D₂) :=
  ⁅coverDeltaTheta hH hHL, coverDeltaTheta hH hHL⁆

/-- `l·Δ_Θ ⊆ Δ_Θ`. -/
theorem coverThetaSub_le_thetaSubD : coverThetaSub hH hHL ≤ thetaSubD D₂ := by
  rw [thetaSubD_eq_commutator, commutator_def]
  exact Subgroup.commutator_mono le_top le_top

/-- `[Δ_X̲, Δ_X̲]` maps onto `l·Δ_Θ`. -/
theorem map_commutator_coverDeltaMap :
    (commutator (deltaPi D₁)).map ((toDeltaTheta D₂).comp (coverDeltaMap hH hHL)) =
      coverThetaSub hH hHL := by
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, coverThetaSub,
    coverDeltaTheta]

variable (O : ValuationSubring k) (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)

/-- **`Π^tp_X̲|_{l·Δ_Θ}`**: the elements of `Π^tp_X̲` whose image in `Π_X` lies in `Δ_X` and maps
into `l·Δ_Θ ⊆ Δ_X^Θ` (the input `Π|_{(l·Δ_Θ)}` of [EtTh] Cor. 2.18(i), 2.19(i), before
intersecting with `Π^tp_Ÿ̲`). -/
def coverThetaSubTemp : Subgroup (TempPi D₁ O V hV) :=
  (((coverThetaSub hH hHL).comap (toDeltaTheta D₂)).map (deltaPi D₂).subtype).comap
    ((coverPiMap hH hHL).comp (tempToPi D₁ O V hV))

/-- **`Π^tp_X̲|_{Δ_Θ}`**: the elements of `Π^tp_X̲` whose image in `Π_X` lies in `Δ_X` and maps
into `Δ_Θ ⊆ Δ_X^Θ` (`thetaSubD`, the cyclotome of the base). **Not** an input of the cyclotomic
rigidity algorithm on `Π^tp_X̲` unless `l = 1`: commutators of `Δ_X̲` only reach `l·Δ_Θ`
(`coverThetaSubTemp`), while e.g. a cusp-inertia generator lies here and maps to a generator of
`Δ_Θ`. -/
def coverDeltaThetaSubTemp : Subgroup (TempPi D₁ O V hV) :=
  (((thetaSubD D₂).comap (toDeltaTheta D₂)).map (deltaPi D₂).subtype).comap
    ((coverPiMap hH hHL).comp (tempToPi D₁ O V hV))

/-- **`Ker(Π^tp_X̲ ↠ (Π^tp_X̲)^Θ)`**: the elements of `Π^tp_X̲` whose image in `Π_X` lies in
`Ker(Δ_X ↠ Δ_X^Θ) = [Δ_X, [Δ_X, Δ_X]]` ([EtTh] l.2318–2335; the input `Ker(Π_Y̲ ↠ (Π_Y̲)^Θ)` of
Cor. 2.19(i), before intersecting with `Π^tp_Ÿ̲`). -/
def coverThetaKernelTemp : Subgroup (TempPi D₁ O V hV) :=
  ((thetaKernel (deltaPi D₂)).map (deltaPi D₂).subtype).comap
    ((coverPiMap hH hHL).comp (tempToPi D₁ O V hV))

variable {hH hHL O V hV}

theorem mem_coverThetaSubTemp_iff {γ : TempPi D₁ O V hV} :
    γ ∈ coverThetaSubTemp hH hHL O V hV ↔
      ∃ x : deltaPi D₂, toDeltaTheta D₂ x ∈ coverThetaSub hH hHL ∧
        (x : Pi D₂) = coverPiMap hH hHL (tempToPi D₁ O V hV γ) := Iff.rfl

theorem coverThetaKernelTemp_le_coverThetaSubTemp :
    coverThetaKernelTemp hH hHL O V hV ≤ coverThetaSubTemp hH hHL O V hV := by
  rintro γ ⟨x, hx, hxe⟩
  refine ⟨x, ?_, hxe⟩
  change toDeltaTheta D₂ x ∈ coverThetaSub hH hHL
  have hk : x ∈ (toDeltaTheta D₂).ker := by
    rw [toDeltaTheta, QuotientGroup.ker_mk']
    exact hx
  rw [MonoidHom.mem_ker.1 hk]
  exact one_mem _

/-- `Π^tp_X̲|_{l·Δ_Θ} ⊆ Π^tp_X̲|_{Δ_Θ}`. -/
theorem coverThetaSubTemp_le_coverDeltaThetaSubTemp :
    coverThetaSubTemp hH hHL O V hV ≤ coverDeltaThetaSubTemp hH hHL O V hV := by
  rintro γ ⟨x, hx, hxe⟩
  exact ⟨x, coverThetaSub_le_thetaSubD hH hHL hx, hxe⟩

theorem coverThetaKernelTemp_le_coverDeltaThetaSubTemp :
    coverThetaKernelTemp hH hHL O V hV ≤ coverDeltaThetaSubTemp hH hHL O V hV :=
  coverThetaKernelTemp_le_coverThetaSubTemp.trans coverThetaSubTemp_le_coverDeltaThetaSubTemp

/-- The augmentation is trivial on `Π^tp_X̲|_{Δ_Θ}`. -/
theorem augT_eq_one_of_mem_coverDeltaThetaSubTemp {γ : TempPi D₁ O V hV}
    (hγ : γ ∈ coverDeltaThetaSubTemp hH hHL O V hV) : augT D₁ O V hV γ = 1 := by
  obtain ⟨x, -, hxe⟩ := hγ
  change piToGk D₁ (tempToPi D₁ O V hV γ) = 1
  rw [← piToGk_coverPiMap hH hHL]
  change piToGk D₂ ((coverPiMap hH hHL).comp (tempToPi D₁ O V hV) γ) = 1
  rw [← hxe]
  exact x.2

/-- The augmentation is trivial on `Π^tp_X̲|_{l·Δ_Θ}`. -/
theorem augT_eq_one_of_mem_coverThetaSubTemp {γ : TempPi D₁ O V hV}
    (hγ : γ ∈ coverThetaSubTemp hH hHL O V hV) : augT D₁ O V hV γ = 1 := by
  obtain ⟨x, -, hxe⟩ := hγ
  change piToGk D₁ (tempToPi D₁ O V hV γ) = 1
  rw [← piToGk_coverPiMap hH hHL]
  change piToGk D₂ ((coverPiMap hH hHL).comp (tempToPi D₁ O V hV) γ) = 1
  rw [← hxe]
  exact x.2

/-- **The intrinsic theta kernel of `X̲` is contained in the [EtTh] one**:
`[Δ_X̲, [Δ_X̲, Δ_X̲]] ↦ [Δ_X, [Δ_X, Δ_X]]`. -/
theorem thetaKernelTemp_le_coverThetaKernelTemp :
    thetaKernelTemp D₁ O V hV ≤ coverThetaKernelTemp hH hHL O V hV := by
  rintro γ ⟨x, hx, hxe⟩
  refine ⟨coverDeltaMap hH hHL x, map_thetaKernel_le _ ⟨x, hx, rfl⟩, ?_⟩
  change coverPiMap hH hHL x = coverPiMap hH hHL (tempToPi D₁ O V hV γ)
  rw [← hxe]
  rfl

/-- **The intrinsic `Π|_{Δ_Θ}` of `X̲` is contained in the [EtTh] `Π|_{l·Δ_Θ}`**:
`[Δ_X̲, Δ_X̲] ↦ l·Δ_Θ`. -/
theorem thetaSubTemp_le_coverThetaSubTemp :
    thetaSubTemp D₁ O V hV ≤ coverThetaSubTemp hH hHL O V hV := by
  rintro γ ⟨x, hx, hxe⟩
  refine ⟨coverDeltaMap hH hHL x, ?_, ?_⟩
  · change toDeltaTheta D₁ x ∈ thetaSubD D₁ at hx
    obtain ⟨c, hc, hcx⟩ := hx
    have hck : c⁻¹ * x ∈ thetaKernel (deltaPi D₁) := by
      rw [← QuotientGroup.eq]
      exact hcx
    have h1 : coverDeltaMap hH hHL (c⁻¹ * x) ∈ (toDeltaTheta D₂).ker := by
      rw [toDeltaTheta, QuotientGroup.ker_mk']
      exact map_thetaKernel_le _ ⟨_, hck, rfl⟩
    have h2 : toDeltaTheta D₂ (coverDeltaMap hH hHL c) ∈ coverThetaSub hH hHL := by
      rw [← map_commutator_coverDeltaMap]
      exact ⟨c, hc, rfl⟩
    have e : x = c * (c⁻¹ * x) := (mul_inv_cancel_left c x).symm
    change toDeltaTheta D₂ (coverDeltaMap hH hHL x) ∈ coverThetaSub hH hHL
    rw [e, map_mul, map_mul, MonoidHom.mem_ker.1 h1, mul_one]
    exact h2
  · change coverPiMap hH hHL x = coverPiMap hH hHL (tempToPi D₁ O V hV γ)
    rw [← hxe]
    rfl

end Cover

end Iut.EtaleTheta.Env
