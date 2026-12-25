/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TempSlimPiY

/-!
# The published input `TempSlimPiX` and temp-slimness of `Π^tp_Y` ([EtTh] Prop. 2.11)

[EtTh] Prop. 2.11 is stated for `Π` an open subgroup of the tempered (or profinite) fundamental
group of a hyperbolic orbicurve over a finite extension of `ℚ_p`. Its proof is "the
temp-slimness [i.e. the triviality of the centralizers of all open subgroups] of `Δ, Π`
[cf. [Mzk14], Example 3.10]" (references/etth.txt, Prop. 2.11 and its proof). [Mzk14] =
[SemiAnbd] Example 3.10 (references/semianbd.txt, last paragraph of Example 3.10): for a smooth
log curve over a finite extension `K` of `ℚ_p`, "both `Δ` and `Π` are temp-slim",
`Π = π₁^temp(X_K)`, `Δ` the geometric tempered fundamental group.

* `TateObject.TempSlimPiX`: `Π^tp_X` is temp-slim, `X` the Tate curve minus the origin.
  **Named debt, published**: [SemiAnbd] Example 3.10, last sentence. The identification of
  `temperedPi1` (`tempered-fundamental-groups`) with André's `π₁^temp` is the one of that
  dependency (its Theorem A).
* **`TateObject.tempSlim_piY_of_tempSlimPiX`** (proved): `Π^tp_Y` is open in `Π^tp_X`, so
  `TempSlimPiX` gives `TempSlim Π^tp_Y`. This is exactly the hypothesis `hPY` of the consumers
  of [EtTh] Prop. 2.11 in `Env/*` (`Env.mem_openCentralizers_envY`,
  `Env.apply_mem_range_inlY_iff`, `Env.cyclotomicRigidity_env`, …) for `PY = Π^tp_Y`.
* **`TateObject.mem_range_inl_iff_piY_of_tempSlimPiX`**,
  **`TateObject.apply_mem_range_inl_iff_piY_of_tempSlimPiX`** (proved from `TempSlimPiX`):
  [EtTh] Prop. 2.11(ii) / Cor. 2.19(i) (first step) for `Π^tp_Y[μ] = μ ⋊ Π^tp_Y` (`μ` discrete,
  the action with open kernel): `μ` is the union of the centralizers of the open subgroups, and
  isomorphisms of *topological* groups of such envelopes preserve `μ`.

## History (MR13, P-PiYFIOpen)

The consumers used to recover `μ` as the union of the centralizers of the *finite-index*
subgroups and to allow arbitrary abstract group isomorphisms. That needed "finite-index
slimness" `FISlim Π^tp_Y`, which is not a published statement, and was reduced here to
`TempSlimPiX` plus `PiYFIOpen` ("every finite-index subgroup of `Π^tp_Y` is open"; no published
source, possibly false). The isomorphisms that occur are isomorphisms of mono-theta environments,
which are isomorphisms of topological groups (`MonoThetaEnv.Iso.e : M.G ≃ₜ* M'.G`), so the
consumers now use open subgroups (`openCentralizers`, `MonoThetaEnv.mu`). `FISlim` and `PiYFIOpen`
are deleted.
-/

universe u

namespace Iut.EtaleTheta

open TemperedFundamentalGroups SemidirectProduct
open scoped Envelope

namespace TateObject

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] [IsReduced R] {A : Type u} [Group A]
  [MulSemiringAction A R] [Subsingleton A] (T : TemperedFundamentalGroups.TateObject.Data O R)
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

/-- **Debt (published): `Π^tp_X` is temp-slim** — [SemiAnbd] = [Mzk14] Example 3.10, last
sentence ("both `Δ` and `Π` are temp-slim", `Π = π₁^temp(X_K)` for a smooth log curve over a
finite extension of `ℚ_p`); for `X` the Tate curve minus the origin (e.g. `X̲_v` of the initial
Θ-data at `v ∈ V^bad`, `tempSlim_piYTemp`). -/
def TempSlimPiX : Prop :=
  TemperedFundamentalGroups.TempSlim (temperedPi1 O R A V hV)

/-- **`Π^tp_Y` is temp-slim**, given `TempSlimPiX` ([SemiAnbd] Ex. 3.10): `Π^tp_Y` is an open
subgroup of `Π^tp_X`. This is the hypothesis of [EtTh] Prop. 2.11 for `Π = Π^tp_Y`. -/
theorem tempSlim_piY_of_tempSlimPiX (h : TempSlimPiX (R := R) (A := A) V hV) :
    Iut.EtaleTheta.TempSlim (piY (A := A) T V hV) :=
  TemperedFundamentalGroups.TempSlim.of_isOpen h (isOpen_piY T V hV)

variable {μ : Type*} [CommGroup μ] [TopologicalSpace μ] [DiscreteTopology μ]

/-- **[EtTh], Prop. 2.11(ii) for `Π^tp_Y[μ]`**, given `TempSlimPiX`: for `μ` discrete and an
action of `Π^tp_Y` on `μ` with open kernel, `μ` is the union of the centralizers of the open
subgroups of `μ ⋊ Π^tp_Y` (`Envelope.mem_range_inl_iff`). -/
theorem mem_range_inl_iff_piY_of_tempSlimPiX (h : TempSlimPiX (R := R) (A := A) V hV)
    {φ : piY (A := A) T V hV →* MulAut μ} (hφ : IsOpen (φ.ker : Set (piY (A := A) T V hV)))
    (x : μ ⋊[φ] piY (A := A) T V hV) :
    x ∈ (inl : μ →* μ ⋊[φ] piY (A := A) T V hV).range ↔
      ∃ W : Subgroup (μ ⋊[φ] piY (A := A) T V hV),
        IsOpen (W : Set (μ ⋊[φ] piY (A := A) T V hV)) ∧
        x ∈ Subgroup.centralizer (W : Set (μ ⋊[φ] piY (A := A) T V hV)) :=
  Envelope.mem_range_inl_iff (tempSlim_piY_of_tempSlimPiX T V hV h) hφ x

/-- **[EtTh], Cor. 2.19(i) (first step) for `Π^tp_Y[μ]`**, given `TempSlimPiX`: an isomorphism of
topological groups of cyclotomic envelopes of `Π^tp_Y` (for two Tate data; `μ`, `μ'` discrete,
actions with open kernel) preserves the cyclotomic subgroups. -/
theorem apply_mem_range_inl_iff_piY_of_tempSlimPiX
    (T' : TemperedFundamentalGroups.TateObject.Data O R) (h : TempSlimPiX (R := R) (A := A) V hV)
    {μ' : Type*} [CommGroup μ'] [TopologicalSpace μ'] [DiscreteTopology μ']
    {φ : piY (A := A) T V hV →* MulAut μ} {φ' : piY (A := A) T' V hV →* MulAut μ'}
    (hφ : IsOpen (φ.ker : Set (piY (A := A) T V hV)))
    (hφ' : IsOpen (φ'.ker : Set (piY (A := A) T' V hV)))
    (e : (μ ⋊[φ] piY (A := A) T V hV) ≃ₜ* (μ' ⋊[φ'] piY (A := A) T' V hV))
    (x : μ ⋊[φ] piY (A := A) T V hV) :
    e x ∈ (inl : μ' →* μ' ⋊[φ'] piY (A := A) T' V hV).range ↔
      x ∈ (inl : μ →* μ ⋊[φ] piY (A := A) T V hV).range :=
  Envelope.apply_mem_range_inl_iff (tempSlim_piY_of_tempSlimPiX T V hV h)
    (tempSlim_piY_of_tempSlimPiX T' V hV h) hφ hφ' e x

end TateObject

end Iut.EtaleTheta
