/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.CyclotomicEnvelope
import Iut.EtaleTheta.Env.Envelope
import Iut.EtaleTheta.TemperedCovering
import TemperedFundamentalGroups.Andre.TempSlim

/-!
# Temp-slimness of `Π^tp_Y` and [EtTh] Cor. 2.19(i) for `Π^tp_Y[μ]`

`CyclotomicEnvelope.lean` proves [EtTh], Prop. 2.11(ii) / Cor. 2.19(i) (first step) for a
temp-slim `P`. Here `P` is the actual tempered fundamental group `Π^tp_Y = TateObject.piY` of the
`ℤ`-covering of the Tate curve: by `tempered-fundamental-groups` (`Andre/TempSlim.lean`,
[Mzk14], Example 3.10) `Π^tp_Y` is temp-slim given **`VerticialTempSlim`** — some verticial
subgroup of André's tower satisfies `HI` (the specialization theorem M2) and is temp-slim
(slimness of the decomposition group of a component). That is the only remaining input; the
argument from it is proved.

* **`tempSlim_piY`**: `VerticialTempSlim → TempSlim Π^tp_Y`.

The other route to `TempSlim Π^tp_Y` is the published [SemiAnbd] Ex. 3.10 for `Π^tp_X`
(`TempSlimPiX.lean`: `TempSlimPiX`, `tempSlim_piY_of_tempSlimPiX`, and [EtTh] Prop. 2.11(ii) /
Cor. 2.19(i) (first step) for `Π^tp_Y[μ]` in the open-subgroup form). The consumers of
[EtTh] Prop. 2.11(ii) (`Env/*`) take `TempSlim PY` as hypothesis and use isomorphisms of
topological groups; the former finite-index form (shell #29, lead decision 2026-10-26) is
deleted (P-PiYFIOpen).
-/

universe u

namespace Iut.EtaleTheta

open TemperedFundamentalGroups SemidirectProduct
open scoped Envelope

namespace TateObject

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [Subsingleton A] [Finite A] [SMulCommClass A K R]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)
  (T : TemperedFundamentalGroups.TateObject.Data O R)

/-- **`Π^tp_Y` is temp-slim**, given `VerticialTempSlim` (`tempered-fundamental-groups`,
`tempSlim_ker_character`). -/
theorem tempSlim_piY (h : VerticialTempSlim (R := R) (A := A) V hV hp hR) :
    TempSlim (piY (A := A) T V hV) :=
  fun H hH => tempSlim_ker_character V hV hp hR T h H hH

end TateObject

end Iut.EtaleTheta
