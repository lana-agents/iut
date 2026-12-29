/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.CoverEtaleProof
import Iut.Multiradial.MonoTheta.ThetaClassV

/-!
# [EtTh] Def. 2.5(i) for the genuine `Π_v`, `v ∈ V^bad` (WP-ITR)

The Θ-data require at `v ∈ V^bad` that `X̲_v` be a theta-root model (the field
`bad_theta_model` of `LocalThetaData`, `isThetaRootModel_Xv`): `X̲_v` is of type
`(1, ℓ-tors)` ([EtTh] Def. 2.1, with `E_v[ℓ] ⊆ E_v(K_v)`) and `M` is the graph line `μ_ℓ` of the
Tate structure `tateS hv`. That is [EtTh] Def. 2.5(i) **in the record model**: the graph quotient
is that of `K_v^×/q_v^ℤ`, not the quotient `Π^tp_X ↠ ℤ` of the tempered group.

This file states the first clause of [EtTh] Def. 2.5(i) on the genuine tempered groups at `v`
(the instances at the data of `X̲_v` of the generic statements of `EtaleTheta/ThetaRootTemp.lean`):

* **`ThetaRootTempV hv`**: `Π^tp_Y ≤ ι(Π^tp_X̲_v)`, i.e. the quotient of `Π^tp_{X_v}` defining
  `X̲_v → X_v` factors through the graph character `Π^tp_{X_v} ↠ ℤ` of the Tate model. A
  statement about the constructed groups; **not proved**.
* `CoverEtaleV D v`: `R_{X_v} → R_{X̲_v}` is finite étale. **Proved** (`coverEtaleV`, WP-CEV:
  the generic `CoordChange.coverEtale` of `EtaleTheta/CoverEtaleProof.lean`).
* `ThetaRootFieldV hv`: the field-theoretic input at level `j = ℓ − 1` (`N_j = 2ℓ`, so `ℓ ∣ N_j`).
  **No published source in this form, not proved.** Expected true because `bad_theta_model` holds:
  it gives `E_v[ℓ] ⊆ E_v(K_v)` and `M = μ_ℓ`, the two conditions the expected proof uses
  (`ThetaRootTemp.lean`); that argument is on paper only, so it is possibly false as formalised.

**Proved**: `thetaRootTempV_of` (`CoverEtaleV ∧ ThetaRootFieldV ⇒ ThetaRootTempV`, an instance of
`CoordChange.thetaRootTemp_of`, which uses MR14's proved `zM`), `coverEtaleV`, and hence
`thetaRootTempV_of_field` (`ThetaRootFieldV ⇒ ThetaRootTempV`). `ThetaRootTempV` itself is **not**
proved: its remaining input `ThetaRootFieldV` is open. `isThetaRootModel_Xv` is the
record-model condition at `v`, by definition (a projection of the field `bad_theta_model` of `D`).

None of these statements is used by `Iut.Multiradial.thm311`. The second clause of [EtTh]
Def. 2.5(i) (the `{±1}`-structure of [EtTh] Thm. 1.10(iii)) is not formalised.
-/

open TemperedFundamentalGroups

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.Multiradial.PrimeStrip NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-- **The record-model condition at `v`** (by definition: the field `bad_theta_model` of the
local data of `D`). -/
theorem isThetaRootModel_Xv (hv : v ∈ D.VBad) :
    (Xv D v).IsThetaRootModel D.prime.ℓ (tateS hv) :=
  D.localData.bad_theta_model v hv

variable (D v) in
/-- **The genuine cover `X̲_v → X_v` is finite étale** on coordinate rings
(`CoordChange.CoverEtale` at the cover of `v`). Proved: `coverEtaleV`. -/
def CoverEtaleV : Prop :=
  CoordChange.CoverEtale (Xv D v).E (hgp_Xv_le (D := D) (v := v))

variable (D v) in
/-- **`CoverEtaleV` holds** (an instance of the generic `CoordChange.coverEtale`, proved from
pi1's inertia criterion and MR14's étale `[m]`). Holds for every `v`, not only `v ∈ V^bad`, and
uses about `X̲_v` only the inclusion `hgp_Xv_le` of its Galois data in those of `X_v`. -/
theorem coverEtaleV : CoverEtaleV D v :=
  CoordChange.coverEtale (Xv D v).E (hgp_Xv_le (D := D) (v := v))

variable (hv : v ∈ D.VBad)

/-- **The field-theoretic input at `v`** (`CoordChange.ThetaRootField` at the data of `X̲_v`, level
`j = ℓ − 1`, `N_j = 2ℓ`). No published source in this form; **not proved**; expected true by
`isThetaRootModel_Xv` (see the module docstring), possibly false as formalised. -/
def ThetaRootFieldV : Prop :=
  CoordChange.ThetaRootField (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) (Xv D v).level
    (Xv D v).M (tateS hv).hC ((Xv D v).level - 1)

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- **[EtTh] Def. 2.5(i), first clause, for the genuine `Π_v`**: `Π^tp_Y ≤ ι(Π^tp_X̲_v)`
(`CoordChange.ThetaRootTemp` at the data of `X̲_v`). **Not proved**; see `thetaRootTempV_of`. -/
def ThetaRootTempV : Prop :=
  CoordChange.ThetaRootTemp twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff hgp_Xv_le
    (tateS hv).hC (Vv_comap D v)

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- **Reduction at `v`**: `CoverEtaleV` and `ThetaRootFieldV` imply `ThetaRootTempV` (an
instance of `CoordChange.thetaRootTemp_of`, from MR14's proved `zM`). -/
theorem thetaRootTempV_of (hE : CoverEtaleV D v) (hF : ThetaRootFieldV hv) : ThetaRootTempV hv :=
  CoordChange.thetaRootTemp_of (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    hgp_Xv_le (tateS hv).hC (Vv_comap D v) hE _ hF

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- **Reduction at `v`, without `CoverEtaleV`**: `ThetaRootFieldV ⇒ ThetaRootTempV`
(`thetaRootTempV_of` with the proved `coverEtaleV`). -/
theorem thetaRootTempV_of_field (hF : ThetaRootFieldV hv) : ThetaRootTempV hv :=
  thetaRootTempV_of hv (coverEtaleV D v) hF

end Iut.Multiradial.MonoTheta

end

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
