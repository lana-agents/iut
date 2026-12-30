/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.CoverEtaleProof
import Iut.EtaleTheta.ThetaRootFieldProof
import Iut.Cor312.ThetaData.TateStructureOfIso
import Iut.Multiradial.MonoTheta.ThetaClassV

/-!
# [EtTh] Def. 2.5(i) for the genuine `Π_v`, `v ∈ V^bad` (WP-ITR, WP-TRF)

The Θ-data require at `v ∈ V^bad` that `X̲_v` be a theta-root model (the field
`bad_theta_model` of `LocalThetaData`, `isThetaRootModel_Xv`): `X̲_v` is of type
`(1, ℓ-tors)` ([EtTh] Def. 2.1, with `E_v[ℓ] ⊆ E_v(K_v)`) and `M` is the graph line `μ_ℓ` of the
Tate structure `tateS hv`. That is [EtTh] Def. 2.5(i) **in the record model**: the graph quotient
is that of `K_v^×/q_v^ℤ`, not the quotient `Π^tp_X ↠ ℤ` of the tempered group.

This file states the first clause of [EtTh] Def. 2.5(i) on the genuine tempered groups at `v`
(the instances at the data of `X̲_v` of the generic statements of `EtaleTheta/ThetaRootTemp.lean`):

* **`ThetaRootTempV hv`**: `Π^tp_Y ≤ ι(Π^tp_X̲_v)`, i.e. the quotient of `Π^tp_{X_v}` defining
  `X̲_v → X_v` factors through the graph character `Π^tp_{X_v} ↠ ℤ` of the Tate model. A
  statement about the constructed groups. **Proved** (`thetaRootTempV`, WP-TRF).
* `CoverEtaleV D v`: `R_{X_v} → R_{X̲_v}` is finite étale. **Proved** (`coverEtaleV`, WP-CEV:
  the generic `CoordChange.coverEtale` of `EtaleTheta/CoverEtaleProof.lean`).
* `ThetaRootFieldV hv`: the field-theoretic input at level `j = ℓ − 1` (`N_j = 2ℓ`, so `ℓ ∣ N_j`).
  No published source in this form. **Proved** (`thetaRootFieldV`, WP-TRF): an instance of
  `CoordChange.thetaRootField_of` (`EtaleTheta/ThetaRootFieldProof.lean`). Its two hypotheses,
  `E_v[ℓ] ⊆ E_v(K_v)` and `M ⊇ μ_ℓ`, come from the record-model condition `bad_theta_model`.

**Proved**: `thetaRootTempV_of` (`CoverEtaleV ∧ ThetaRootFieldV ⇒ ThetaRootTempV`, an instance of
`CoordChange.thetaRootTemp_of`, which uses MR14's proved `zM`), `coverEtaleV`,
`thetaRootTempV_of_field` (`ThetaRootFieldV ⇒ ThetaRootTempV`), `thetaRootFieldV` and hence
**`thetaRootTempV`**. That is, the record-model condition `bad_theta_model` implies the genuine
first clause of [EtTh] Def. 2.5(i) at `v`. The converse (genuine clause ⇒ `M = μ_ℓ`) is not
proved. `isThetaRootModel_Xv` is the record-model condition at `v`, by definition (a projection of
the field `bad_theta_model` of `D`).

None of these statements is used by `Iut.Multiradial.thm311`. The record-model condition stays
a defining condition of `D`: it is part of the data and cannot be derived. The second clause of
[EtTh] Def. 2.5(i) (the `{±1}`-structure of [EtTh] Thm. 1.10(iii)) is not formalised.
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

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
open Iut.Anabelian in
open scoped Classical in
/-- **`ThetaRootFieldV` holds** (WP-TRF): an instance of `CoordChange.thetaRootField_of`, whose
two hypotheses come from the record-model condition `isThetaRootModel_Xv` (the field
`bad_theta_model` of `D`): `|E_v(K_v)[ℓ]| = ℓ²` (transported to the Tate model by `C`,
`card_torsionBy_vc`) and `M = μ_ℓ` (the points `ofUnit ζ`, `ζ^ℓ = 1`, of the Tate structure,
whose coordinates in the model `C • E_v` are those of `P(ζ)`, `iso_x`, `iso_y`). `ℓ` is odd since
`ℓ ≥ 5`. Uses about `X̲_v` only `bad_theta_model`. -/
theorem thetaRootFieldV : ThetaRootFieldV hv := by
  obtain ⟨⟨hp, hlev, -, -, -, hcard⟩, hM⟩ := isThetaRootModel_Xv hv
  have h5 := D.prime.five_le
  have hodd : Odd (Xv D v).level := by rw [hlev]; exact hp.odd_of_ne_two (by omega)
  have hj : (Xv D v).level - 1 + 1 = (Xv D v).level :=
    Nat.sub_add_cancel (by rw [hlev]; exact hp.one_le)
  have hcard' : Nat.card ((tateS hv).t.tateCurve.toAffine.torsion (Xv D v).level) =
      (Xv D v).level ^ 2 := by
    rw [← CoordChange.card_torsionBy_vc (tateS hv).hC]
    have h := hcard
    rw [← hlev] at h
    exact h
  refine CoordChange.thetaRootField_of (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    (tateS hv).hC hodd hj hcard' ?_
  rintro P ⟨ζ, hζ, hPζ⟩
  rw [hM]
  refine ⟨ζ, by rwa [← hlev], ?_⟩
  apply ((vcEquiv (tateS hv).C (Xv D v).E).trans (pointCongr (tateS hv).hC)).injective
  change pointCongr (tateS hv).hC (vcEquiv _ _ _) = pointCongr (tateS hv).hC (vcEquiv _ _ P)
  rw [hPζ]
  have hz : (tateS hv).ofUnit ζ = 0 ↔ ∃ n : ℤ, (1 : (Kv D v)ˣ) = (tateS hv).t.q ^ n * ζ := by
    rw [← (tateS hv).ofUnit_one, (tateS hv).ofUnit_eq_iff]
  apply eq_tP_of
  · rintro ⟨n, hn⟩
    have h0 : (tateS hv).ofUnit ζ = 0 := hz.mpr ⟨-n, Units.ext (by
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, hn, Units.val_one, ← zpow_add₀
        (tateS hv).t.q.ne_zero, neg_add_cancel, zpow_zero])⟩
    rw [h0, map_zero, map_zero]
  · intro hoff
    refine ⟨?_, ?_, ?_⟩
    · rw [ptX_pointCongr, vcEquiv_apply, ← xCoord_eq_ptX]
      exact (tateS hv).iso_x ζ hoff
    · rw [ptY_pointCongr, vcEquiv_apply, ← yCoord_eq_ptY]
      exact (tateS hv).iso_y ζ hoff
    · intro h0
      have h1 : (tateS hv).ofUnit ζ = 0 :=
        (vcEquiv _ _).injective ((pointCongr _).injective (h0.trans (map_zero _).symm) |>.trans
          (map_zero _).symm)
      obtain ⟨n, hn⟩ := hz.mp h1
      exact hoff n (by
        have := congrArg (fun u : (Kv D v)ˣ => (u : Kv D v)) hn
        simp only [Units.val_one, Units.val_mul, Units.val_zpow_eq_zpow_val] at this
        exact this.symm)

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- **[EtTh] Def. 2.5(i), first clause, for the genuine `Π_v` holds** (WP-TRF):
`Π^tp_Y ≤ ι(Π^tp_X̲_v)`, from `thetaRootTempV_of_field` and `thetaRootFieldV`. -/
theorem thetaRootTempV : ThetaRootTempV hv :=
  thetaRootTempV_of_field hv (thetaRootFieldV hv)

end Iut.Multiradial.MonoTheta

end

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
