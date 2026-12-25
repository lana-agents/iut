/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaClassPullAutLift
import Iut.Multiradial.MonoTheta.ThetaClassV

/-!
# [EtTh] Cor. 2.19(iii) for the theta class of the genuine `Π_v`, derived from Thm. 1.6
(MR30 Phase I, WP-B0d)

Until WP-B0d the class-level conjunct `ThetaAutLift` of [EtTh] Cor. 2.19(iii) for the genuine
`Π_v = Π^tp_X̲_v` (`v ∈ V^bad`) was the second conjunct of the debt `EtThCor219`, alongside the
debt `EtThThm16` ([EtTh] Thm. 1.6, for the curve `X_v` of type `(1, 1)`). This file **derives** it,
for the theta class `thetaClassV hv N h` (WP-B0c), from:

* `EtThThm16V hv N`: the debt `EtThThm16` at the data of `v` (MR14's class `thetaClassTemp` of the
  chosen theta system, Tate curve `E_{q_v} ∖ {O}` over `K_v`, base point `φ(V_v)`). `K_v` is a
  finite extension of `ℚ_p` and `O` its ring of integers, so this instance lies in the claimed
  scope of `EtThThm16` (the debt is about the chosen system `thetaSysEta`; see its caveat that it
  is expected only for the theta system);
* `EtThProp24V hv`: the debt `EtThProp24` (published: [EtTh] Prop. 2.4) for the cover
  `X̲_v → X_v`;
* `ThetaYCompatV hv`: the flagged identification `ι⁻¹(Π^tp_Y) = Π^tp_Y̲`, `ι⁻¹(Π^tp_Ÿ) = Π^tp_Ÿ̲`
  (not published; expected true; possibly false as formalised). It implies the flagged
  `ThetaYddCompatV hv` that the class needs (`thetaYddCompatV_of_thetaYCompatV`).

Results:

* **`thetaAutLift_thetaClassV`**: `ThetaAutLift` for `repCocycle (thetaClassV hv N h)`;
  an instance of the generic `CoordChange.thetaAutLift_thetaClassPull`. It uses the class only
  through its definition as the pull-back of MR14's class along `ι` and `μ_N`-identification
  (`thetaClassV` is by definition `thetaClassPull`).
* `etThCor218i_thetaClassV`, `etThCor218_thetaClassV`: [EtTh] Cor. 2.18(i), (iv) for `Π_v` at the
  theta class, under the same hypotheses (and the published `TempSlimPiX` for (iv)); these are
  the generic consequences `etThCor218i_of_thetaAutLift` (a projection, true by construction) and
  `etThCor218_of_thetaAutLift_of_tempSlimPiX` applied to `thetaAutLift_thetaClassV`.

**Honesty.** None of the three hypotheses is discharged here. `EtThThm16` is an adapted (verify)
form of Thm. 1.6, `EtThProp24` is published but its hypotheses (stable split reduction, `ℓ` odd)
are not checked in Lean, and `ThetaYCompatV` has no published source. What is proved is the
deduction (the formal pull-back of `ThetaAutLift` along `ι`, the comparison of the augmentations,
of the cyclotomic characters and of the Kummer cocycles along `omegaEquiv`), not Cor. 2.19(iii).
-/

open CategoryTheory TemperedFundamentalGroups Pi1.Orbifold KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

section AutLift

variable (hv : v ∈ D.VBad)

/-- **[EtTh] Prop. 2.4 for the cover `X̲_v → X_v`** (the debt `CoordChange.EtThProp24` at the
data of `v ∈ V^bad`; same statement, published, see there for the scope). -/
def EtThProp24V (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E)) : Prop :=
  CoordChange.EtThProp24 (Xv D v).E hgp_Xv_le (canonicalValuationSubring (Kv D v)) (Vv_comap D v)

/-- **`ι⁻¹(Π^tp_Y) = Π^tp_Y̲` and `ι⁻¹(Π^tp_Ÿ) = Π^tp_Ÿ̲` at `v ∈ V^bad`**
(`CoordChange.ThetaYCompat` at the data of `X̲_v`, `P_Y = piYTemp hv`, `P_Ÿ = piYddTemp hv`). **Flagged, not proved; not a
published statement** (expected true, possibly false as formalised; see the generic docstring),
recorded in `scripts/debts.txt`. -/
def ThetaYCompatV : Prop :=
  CoordChange.ThetaYCompat (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYTemp hv) (piYddTemp hv)

/-- `ThetaYCompatV` implies `ThetaYddCompatV` (the flagged hypothesis needed for the class). -/
theorem thetaYddCompatV_of_thetaYCompatV (h : ThetaYCompatV hv) : ThetaYddCompatV hv :=
  CoordChange.thetaYddCompat_of_thetaYCompat _ _ _ _ _ _ _ h

variable (N : ℕ) [NeZero N]

/-- **The debt `EtThThm16` at the data of `v ∈ V^bad`** (`CoordChange.EtThThm16Pull`, same
statement): [EtTh] Thm. 1.6 for MR14's class `thetaClassTemp` mod `N` of the chosen theta system of
`E_{q_v} ∖ {O}` over `K_v`, at the base point `φ(V_v)`. `K_v` is finite over `ℚ_p` and `O` is its
ring of integers (in the claimed scope of `EtThThm16`). -/
def EtThThm16V : Prop :=
  CoordChange.EtThThm16Pull (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    (tateS hv).hC (Vv_comap D v) N

set_option maxHeartbeats 1000000 in
-- as for `thetaClassV`: unifying the generic objects with those of `K_v` is slow
/-- **[EtTh] Cor. 2.19(iii), class-level form `ThetaAutLift`, for the theta class of `Π_v`,
derived from [EtTh] Thm. 1.6** (`EtThThm16V`), [EtTh] Prop. 2.4 (`EtThProp24V`) and the flagged
`ThetaYCompatV`: an instance of `CoordChange.thetaAutLift_thetaClassPull`. Not a proof of
Cor. 2.19(iii): the three hypotheses are not discharged. -/
theorem thetaAutLift_thetaClassV (hY : ThetaYCompatV hv) (h : ThetaYddCompatV hv)
    (h24 : EtThProp24V D v) (h16 : EtThThm16V hv N) :
    ThetaAutLift (augTemp D v) (psiMu N) (contCocycles (psiMu N)) (piYddTemp_le hv)
      (repCocycle (thetaClassV hv N h)) :=
  CoordChange.thetaAutLift_thetaClassPull (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYTemp hv) (piYddTemp hv)
    (piYddTemp_le hv) hY h N h24 h16

/-- **[EtTh] Cor. 2.18(i) for `Π_v`** (`Π^tp_Y̲`, `Π^tp_Ÿ̲` characteristic) under the hypotheses of
`thetaAutLift_thetaClassV`: `etThCor218i_of_thetaAutLift` (a projection, true by construction)
applied to it. -/
theorem etThCor218i_thetaClassV (hY : ThetaYCompatV hv) (h : ThetaYddCompatV hv)
    (h24 : EtThProp24V D v) (h16 : EtThThm16V hv N) : EtThCor218i hv :=
  etThCor218i_of_thetaAutLift (thetaAutLift_thetaClassV hv N hY h h24 h16)

/-- **[EtTh] Cor. 2.18(iv) for `Π_v` at the theta class** (every automorphism of `Π_v` lifts to
`envD hv N (thetaClassV hv N h)`) under the hypotheses of `thetaAutLift_thetaClassV` and the
published `TempSlimPiX` at `X̲_v` ([SemiAnbd] Ex. 3.10): `etThCor218_of_thetaAutLift_of_tempSlimPiX`
applied to `thetaAutLift_thetaClassV`. -/
theorem etThCor218_thetaClassV (hY : ThetaYCompatV hv) (h : ThetaYddCompatV hv)
    (h24 : EtThProp24V D v) (h16 : EtThThm16V hv N)
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v)) :
    EtThCor218 hv N (thetaClassV hv N h) :=
  etThCor218_of_thetaAutLift_of_tempSlimPiX hPX (thetaAutLift_thetaClassV hv N hY h h24 h16)

end AutLift

end Iut.Multiradial.MonoTheta
