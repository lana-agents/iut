/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaSysUnique
import Iut.Multiradial.MonoTheta.ThetaClassV
import Iut.Util.SkipPremiseIndex

/-!
# `thetaClassV` does not depend on the chosen theta system (MR30 WP-RIG)

`thetaClassV hv N h` (`ThetaClassV.lean`) is `CoordChange.thetaClassPull` at the data of `X̲_v`,
i.e. MR14's class of **the chosen** theta system (`thetaSysL`, `thetaSysEta`, `Classical.choose`
of `exists_thetaSys`) of `E_{q_v} ∖ {O}`, pulled back along `ι`.

* **`exists_eq_thetaClassV_of_explicit`**: for every theta system `(L, η)` of `E_{q_v} ∖ {O}`
  satisfying `ThetaSysExplicit` (levels and units given by elements of `K_v(E_q)` with prescribed
  values at Tate points, `EtaleTheta/ThetaLevelTranslation.lean`), with C1 at the base point
  (`SysC1`) and `ι(Π^tp_Ÿ̲) ⊆ Π^tp_Ÿ` for **its** `Π^tp_Ÿ` (`SysCompat`), the
  compatibility `ThetaYddCompatV hv` (proved, WP-YDD) holds and the pulled-back class of that system
  (`classOfSys`) is `thetaClassV hv N h`. It is the instance at `v` of
  `CoordChange.exists_classOfSys_eq_thetaClassPull` (`EtaleTheta/ThetaSysUnique.lean`), so it
  holds by substitution from `eq_thetaSys_of_explicit` (the system is unique, proved from values
  at Tate points); it is not a separate result.

This is the independence of `thetaClassV` from the choice of the **system** only. It is not
[EtTh] Thm. 1.6 (debt `EtThThm16V`, untouched), and `thetaClassV` still depends on the chosen
`omegaEquiv` and the base point `Vv D v`.
-/

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)
  (N : ℕ) [NeZero N]

set_option quotPrecheck false
local notation "Ωq" => FFClosure (curveE (tateS hv).t.tateCurve)
local notation "K₀q" => K₀ (Kv D v) (coordT (xN (tateS hv).t.tateCurve))

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (as for `thetaClassV`)
/-- **`thetaClassV` is the class of every theta system in explicit form** (by substitution from
the uniqueness of the system, `eq_thetaSys_of_explicit`): for a theta system `(L, η)` of
`E_{q_v} ∖ {O}` satisfying `ThetaSysExplicit`, with C1 at the base point and `ι(Π^tp_Ÿ̲) ⊆
Π^tp_Ÿ` for its `Π^tp_Ÿ`, `ThetaYddCompatV hv` holds and MR14's class mod `N` of `(L, η)` pulled
back to `Π^tp_Ÿ̲` is `thetaClassV hv N h`. -/
theorem exists_eq_thetaClassV_of_explicit {L : ℕ → IntermediateField K₀q Ωq}
    {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀q] Ωq))}
    [∀ j, Fact ((hemiData (tateS hv).t.tateCurve).L ≤ L j)]
    [∀ j, Algebra.Etale (DX (tateS hv).t).R
      (fieldData (transcendental_tau (tateS hv).t.tateCurve) (L j) (hL j)).R]
    {η : ∀ j, units (fieldData (transcendental_tau (tateS hv).t.tateCurve) (L j) (hL j))}
    (hE : ThetaSysExplicit (K := Kv D v) (t := (tateS hv).t) twelve_ne_zero_Kv (sv_sq hv) L hL η)
    (hC1 : CoordChange.SysC1 (K := Kv D v) (t := (tateS hv).t) twelve_ne_zero_Kv (sv_sq hv)
      mem_canonical_iff (tateS hv).hC (Vv_comap D v) hL)
    (h1 : CoordChange.SysCompat (K := Kv D v) (t := (tateS hv).t) twelve_ne_zero_Kv (sv_sq hv)
      mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) hL (piYddTemp hv)) :
    ∃ h : ThetaYddCompatV hv,
      CoordChange.classOfSys (K := Kv D v) (t := (tateS hv).t) twelve_ne_zero_Kv (sv_sq hv)
        mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) η hC1 (piYddTemp hv) h1 N =
        thetaClassV hv N h :=
  CoordChange.exists_classOfSys_eq_thetaClassPull (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) hE hC1 (piYddTemp hv) h1 N

end Iut.Multiradial.MonoTheta

-- a statement at the concrete objects of `K_v`; see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
