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
  values at Tate points, `EtaleTheta/ThetaLevelTranslation.lean`), with C1 at the base point and
  `ι(Π^tp_Ÿ̲) ⊆ Π^tp_Ÿ` for **its** `Π^tp_Ÿ`, the flagged compatibility `ThetaYddCompatV hv` holds
  and the pulled-back class of that system is `thetaClassV hv N h`. It is the instance at `v` of
  `CoordChange.classOfIotaP_eq_thetaClassPull` (`EtaleTheta/ThetaSysUnique.lean`), so it holds by
  substitution from `eq_thetaSys_of_explicit` (the system is unique, proved from values at Tate
  points); it is not a separate result.

This is the independence of `thetaClassV` from the choice of the **system** only. It is not
[EtTh] Thm. 1.6 (debt `EtThThm16V`, untouched), and `thetaClassV` still depends on the chosen
`omegaEquiv` and the base point `Vv D v`.
-/

open CategoryTheory TemperedFundamentalGroups Pi1.Orbifold KummerTheory KummerTheory.Curve
open TateCurvesTheta CurvesJacobian.Cusp

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)
  (N : ℕ) [NeZero N]

local notation "Ωq" => FFClosure (curveE (tateS hv).t.tateCurve)
local notation "K₀q" => K₀ (Kv D v) (coordT (xN (tateS hv).t.tateCurve))
local notation "Ov" => canonicalValuationSubring (Kv D v)
local notation "Tv" => tateDataX Ov mem_canonical_iff (sv_sq hv) twelve_ne_zero_Kv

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
    (hE : ThetaSysExplicit twelve_ne_zero_Kv (sv_sq hv) L hL η)
    (hC1 : LevelsDominated (CoordChange.valX (tateS hv).hC (V := Vv D v))
      (CoordChange.comap_V₂ (CoordChange.omegaEquiv (tateS hv).hC) Ov
        (CoordChange.mem_valX (tateS hv).hC) (Vv_comap D v)) Tv hL)
    (h1 : ∀ γ ∈ piYddTemp hv, CoordChange.iota hgp_Xv_le (tateS hv).hC Ov (Vv_comap D v) γ ∈
      piYddotX (CoordChange.valX (tateS hv).hC (V := Vv D v))
        (CoordChange.comap_V₂ (CoordChange.omegaEquiv (tateS hv).hC) Ov
          (CoordChange.mem_valX (tateS hv).hC) (Vv_comap D v)) Tv hL) :
    ∃ h : ThetaYddCompatV hv,
      CoordChange.classOfIotaP hgp_Xv_le (tateS hv).hC Ov (Vv_comap D v) Tv η hC1
        (piYddTemp hv) h1 N = thetaClassV hv N h :=
  CoordChange.classOfIotaP_eq_thetaClassPull (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) hE hC1 (piYddTemp hv) h1 N

end Iut.Multiradial.MonoTheta

-- a statement at the concrete objects of `K_v`; see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
