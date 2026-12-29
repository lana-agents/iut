/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.ThetaLink3Nontriv
import Iut.Multiradial.MonoTheta.EvalSectionV
import Iut.Multiradial.MonoTheta.ThetaClassBasePoint
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Iut.Util.SkipPremiseIndex

/-!
# Geometric nontriviality of the genuine theta class (MR30 Phase I, WP-F2)

WP-TGN (`Kummer/ThetaLink3Nontriv.lean`) found two obstructions to `ThetaGeomNontriv hv h` for the
genuine theta classes `thetaClassV hv N h`:

* (O1) the specification `CoordChange.exists_thetaSys` from which the theta system is chosen
  was also met by trivial units;
* (O2) MR14's cusp computation lives at base points dominated by a cusp place, while the base
  point `Vv D v` of the genuine `Π_v` is tfg's unspecified choice.

WP-F2 removes both:

* (F1) `exists_thetaSys` now contains MR14's cusp clause `CuspTameAt` (étale, base-point free;
  accessor `CoordChange.thetaSys_cuspTame`). Trivial units do not satisfy it.
* (F2) route (a), change of base point: the cusp computation is moved from a base point `V'`
  under a cusp place to `Vv D v` along an isomorphism of tempered fibre functors
  (`MonoTheta.exists_geom_thetaClassPull`, `MonoTheta/ThetaClassBasePoint.lean`). Such an
  isomorphism exists by `MonoTheta.nonempty_fibreIso_V`, which uses the two existing named debts
  `PivCountable` ([SemiAnbd] Def 3.1 (i), Rem 3.1.1; proved here from `PivLevelCofinal`) and
  `PivGalSurj` (tempered Galois theory, André); both are passed through unchanged. No new debt.

## Results

* **`thetaGeomNontriv`** (**proved**, from `ThetaYddCompatV hv` (proved, WP-YDD; needed for
  `thetaClassV` to exist), `PivCountable D v` and `PivGalSurj D v`): `ThetaGeomNontriv hv h`. For
  every `k > 0` the witness is `N = 2m(k+1)` and `g = x²`, where `x ∈ Π_v` is a cusp inertia
  element at a base point `V'` under a cusp place, moved to `Vv D v`. The value of the theta
  cocycle at `g` is `ζ^{2m}` with `ζ` a primitive `N`-th root of unity, which has order `k + 1`.
* **`infTheta_notMem_infPsiUnits'`**, **`infPsiUnits_eq'`**, **`infPsiTors_eq'`**: the three
  theorems of `Kummer/ThetaLink3.lean` with the hypothesis `ThetaGeomNontriv` replaced by
  `PivCountable D v` and `PivGalSurj D v`. They still take the hypothesis `ThetaYddCompatV hv`
  (proved, `thetaYddCompatV`).

## What the proof uses (honesty requirement (1))

The witness `g` depends on `D` and `v` through `Π_v` (its Galois presentation at `Vv D v`), the
Tate structure of `X̲_v`, a cusp place `W` (`Env.exists_cusp_place`), a base point `V' ≤ φ⁻¹(W)`
(tfg's `exists_le_comap_eq`), the chosen isomorphism of fibre functors, and MR14's chosen theta
system through its cusp clause only. `ThetaYddCompatV hv` is used only so that `thetaClassV`
exists: the proof evaluates the class at `x²`, and `x² ∈ Π_Ÿ̲ = Ker(χ_v, ε_v)` is **proved**
(`χ_v` is invariant under the change of base point and kills inertia; `ε_v` has order `2`).

## What this does not show

* `ThetaGeomNontriv` is a statement about the formalised class. It is the consequence of [EtTh]
  Prop. 1.4 (i) needed by WP-iii3 (`references/etth.txt` l.1083–1084: "The zeroes of `Θ̈` on `Ÿ`
  are precisely the cusps of `Ÿ`; each zero has multiplicity 1."). This file does not prove
  Prop. 1.4 (i) itself: its étale form at the levels is MR14's `CuspTameAt`, used here through
  the cusp clause of the chosen system.
* The value is computed at one element per level `N`. The class is not computed on all of
  `Π_Ÿ̲`.
-/

noncomputable section

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

namespace Iut.Multiradial.Kummer

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN Iut.EtaleTheta.CoordChange
  Iut.Multiradial.PrimeStrip Iut.Multiradial.MonoTheta NumberField

attribute [local instance low] Classical.propDecidable

/-- In a separably closed field of characteristic `0` there is `ζ ∈ μ_{2m(k+1)}` with
`(ζ^{2m})^k ≠ 1` (a primitive root). -/
lemma exists_mu_pow_ne_one {Ω : Type*} [Field Ω] [IsSepClosed Ω] [CharZero Ω] (m k : ℕ)
    (hm : 0 < m) (hk : 0 < k) [NeZero (2 * m * (k + 1))] :
    ∃ ζ : Mu (2 * m * (k + 1)) Ω, (ζ ^ (2 * m)) ^ k ≠ 1 := by
  haveI : NeZero ((2 * m * (k + 1) : ℕ) : Ω) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (2 * m * (k + 1))
  have hz0 : z ≠ 0 := hz.ne_zero (NeZero.ne _)
  refine ⟨Mu.mk (Units.mk0 z hz0) (Units.ext (by simpa using hz.pow_eq_one)), fun h1 => ?_⟩
  have h2 : z ^ (2 * m * k) = 1 := by
    have := congrArg (fun u : Mu (2 * m * (k + 1)) Ω => ((Mu.val u : Ωˣ) : Ω)) h1
    simpa [← pow_mul] using this
  have h3 := (hz.pow_eq_one_iff_dvd _).1 h2
  have h4 : 2 * m * k < 2 * m * (k + 1) := by
    have : 0 < 2 * m := by omega
    nlinarith
  exact absurd (Nat.le_of_dvd (by positivity) h3) (not_le.2 h4)

/-- Every element of `ℤ/2` has square `1` (multiplicatively). -/
lemma sq_eq_one_zmod_two (a : Multiplicative (ZMod 2)) : a ^ 2 = 1 := by
  revert a
  decide

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

set_option maxHeartbeats 4000000 in
-- instantiating the generic theorem at the data of `D` at `v` is slow to unify
/-- **`ThetaGeomNontriv` for the genuine theta class** (**proved**, WP-F2), from
`ThetaYddCompatV hv` (proved, WP-YDD; needed for `thetaClassV` to exist) and the
named debts `PivCountable D v`,
`PivGalSurj D v` (through `nonempty_fibreIso_V`, the change of base point). See the module
docstring for the witness. -/
theorem thetaGeomNontriv (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : ThetaGeomNontriv hv h := by
  obtain ⟨W, hk, hτ⟩ := exists_cusp_place (t := (tateS hv).t)
  set WE := W.comap (omegaEquiv (tateS hv).hC).toRingEquiv.toRingHom
  have hkE : ∀ c : Kv D v, algebraMap (Kv D v) (OmV D v) c ∈ WE := fun c => by
    change omegaEquiv (tateS hv).hC (algebraMap (Kv D v) (OmV D v) c) ∈ W
    rw [AlgEquiv.commutes]
    exact hk c
  obtain ⟨V', hV'W, hV'⟩ :=
    TemperedFundamentalGroups.exists_le_comap_eq WE hkE (canonicalValuationSubring (Kv D v))
  have hVW : valX (tateS hv).hC (V := V') ≤ W := fun y hy => by
    have h1 := hV'W hy
    change omegaEquiv (tateS hv).hC ((omegaEquiv (tateS hv).hC).symm y) ∈ W at h1
    rwa [AlgEquiv.apply_symm_apply] at h1
  obtain ⟨ηF⟩ := nonempty_fibreIso_V V' hV' hc hs
  obtain ⟨m, hm0, H⟩ := exists_geom_thetaClassPull (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) V' hV' ηF W hk hτ hVW
  intro k hk0
  haveI : NeZero (2 * m * (k + 1)) := ⟨by positivity⟩
  haveI : CharZero (FFClosure (curveE (tateS hv).t.tateCurve)) :=
    charZero_of_injective_algebraMap (algebraMap (Kv D v) _).injective
  obtain ⟨ζ, hζ⟩ := exists_mu_pow_ne_one (Ω := FFClosure (curveE (tateS hv).t.tateCurve)) m k
    hm0 hk0
  obtain ⟨x, hxaug, hxchar, hval⟩ := H (2 * m * (k + 1)) ζ
  have hx2 : x ^ 2 ∈ piYddTemp hv := by
    change ((chiTemp hv).prod (epsTemp hv)) (x ^ 2) = 1
    rw [MonoidHom.prod_apply, map_pow, map_pow, Prod.mk_eq_one]
    refine ⟨?_, sq_eq_one_zmod_two _⟩
    have := hxchar (tateDataV hv)
    change chiTemp hv x = 1 at this
    rw [this, one_pow]
  let g : piYddV hv := ⟨(pivEquivTemp D v hv).symm (x ^ 2), by
    change pivEquivTemp D v hv ((pivEquivTemp D v hv).symm (x ^ 2)) ∈ piYddTemp hv
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hx2⟩
  have hgaug : augV hv (g : (Piv D v).carrier) = 1 := by
    change augTemp D v (pivEquivTemp D v hv ((pivEquivTemp D v hv).symm (x ^ 2))) = 1
    rw [ContinuousMulEquiv.apply_symm_apply, map_pow, hxaug, one_pow]
  refine ⟨⟨2 * m * (k + 1), by positivity⟩, g, hgaug, ?_⟩
  have hx2' : ∀ z : Mu (2 * m * (k + 1)) (OmV D v), (⟨x ^ 2, hx2⟩ : piYddTemp hv) • z = z := by
    intro z
    have e := act_augT_psiMu (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v)
      (Vv_comap D v) (2 * m * (k + 1)) (x ^ 2) z
    refine e.symm.trans ?_
    change psiMu (2 * m * (k + 1)) (augTemp D v (x ^ 2)) z = z
    rw [map_pow, hxaug, one_pow, map_one, MulAut.one_apply]
  have hθ : thetaCocV hv (2 * m * (k + 1)) (thetaClassV hv (2 * m * (k + 1)) h) g =
      muMap (tateS hv).hC (2 * m * (k + 1)) ζ ^ (2 * m) := by
    change repCocycle (thetaClassV hv (2 * m * (k + 1)) h) ⟨(pivEquivTemp D v hv) g, g.2⟩ = _
    have e : (⟨(pivEquivTemp D v hv) g, g.2⟩ : piYddTemp hv) = ⟨x ^ 2, hx2⟩ :=
      Subtype.ext (ContinuousMulEquiv.apply_symm_apply _ _)
    rw [e, repCocycle_eq_evalTriv _ _ hx2']
    exact hval (piYddTemp hv) h hx2 hx2'
  change thetaCocV hv (2 * m * (k + 1)) (thetaClassV hv (2 * m * (k + 1)) h) g ^ k ≠ 1
  rw [hθ, ← map_pow, ← map_pow]
  exact fun h1 => hζ ((muMap (tateS hv).hC (2 * m * (k + 1))).injective
    (h1.trans (map_one _).symm))

/-- **`∞θ_env` is not a unit of `∞Ψ_env`** (`infTheta_notMem_infPsiUnits` with
`thetaGeomNontriv`), from `ThetaYddCompatV hv`, `PivCountable D v` and `PivGalSurj D v`. -/
theorem infTheta_notMem_infPsiUnits' (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : infTheta hv h ∉ infPsiUnits hv h :=
  infTheta_notMem_infPsiUnits hv h (thetaGeomNontriv hv h hc hs)

/-- **`∞Ψ^×_env = M^×_TM`** (`infPsiUnits_eq` with `thetaGeomNontriv`), from `ThetaYddCompatV hv`,
`PivCountable D v` and `PivGalSurj D v`. -/
theorem infPsiUnits_eq' (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    infPsiUnits hv h = infUnitKum hv :=
  infPsiUnits_eq hv h (thetaGeomNontriv hv h hc hs)

/-- **`∞Ψ^μ_env = (M^×_TM)^μ`** (`infPsiTors_eq` with `thetaGeomNontriv`), from
`ThetaYddCompatV hv`, `PivCountable D v` and `PivGalSurj D v`. -/
theorem infPsiTors_eq' (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    infPsiTors hv h = torsionOf (infUnitKum hv).toSubmonoid :=
  infPsiTors_eq hv h (thetaGeomNontriv hv h hc hs)

end Iut.Multiradial.Kummer

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
