/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TempPointSection
import Iut.EtaleTheta.ThetaClassPullEval
import Iut.Multiradial.MonoTheta.ThetaClassV

/-!
# Evaluation sections and Gaussian values at the genuine `Π_v` (MR30 Phase I, WP-B2c)

This file instantiates the generic results of `EtaleTheta/TempPointSection.lean` and
`EtaleTheta/ThetaClassPullEval.lean` at the data of `D` at `v ∈ V^bad`: the curve `X̲_v` over
`K_v`, the Tate structure `D.localData.tateX v hv` (`C • E_v = E_{q_v}`), `s_v = q_v^{1/2}` and
the canonical valuation ring `O_v` of `K_v` (IUT I Ex. 4.4 (i); IUT II Cor. 2.4 (ii) (c),
Cor. 2.5 (ii)).

* **`thetaClassAtV hv V' hV' N`**: the theta class mod `N` of `X̲_v` at an **arbitrary** base point
  `V'` of `Ω_v` over `O_v`, on `ι⁻¹(Π^tp_Ÿ) ⊆ Π^tp_{X̲_v}` (`CoordChange.thetaClassFull` at the data
  of `D`). Hypothesis-free (no `ThetaYddCompatV`). A construction; no property is asserted by it.
* **`thetaClassV_eq_res`**: `thetaClassV hv N h` is the restriction of `thetaClassAtV hv (Vv D v)`
  to `Π^tp_Ÿ̲ = piYddTemp hv ⊆ ι⁻¹(Π^tp_Ÿ)`. It takes the flagged `ThetaYddCompatV hv` as an
  **explicit hypothesis** (it is needed for `thetaClassV` to exist, and it is exactly the inclusion,
  `thetaYddCompatV_iff_le`, by definition).
* **`thetaClassAtV_evalPoint`** (proved; no flagged hypothesis): for every label `a`, level
  `N = 2(j+1)` and `u ∈ K_v^×` with `u^N = s_v^a·i` (`i² = −1` in `K_v`, an input), there is a
  `K_v`-rational point `x` of the level `L j` of the chosen theta system over `u` such that at every
  base point `V'` of `Ω_v` with `φ(V') ≤ x.A`, every representative of `thetaClassAtV hv V' hV' n`
  (`n ∣ N`) is, on the Galois elements of `D_{V'}` whose conjugate fixes `L 0` and `L j`, the
  Kummer cocycle of an `n`-th root of **`s_v^{−a²}·Θ̈(i)`**, up to a coboundary.
* **`thetaClassV_evalPoint`**: the same for `thetaClassV hv n h` at the fixed base point `Vv D v`,
  with `ThetaYddCompatV hv` as an **explicit hypothesis**, and **assuming** `φ(Vv D v) ≤ x.A`.
* **`evalSecAt`**: the tempered section `G_{K_v} → Π^tp_{X̲_v}` (at a base point `V' ≤ A`) of a
  place `A` of `Ω_v` over a `K_v`-rational point of `X̲_v` (`Kummer.tempPointSection` at the data
  of `D`), continuous, a section of `augT` (`augT_evalSecAt`, `continuous_evalSecAt`).

## Honest scope

* The Gaussian values are computed at base points `V'` lying over MR14's evaluation point. The
  base point `Vv D v` of `Π_v` is fixed once and for all, and nothing relates it to the evaluation
  points; so `thetaClassV_evalPoint` **assumes** `φ(Vv D v) ≤ x.A`. Moving the computation to
  another base point needs the base-point independence of the class, which is **not** proved.
* `evalSecAt` is a section at the base point `V'` (with `V' ≤ A`), **not** at `Vv D v`. Moving it
  to `Vv D v` needs an isomorphism of fibre functors (existence: `PrimeStrip.exists_tempFibre_iso`
  from `PivCountable`, `PivGalSurj`) and the compatibility of the induced conjugation with `augT`;
  this is **not** done here. That the rational point lies over an evaluation point (the Tate
  coordinate of `X̲_v`) is not proved either. So `evalSecAt` is not yet *the* evaluation section of
  IUT I Ex. 4.4 (i), and WP-B2b's sections `s` and WP-H2e's `sec` remain inputs.
* As in WP-B2a: only the open subgroup of the decomposition group fixing the levels is covered,
  rational points of the level exist over `K_v` only if `u ∈ K_v`, and `i` is an input.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.Multiradial.MonoTheta

attribute [local instance low] Classical.propDecidable

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.CoordChange Iut.Multiradial.PrimeStrip
open NumberField Anabelian Anabelian.Genuine

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

section Class

variable (hv : v ∈ D.VBad)

/-- **The theta class mod `N` of `X̲_v` at an arbitrary base point `V'`** over `O_v`, on
`ι⁻¹(Π^tp_Ÿ)` (`CoordChange.thetaClassFull` at the data of `D`). Hypothesis-free. A
construction; no property is asserted here. -/
def thetaClassAtV (V' : ValuationSubring (OmV D v))
    (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v))
    (N : ℕ) [NeZero N] :
    ContH1 (piYddPre (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff hgp_Xv_le
      (tateS hv).hC hV') (Mu N (OmV D v)) :=
  thetaClassFull (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff hgp_Xv_le
    (tateS hv).hC hV' N

/-- **`ThetaYddCompatV hv` is the inclusion `Π^tp_Ÿ̲ ⊆ ι⁻¹(Π^tp_Ÿ)`** (by definition). -/
lemma thetaYddCompatV_iff_le :
    ThetaYddCompatV hv ↔ piYddTemp hv ≤ piYddPre (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
      mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) :=
  Iff.rfl

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- **`thetaClassV` is the restriction of `thetaClassAtV` at `Vv`** to `Π^tp_Ÿ̲ = piYddTemp hv`
(`CoordChange.thetaClassPull_eq_res` at the data of `D`). Takes the flagged `ThetaYddCompatV hv`
as an explicit hypothesis (it is needed for `thetaClassV` to exist). -/
theorem thetaClassV_eq_res (h : ThetaYddCompatV hv) (N : ℕ) [NeZero N] :
    thetaClassV hv N h =
      ContH1.map (Subgroup.inclusion ((thetaYddCompatV_iff_le hv).1 h))
        (continuous_subtype_val.subtype_mk _) (MonoidHom.id _) continuous_id (fun _ _ => rfl)
        (thetaClassAtV hv (Vv D v) (Vv_comap D v) N) :=
  thetaClassPull_eq_res (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff hgp_Xv_le
    (tateS hv).hC (Vv_comap D v) (piYddTemp hv) h N

end Class

section Eval

variable (hv : v ∈ D.VBad) {i : (Kv D v)ˣ} (hi : i ^ 2 = -1)

set_option maxHeartbeats 2000000 in
-- as for `CoordChange.thetaClassFull_evalPoint`
include hi in
/-- **The theta class of `X̲_v` at the evaluation points is the Gaussian** (IUT II Cor. 2.4 (ii)
(c), Cor. 2.5 (ii); `CoordChange.thetaClassFull_evalPoint` at the data of `D`; no flagged
hypothesis): for every label `a`, level `N = 2(j+1)` and `u ∈ K_v^×` with `u^N = s_v^a·i`, there
is MR14's `K_v`-rational point `x` over `u` such that at every base point `V'` with `φ(V') ≤ x.A`
(such `V'` exist: `CoordChange.exists_valX_eq`), every representative of
`thetaClassAtV hv V' hV' n` (`n ∣ N`) is, on the Galois elements of `D_{V'}` whose conjugate fixes
`L 0` and `L j`, the Kummer cocycle of an `n`-th root of `s_v^{−a²}·Θ̈(i)`, up to a coboundary. -/
theorem thetaClassAtV_evalPoint (a : ℤ) (j : ℕ) (u : (Kv D v)ˣ)
    (hu : u ^ (2 * (j + 1)) = evalPoint (sv hv) i a) :
    haveI := thetaSysL_fact (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
      (canonicalValuationSubring (Kv D v)) mem_canonical_iff
    haveI := thetaSysL_etale (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
      (canonicalValuationSubring (Kv D v)) mem_canonical_iff
    ∃ (x : RatPoint (fieldData (transcendental_tau (tateS hv).t.tateCurve)
        (thetaSysL (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
          (canonicalValuationSubring (Kv D v)) mem_canonical_iff j)
        (thetaSysL_open (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
          (canonicalValuationSubring (Kv D v)) mem_canonical_iff j))),
      (∃ W : ValuationSubring (FFClosure (curveE (tateS hv).t.tateCurve)), W ≤ x.A ∧
        W.comap (algebraMap (Kv D v) (FFClosure (curveE (tateS hv).t.tateCurve))) =
          canonicalValuationSubring (Kv D v)) ∧
      ∀ (V' : ValuationSubring (OmV D v))
        (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v)),
      valX (tateS hv).hC (V := V') ≤ x.A → ∀ (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
      ∀ (c : ContH1.cocycles (piYddPre (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
          mem_canonical_iff hgp_Xv_le (tateS hv).hC hV') (Mu n (OmV D v)))
        (_ : ContH1.mk c = thetaClassAtV hv V' hV' n),
      ∃ β ζ : OmV D v, β ^ n = algebraMap (Kv D v) (OmV D v)
          (((sv hv : (Kv D v)ˣ) : Kv D v) ^ (-a ^ 2) * etaleTheta (tateS hv).t i) ∧ β ≠ 0 ∧
        ζ ^ n = 1 ∧ ζ ≠ 0 ∧
        ∀ (τ : decompositionGroup (DGv D v).R V')
          (hτ0 : ∀ x ∈ thetaSysL (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
              (canonicalValuationSubring (Kv D v)) mem_canonical_iff 0,
            ((conjIota hgp_Xv_le (tateS hv).hC τ :
              decompositionGroup (dataX (tateS hv).t.tateCurve).R _) :
                FFClosure (curveE (tateS hv).t.tateCurve) ≃ₐ[(dataX (tateS hv).t.tateCurve).R]
                  FFClosure (curveE (tateS hv).t.tateCurve)) x = x)
          (_ : ∀ x ∈ thetaSysL (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
              (canonicalValuationSubring (Kv D v)) mem_canonical_iff j,
            ((conjIota hgp_Xv_le (tateS hv).hC τ :
              decompositionGroup (dataX (tateS hv).t.tateCurve).R _) :
                FFClosure (curveE (tateS hv).t.tateCurve) ≃ₐ[(dataX (tateS hv).t.tateCurve).R]
                  FFClosure (curveE (tateS hv).t.tateCurve)) x = x),
          ((Mu.val (c ⟨_, galoisToTempered_mem_piYddPre (norm_two_Kv hv) twelve_ne_zero_Kv
            (sv_sq hv) mem_canonical_iff hgp_Xv_le (tateS hv).hC hV' τ hτ0⟩) :
              (OmV D v)ˣ) : OmV D v) =
            (τ : OmV D v ≃ₐ[(DGv D v).R] OmV D v) β / β *
              ((τ : OmV D v ≃ₐ[(DGv D v).R] OmV D v) ζ / ζ) :=
  thetaClassFull_evalPoint (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff hi
    hgp_Xv_le (tateS hv).hC a j u hu

set_option maxHeartbeats 2000000 in
-- as for `CoordChange.thetaClassPull_evalPoint`
include hi in
/-- **`thetaClassV` at the evaluation points, at the fixed base point `Vv`**
(`CoordChange.thetaClassPull_evalPoint` at `V = Vv D v`, `P = piYddTemp hv`). Takes the flagged
`ThetaYddCompatV hv` as an explicit hypothesis (needed for `thetaClassV` to exist), and the value
is computed only **if** `φ(Vv D v) ≤ x.A`, i.e. if the fixed base point of `Π_v` lies over MR14's
point `x` over the evaluation point labelled `a`; this is **not** proved (base-point
independence of the class is open). -/
theorem thetaClassV_evalPoint (h : ThetaYddCompatV hv) (a : ℤ) (j : ℕ) (u : (Kv D v)ˣ)
    (hu : u ^ (2 * (j + 1)) = evalPoint (sv hv) i a) :
    haveI := thetaSysL_fact (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
      (canonicalValuationSubring (Kv D v)) mem_canonical_iff
    haveI := thetaSysL_etale (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
      (canonicalValuationSubring (Kv D v)) mem_canonical_iff
    ∃ (x : RatPoint (fieldData (transcendental_tau (tateS hv).t.tateCurve)
        (thetaSysL (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
          (canonicalValuationSubring (Kv D v)) mem_canonical_iff j)
        (thetaSysL_open (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
          (canonicalValuationSubring (Kv D v)) mem_canonical_iff j))),
      valX (tateS hv).hC (V := Vv D v) ≤ x.A → ∀ (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
      ∀ (c : ContH1.cocycles (piYddTemp hv) (Mu n (OmV D v)))
        (_ : ContH1.mk c = thetaClassV hv n h),
      ∃ β ζ : OmV D v, β ^ n = algebraMap (Kv D v) (OmV D v)
          (((sv hv : (Kv D v)ˣ) : Kv D v) ^ (-a ^ 2) * etaleTheta (tateS hv).t i) ∧ β ≠ 0 ∧
        ζ ^ n = 1 ∧ ζ ≠ 0 ∧
        ∀ (τ : decompositionGroup (DGv D v).R (Vv D v))
          (_ : ∀ x ∈ thetaSysL (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
              (canonicalValuationSubring (Kv D v)) mem_canonical_iff 0,
            ((conjIota hgp_Xv_le (tateS hv).hC τ :
              decompositionGroup (dataX (tateS hv).t.tateCurve).R _) :
                FFClosure (curveE (tateS hv).t.tateCurve) ≃ₐ[(dataX (tateS hv).t.tateCurve).R]
                  FFClosure (curveE (tateS hv).t.tateCurve)) x = x)
          (_ : ∀ x ∈ thetaSysL (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
              (canonicalValuationSubring (Kv D v)) mem_canonical_iff j,
            ((conjIota hgp_Xv_le (tateS hv).hC τ :
              decompositionGroup (dataX (tateS hv).t.tateCurve).R _) :
                FFClosure (curveE (tateS hv).t.tateCurve) ≃ₐ[(dataX (tateS hv).t.tateCurve).R]
                  FFClosure (curveE (tateS hv).t.tateCurve)) x = x)
          (hP : galoisToTempered (canonicalValuationSubring (Kv D v)) _ _ (Vv_comap D v) τ ∈
            piYddTemp hv),
          ((Mu.val (c ⟨_, hP⟩) : (OmV D v)ˣ) : OmV D v) =
            (τ : OmV D v ≃ₐ[(DGv D v).R] OmV D v) β / β *
              ((τ : OmV D v ≃ₐ[(DGv D v).R] OmV D v) ζ / ζ) := by
  obtain ⟨x, -, H⟩ := thetaClassPull_evalPoint (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hi hgp_Xv_le (tateS hv).hC a j u hu
  exact ⟨x, fun hVx n _ hn c hc => H (Vv D v) (Vv_comap D v) hVx (piYddTemp hv) h n hn c hc⟩

end Eval

end Iut.Multiradial.MonoTheta
