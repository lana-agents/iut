/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TempPointSection
import Iut.EtaleTheta.ThetaClassPullEval
import Iut.Multiradial.MonoTheta.ThetaClassV
import Iut.Multiradial.PrimeStrip.PivBadH3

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
* **`evalSecAt`**: the tempered section `G_{K_v} → Π^tp_{X̲_v}` (at a base point `V' ≤ x.A`) of a
  place `x.A` of `Ω_v` over a `K_v`-rational point `x` of `X̲_v` (`Kummer.tempPointSection` at the
  data of `D`); continuous, a section of `augT` (`continuous_evalSecAt`, `augT_evalSecAt`).
* **`evalSecV`**: `evalSecAt` moved to the base point `Vv D v` of `Π_v` along an isomorphism `η` of
  tempered fibre functors (an input), `σ ↦ η⁻¹ ∘ s_x(gσg⁻¹) ∘ η`; proved to be a continuous section
  of `augTemp : Π_v → G_{K_v}` (`continuous_evalSecV`, `augTemp_evalSecV`). `η` exists by
  `nonempty_fibreIso_V` (from the debts `PivCountable`, `PivGalSurj`; pass-through), packaged in
  `exists_evalSecV`.

## Honest scope

* The Gaussian values are computed at base points `V'` lying over MR14's evaluation point. The
  base point `Vv D v` of `Π_v` is fixed once and for all, and nothing relates it to the evaluation
  points; so `thetaClassV_evalPoint` **assumes** `φ(Vv D v) ≤ x.A`. Moving the computation to
  another base point needs the base-point independence of the class, which is **not** proved.
* `evalSecV` is a section for **any** rational point `x` (with `t` integral at `x`). That `x` lies
  over an evaluation point (the Tate coordinate of `X̲_v`) is **not** proved, nor that `evalSecV`
  takes values in `Π^tp_Ÿ̲ = Ker(χ_v, ε_v)` (this needs `χ_v`, `ε_v` on the moved Galois elements).
  So `evalSecV` is not yet *the* evaluation section of IUT I Ex. 4.4 (i), and the value of
  `thetaClassV` along it is not computed. WP-B2b's sections `s` and WP-H2e's `sec` remain inputs
  (`sec` is also indexed by `G_v = Gal(Q̄_p/K_v)`, while `evalSecV` has source `Gal(k̄/K_v)`,
  `k̄ ⊆ Ω_v`).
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
open NumberField Anabelian Anabelian.Genuine Iut.Multiradial.PrimeStrip.GaloisLimit

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

section Class

variable (hv : v ∈ D.VBad)

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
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

set_option maxHeartbeats 1000000 in
-- as for `thetaClassAtV`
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
              ((τ : OmV D v ≃ₐ[(DGv D v).R] OmV D v) ζ / ζ) :=
  (thetaClassPull_evalPoint (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff hi
    hgp_Xv_le (tateS hv).hC a j u hu).elim fun x hx =>
      ⟨x, fun hVx n _ hn c hc => hx.2 (Vv D v) (Vv_comap D v) hVx (piYddTemp hv) h n hn c hc⟩

end Eval

/-! ### Tempered sections of rational points, moved to the base point `Vv` -/

section Section

variable (x : RatPoint (DGv D v)) (ht : Genuine.xG (Xv D v).E ∈ x.A)
  (V' : ValuationSubring (OmV D v))
  (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v))
  (hV'A : V' ≤ x.A)

/-- **The tempered section of a `K_v`-rational point of `X̲_v` at a base point `V' ≤ x.A`**
(`Kummer.tempPointSection` at the Galois data of `X̲_v`; IUT I Ex. 4.4 (i)): the descent of
`galA : D_{x.A} → Π^tp_{V'}` along `D_{x.A} ↠ G_{K_v}` (the inertia dies in `Π^tp`). `ht`: the
coordinate `t` of `X̲_v` is integral at the place (the point is not at the pole of `t`). -/
def evalSecAt : GKV D v →* TempPi (DGv D v) (canonicalValuationSubring (Kv D v)) V' hV' :=
  tempPointSection (DGv D v) _ V' hV' x.A x.hk x.hkres x.hrat (DGv_HL D v) hV'A ht

theorem continuous_evalSecAt : Continuous (evalSecAt x ht V' hV' hV'A) :=
  continuous_tempPointSection (DGv D v) _ V' hV' x.A x.hk x.hkres x.hrat (DGv_HL D v) hV'A ht

/-- **`evalSecAt` is a section of `augT`** at the base point `V'`. -/
theorem augT_evalSecAt (σ : GKV D v) :
    augT (DGv D v) (canonicalValuationSubring (Kv D v)) V' hV' (evalSecAt x ht V' hV' hV'A σ) = σ :=
  augT_tempPointSection (DGv D v) _ V' hV' x.A x.hk x.hkres x.hrat (DGv_HL D v) hV'A ht σ

variable (η : tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Vv D v)
    (Vv_comap D v) ≅ tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A V' hV')

/-- The element of `G_{K_v}` by which the change of base point `η` conjugates the augmentation
(the image of `etaleTransport η`). -/
def fibreIsoGal : GKV D v :=
  piToGk (DGv D v) (etaleToPi (DGv D v) (etaleTransport (canonicalValuationSubring (Kv D v))
    (DGv D v).R (DGv D v).A (Vv D v) (Vv_comap D v) V' hV' η))

/-- **The evaluation section moved to the base point `Vv` of `Π_v`**: for an isomorphism `η` of
the tempered fibre functors at `Vv` and `V'` (an input; existence: `nonempty_fibreIso_V`),
`σ ↦ η⁻¹ ∘ s_x(g σ g⁻¹) ∘ η` with `s_x = evalSecAt` and `g = fibreIsoGal η`. A construction; that
it is a continuous section of `augTemp` is proved below. -/
def evalSecV : GKV D v →* TempPiv D v :=
  (FibreIso.conjEquiv η).symm.toMulEquiv.toMonoidHom.comp
    ((evalSecAt x ht V' hV' hV'A).comp (MulAut.conj (fibreIsoGal V' hV' η)).toMonoidHom)

theorem continuous_evalSecV : Continuous (evalSecV x ht V' hV' hV'A η) :=
  (FibreIso.conjEquiv η).symm.continuous.comp ((continuous_evalSecAt x ht V' hV' hV'A).comp
    ((continuous_const.mul continuous_id).mul continuous_const))

/-- **`evalSecV` is a section of `augTemp : Π_v → G_{K_v}`** (the conjugation by `η` on `Π^tp`
is the conjugation by `fibreIsoGal η` on `G_{K_v}`, `temperedToEtale_conjEquiv`). -/
theorem augTemp_evalSecV (σ : GKV D v) : augTemp D v (evalSecV x ht V' hV' hV'A η σ) = σ := by
  set g := fibreIsoGal V' hV' η with hg
  have h1 := augT_evalSecAt x ht V' hV' hV'A (g * σ * g⁻¹)
  have h2 : FibreIso.conjEquiv η (evalSecV x ht V' hV' hV'A η σ) =
      evalSecAt x ht V' hV' hV'A (g * σ * g⁻¹) :=
    ContinuousMulEquiv.apply_symm_apply _ _
  have h3 := temperedToEtale_conjEquiv (canonicalValuationSubring (Kv D v)) (DGv D v).R
    (DGv D v).A (Vv D v) (Vv_comap D v) V' hV' η (evalSecV x ht V' hV' hV'A η σ)
  rw [h2] at h3
  change piToGk (DGv D v) (etaleToPi (DGv D v) (temperedToEtale _ _ _ V' hV'
    (evalSecAt x ht V' hV' hV'A (g * σ * g⁻¹)))) = _ at h1
  rw [h3, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv] at h1
  change piToGk (DGv D v) (etaleToPi (DGv D v) (temperedToEtale _ _ _ (Vv D v) (Vv_comap D v)
    (evalSecV x ht V' hV' hV'A η σ))) = σ
  exact mul_left_cancel (mul_right_cancel h1)

/-- **The change of base point exists from the two debts** `PivCountable`, `PivGalSurj`
(`PrimeStrip.exists_tempFibre_iso`; pass-through of both). -/
theorem nonempty_fibreIso_V (hc : PivCountable D v) (hs : PivGalSurj D v) :
    Nonempty (tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Vv D v)
      (Vv_comap D v) ≅
        tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A V' hV') := by
  haveI : Algebra.Smooth (Kv D v) (DGv D v).R := Pi1.Orbifold.GaloisData.smooth_R _
  haveI : IsDomain (DGv D v).R := inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)
  haveI : Finite (DGv D v).A := inferInstanceAs (Finite (Genuine.galoisData _ _ _ false).A)
  exact exists_tempFibre_iso (Vv D v) (Vv_comap D v) V' hV'
    (AdicCompletion.exists_prime_canonical (D.V.sectFin v).maximalIdeal)
    (Pi1.Orbifold.GaloisData.ringKrullDim_R _) (hctbl_of_pivCountable D v hc) hs

end Section

/-- **Continuous sections of `augTemp : Π_v → G_{K_v}` from rational points** (pass-through of
`PivCountable`, `PivGalSurj` for the change of base point): for every `K_v`-rational point `x`
of `X̲_v` at which the coordinate `t` is integral, `evalSecV` at some base point `V' ≤ x.A` and
some fibre isomorphism is a continuous section. Not shown: that `x` lies over an evaluation
point, or that the section takes values in `Π^tp_Ÿ̲`. -/
theorem exists_evalSecV (hc : PivCountable D v) (hs : PivGalSurj D v) (x : RatPoint (DGv D v))
    (ht : Genuine.xG (Xv D v).E ∈ x.A) :
    ∃ s : GKV D v →* TempPiv D v, Continuous s ∧ ∀ σ, augTemp D v (s σ) = σ := by
  obtain ⟨V', hV'A, hV'⟩ := ValuationSubring.exists_le_comap_eq (A := x.A)
    (O := canonicalValuationSubring (Kv D v)) (hk := x.hk) (hkres := fun _ => rfl)
  obtain ⟨η⟩ := nonempty_fibreIso_V V' hV' hc hs
  exact ⟨evalSecV x ht V' hV' hV'A η, continuous_evalSecV x ht V' hV' hV'A η,
    augTemp_evalSecV x ht V' hV' hV'A η⟩

end Iut.Multiradial.MonoTheta
