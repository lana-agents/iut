/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.EvalSectionV
import Iut.Multiradial.PsiLGPTheta
import Iut.Util.SkipPremiseIndex

/-!
# The theta class of `X̲_v` at the evaluation points versus `gaussEt` (MR30 Phase I, WP-PSI2)

placeholder
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.Multiradial.MonoTheta

attribute [local instance low] Classical.propDecidable
attribute [local instance] Iut.Multiradial.PrimeStrip.padicAlg
  Iut.Multiradial.LogLink.finiteDimensional_Kv Iut.Multiradial.LogLink.algKv

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.CoordChange Iut.Multiradial.PrimeStrip
open NumberField Anabelian Anabelian.Genuine Iut.Multiradial.PrimeStrip.GaloisLimit
open Iut.Multiradial.PsiLGP Iut.Multiradial.PsiLGPTheta

/-- Elementary: two Kummer cocycles of the same `β`, up to coboundaries of `ζ` and `z`, differ by
the coboundary of `ζ / z`. -/
lemma kummer_coboundary_div {Ω : Type*} [Field Ω] (f : Ω →+* Ω) {β ζ z c d : Ω} (hβ0 : β ≠ 0)
    (hζ0 : ζ ≠ 0) (hz0 : z ≠ 0) (hfz : f z ≠ 0) (hc : c = f β / β * (f ζ / ζ))
    (hd : d = f β / β * (f z / z)) : c = d * (f (ζ / z) / (ζ / z)) := by
  rw [hc, hd, map_div₀]
  field_simp

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

section Theta

variable (hv : v ∈ D.VBad) {i : (Kv D v)ˣ} (hi : i ^ 2 = -1)

include hi in
lemma etaleTheta_i_ne_zero : etaleTheta (tateS hv).t i ≠ 0 := by
  have h := etaleTheta_evalPoint_ne_zero (t := (tateS hv).t) (by norm_num) (sv_sq hv) hi 0
  simpa [evalPoint] using h

/-- **`Θ̈(i)` as a unit of `K_v`** (the value of the theta function at the evaluation point labelled
`0`; nonzero, `etaleTheta_evalPoint_ne_zero`). -/
def thetaI : (Kv D v)ˣ := Units.mk0 _ (etaleTheta_i_ne_zero hv hi)

end Theta

/-- `K_v`-embeddings `\bar{ℚ}_p → Ω_v` exist (`IsAlgClosed.lift`). -/
lemma nonempty_embV : Nonempty (PadicAlgCl (pv D v) →ₐ[Kv D v] OmV D v) := by
  haveI : Module.IsTorsionFree (Kv D v) (OmV D v) := by
    set_option synthInstance.maxHeartbeats 400000 in infer_instance
  haveI : Module.IsTorsionFree (Kv D v) (PadicAlgCl (pv D v)) := by
    set_option synthInstance.maxHeartbeats 400000 in infer_instance
  exact ⟨IsAlgClosed.lift⟩

section Eval

variable (hv : v ∈ D.VBad) {i : (Kv D v)ˣ} (hi : i ^ 2 = -1)

set_option maxHeartbeats 2000000 in
-- as for `thetaClassAtV_evalPoint`
include hi in
/-- **"The theta class of `X̲_v` at the evaluation point labelled `a` is the pull-back of `y`"**,
for a class `y ∈ H¹(G_v, Ẑ(1))` (`G_v = Gal(\bar{ℚ}_p/K_v)`, `PsiLGP.HG v`), at the level
`N = 2(m+1)` and a point `u ∈ K_v^×` with `u^N = s_v^a·i`: there is MR14's `K_v`-rational point
`x` of the level `L m` over `u` (`LiesOverEval`) such that for every base point `V'` of `Ω_v` over
`x` (`φ(V') ≤ x.A`), every `K_v`-embedding `ψ : \bar{ℚ}_p → Ω_v`, every `n ∣ N` (invertible in
`K_v`), every representative `c` of the theta class `thetaClassAtV hv V' hV' n` and every
representative `d` of the mod-`n` reduction of `y`, the two cocycles agree up to a coboundary on
the Galois elements `τ ∈ D_{V'}` whose conjugate fixes `L 0` and `L m`:
`c(τ) = ψ(d(τ|_{\bar{ℚ}_p})) · τw/w`, the restriction `τ|_{\bar{ℚ}_p}` along `ψ`
(`PsiLGPTheta.resOf`). **A definition (a statement); no property is asserted here.** -/
def ThetaEvalKummer (a : ℤ) (m : ℕ) (u : (Kv D v)ˣ) (hu : u ^ (2 * (m + 1)) = evalPoint (sv hv) i a)
    (y : HG v) : Prop :=
  haveI := thetaSysL_fact (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    (canonicalValuationSubring (Kv D v)) mem_canonical_iff
  haveI := thetaSysL_etale (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    (canonicalValuationSubring (Kv D v)) mem_canonical_iff
  ∃ (x : RatPoint (fieldData (transcendental_tau (tateS hv).t.tateCurve)
      (thetaSysL (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
        (canonicalValuationSubring (Kv D v)) mem_canonical_iff m)
      (thetaSysL_open (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
        (canonicalValuationSubring (Kv D v)) mem_canonical_iff m))),
    LiesOverEval (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff hi a m u hu x ∧
    ∀ (V' : ValuationSubring (OmV D v))
      (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v)),
    valX (tateS hv).hC (V := V') ≤ x.A →
    ∀ (ψ : PadicAlgCl (pv D v) →ₐ[Kv D v] OmV D v) (k : KummerIndex (Kv D v)),
    k.n ∣ 2 * (m + 1) →
    ∀ (c : ContH1.cocycles (piYddPre (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
        mem_canonical_iff hgp_Xv_le (tateS hv).hC hV') (Mu k.n (OmV D v)))
      (_ : ContH1.mk c = thetaClassAtV hv V' hV' k.n)
      (d : ContH1.cocycles (PadicAlgCl (pv D v) ≃ₐ[Kv D v] PadicAlgCl (pv D v))
        (Mu k.n (PadicAlgCl (pv D v))))
      (_ : ContH1.mk d = h1Proj (Kv D v) (PadicAlgCl (pv D v)) k y),
    ∃ w : OmV D v, w ≠ 0 ∧
      ∀ (τ : decompositionGroup (DGv D v).R V')
        (hτ0 : ∀ x ∈ thetaSysL (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
            (canonicalValuationSubring (Kv D v)) mem_canonical_iff 0,
          ((conjIota hgp_Xv_le (tateS hv).hC τ :
            decompositionGroup (dataX (tateS hv).t.tateCurve).R _) :
              FFClosure (curveE (tateS hv).t.tateCurve) ≃ₐ[(dataX (tateS hv).t.tateCurve).R]
                FFClosure (curveE (tateS hv).t.tateCurve)) x = x)
        (_ : ∀ x ∈ thetaSysL (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
            (canonicalValuationSubring (Kv D v)) mem_canonical_iff m,
          ((conjIota hgp_Xv_le (tateS hv).hC τ :
            decompositionGroup (dataX (tateS hv).t.tateCurve).R _) :
              FFClosure (curveE (tateS hv).t.tateCurve) ≃ₐ[(dataX (tateS hv).t.tateCurve).R]
                FFClosure (curveE (tateS hv).t.tateCurve)) x = x),
        ((Mu.val (c ⟨_, galoisToTempered_mem_piYddPre (norm_two_Kv hv) twelve_ne_zero_Kv
          (sv_sq hv) mem_canonical_iff hgp_Xv_le (tateS hv).hC hV' τ hτ0⟩) :
            (OmV D v)ˣ) : OmV D v) =
          ψ ((Mu.val (d (resOf ψ ((τ : OmV D v ≃ₐ[(DGv D v).R] OmV D v).restrictScalars
              (Kv D v)))) : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v)) *
            ((τ : OmV D v ≃ₐ[(DGv D v).R] OmV D v) w / w)

set_option maxHeartbeats 2000000 in
-- as for `thetaClassAtV_evalPoint`
include hi in
/-- **The theta class of `X̲_v` at the evaluation point labelled `a` is the pull-back of
`κ(s_v^{−a²}·Θ̈(i))`** (proved; no flagged hypothesis): `ThetaEvalKummer` for
`y = κ(s_v^{−a²}·Θ̈(i)) ∈ H¹(G_v, Ẑ(1))` (`PsiLGP.kum`). From WP-B2c's
`thetaClassAtV_evalPoint` (the class is the Kummer cocycle of an `n`-th root `β ∈ Ω_v`) and
`PsiLGPTheta.exists_kummer_pullback` (the mod-`n` reduction of `κ(b)`, pulled back along `ψ`, is
the Kummer cocycle of any `n`-th root of `b` in `Ω_v`), with `h1Proj_kummerZHat`. -/
theorem thetaEvalKummer_kum (a : ℤ) (m : ℕ) (u : (Kv D v)ˣ)
    (hu : u ^ (2 * (m + 1)) = evalPoint (sv hv) i a) :
    ThetaEvalKummer hv hi a m u hu (kum v (sv hv ^ (-a ^ 2) * thetaI hv hi)) := by
  obtain ⟨x, hx, -, H⟩ := thetaClassAtV_evalPoint hv hi a m u hu
  refine ⟨x, hx, fun V' hV' hle ψ k hk c hc d hd => ?_⟩
  obtain ⟨β, ζ, hβ, hβ0, -, hζ0, Hc⟩ := H V' hV' hle k.n hk c hc
  rw [kum, h1Proj_kummerZHat] at hd
  have hβ' : β ^ k.n = algebraMap (Kv D v) (OmV D v)
      ((sv hv ^ (-a ^ 2) * thetaI hv hi : (Kv D v)ˣ) : Kv D v) := by
    rw [hβ, Units.val_mul, Units.val_zpow_eq_zpow_val]
    rfl
  obtain ⟨z, hz0, Hz⟩ := exists_kummer_pullback ψ _ d hd hβ' hβ0
  refine ⟨ζ / z, div_ne_zero hζ0 hz0, fun τ hτ0 hτj => ?_⟩
  set τ' : OmV D v ≃ₐ[Kv D v] OmV D v :=
    (τ : OmV D v ≃ₐ[(DGv D v).R] OmV D v).restrictScalars (Kv D v) with hτ'
  have hfz : τ' z ≠ 0 := (map_ne_zero_iff _ τ'.injective).2 hz0
  exact kummer_coboundary_div τ'.toRingEquiv.toRingHom hβ0 hζ0 hz0 hfz (Hc τ hτ0 hτj) (Hz τ')

end Eval

end Iut.Multiradial.MonoTheta
