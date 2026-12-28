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

IUT III, Prop. 3.5 (i) (`references/iut3.txt` l.5833–6000) builds the vertically coric splitting
monoids `Ψ⊥_LGP(n,◦HT^{D-Θ±ellNF})_v` from the étale theta class of `Π_v` restricted along the
evaluation sections at the labels `j ∈ F*_l` (IUT II, Cor. 2.4 (ii) (c), Cor. 2.5 (ii),
Rem. 2.5.1 (i)), so that the Gaussian element is computed from `Π_v`. WP-PSI
(`Multiradial/PsiLGP.lean`) instead **defines** the Gaussian element `gaussEt v = (κ(q_v^{j²}))_j`
from `D.qroot`. This file compares the two: it proves that the theta class of the genuine `X̲_v`
(WP-B2c's `thetaClassAtV`), restricted to the decomposition group of a base point over the
evaluation point labelled `j + 1`, **is** the pull-back of `gaussEt_j^{−ℓ}`, up to the Kummer
class of a sign and the label-`0` value `κ(Θ̈(i))`.

## Results

* **`ThetaEvalKummer hv hi a m u hu y`** (a statement, `abbrev` of the generic
  `GaussThetaGeneric.ThetaEvalKummerG`): "the theta class of `X̲_v` at the evaluation point
  labelled `a` is the pull-back of `y ∈ H¹(G_v, Ẑ(1))`", spelled out in its docstring. The
  comparison of coefficients and groups is through an arbitrary `K_v`-embedding
  `ψ : \bar{ℚ}_p → Ω_v` (the statement quantifies over all of them; one exists,
  `nonempty_embV`): `μ_n(\bar{ℚ}_p) → μ_n(Ω_v)` by `ψ` and `D_{V'} → Gal(\bar{ℚ}_p/K_v)` by
  restriction along `ψ` (`PsiLGPTheta.resOf`).
* **`thetaEvalKummer_kum`** (proved; no named hypothesis, no flagged hypothesis): it holds for
  `y = κ(s_v^{−a²}·Θ̈(i))`.
* **`thetaEvalKummer_gaussEt`** (proved): at the label `j + 1` it holds for
  `y = (κ(svSign)^{j+1} · gaussEt_j^ℓ)^{−1} · κ(Θ̈(i))`, `svSign = s_v/q_v^ℓ ∈ {±1}`
  (`PsiLGPTheta.svSign_sq`, from the uniqueness of the Tate parameter); and
  **`thetaEvalKummer_zero`** (proved): at the label `0` it holds for `y = κ(Θ̈(i))`.
* `thetaI hv hi`: `Θ̈(i) ∈ K_v^×` (nonzero: `etaleTheta_evalPoint_ne_zero`).

**Inputs actually used.** The theta class is WP-B2c's `thetaClassAtV` (MR14's chosen theta
system of the Tate curve `E_{q_v}` pulled back along `ι`; it depends on `D` through `K_v`, the
curve `X̲_v`, its Tate structure, `s_v` and the base point `V'`); `gaussEt` depends on `D` only
through `K_v ⊆ \bar{ℚ}_p`, `l` and `D.qroot`. The comparison uses `ψ` (arbitrary) and the
proved identity `s_v = ±q_v^ℓ`.

## What remains (precisely)

So `gaussEt` is now related to the theta class of `X̲_v`, but `Ψ⊥_LGP` is **not yet computed
from `Π_v` alone**, for these reasons:

1. **Base points.** The comparison holds on the decomposition group of a base point `V'` over
   MR14's rational point `x` over the evaluation point, i.e. in `Π^tp_{X̲_v}` at the base point
   `V'`, not in `Π_v` at its fixed base point `Vv D v`. Moving it needs a change of base point
   that controls the theta class at Galois elements acting nontrivially on `μ_n`; WP-F2's
   change of base point only handles elements acting trivially. Under a change of base point the
   class changes by an element of `Π_X` (the theta function picks up the factors of its
   functional equation), so this is a genuine computation, not a formality.
2. **Open subgroup, finite level.** Only the Galois elements whose conjugate fixes the levels
   `L 0`, `L m` are covered (an open subgroup of `D_{V'}`), and only mod `n ∣ 2(m+1)`.
   Restriction to an open subgroup is not injective on `H¹`, so `gaussEt` is not *determined* by
   these statements (no uniqueness is claimed).
3. **Rational points.** The statement at the label `a` and level `m` needs `u ∈ K_v^×` with
   `u^{2(m+1)} = s_v^a·i`; if there is none, the statement is not available at that level.
4. **The `l`-th root.** Only `gaussEt_j^{−ℓ}` occurs: the repo's `Π_v` is `X̲_v`, not the `l`-cover
   `X̿_v` of IUT I, Def. 3.1 (e) (WP-B0b).
5. **Coefficients.** `Ẑ(1)` is `lim μ_n(\bar{ℚ}_p)`, compared with `μ_n(Ω_v)` through `ψ`; the
   group-theoretic cyclotome of `Π_v` (cyclotomic rigidity, [EtTh] Cor. 2.19) is not used, and
   the restriction `D_{V'} → Gal(\bar{ℚ}_p/K_v)` along `ψ` is not identified with
   `Π_v → G_v` (`piToG`; surjectivity at `V^bad` is debt H3).
6. **The sign** `svSign ∈ {±1}` is not determined; `κ(svSign)` lies in `κ(μ_2) ⊆ κ(μ_{2l})`, the
   unit part of `Ψ⊥_LGP`, so it is within the indeterminacy of IUT II, Rem. 2.5.1 (i)
   (`references/iut2.txt` l.4219–4240: "the set `θ^j(Π_v)` consists of precisely the
   `μ_{2l}`-orbit of the “theta value” `q_v^{j²}`"). Rem. 2.5.1 (ii) (l.4243) speaks of "[the
   reciprocals of the `l`-th powers of] the theta values", which is what `X̲_v` gives here.
7. **Label-0 normalisation.** Dividing out the label-`0` value `κ(Θ̈(i))` (IUT's
   normalisation, IUT II Cor. 2.5 (ii)) is not done: it needs a comparison of base points over
   different evaluation points (cf. gap 1); the statements keep the factor `κ(Θ̈(i))`.
8. **Omitted conjunct.** `ThetaEvalKummerG` does not assert an existence conjunct
   `∃ W ≤ x.A` (a base point below `x.A`); it only treats the base points `V'` with
   `valX ≤ x.A`, so it is vacuous if there are none. This omission is deliberate.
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

set_option synthInstance.maxHeartbeats 400000 in
-- the torsion-freeness instances for `K_v → Ω_v` are found, but slowly
/-- `K_v`-embeddings `\bar{ℚ}_p → Ω_v` exist (`IsAlgClosed.lift`). -/
lemma nonempty_embV : Nonempty (PadicAlgCl (pv D v) →ₐ[Kv D v] OmV D v) := by
  haveI : Module.IsTorsionFree (Kv D v) (OmV D v) := inferInstance
  haveI : Module.IsTorsionFree (Kv D v) (PadicAlgCl (pv D v)) := inferInstance
  exact ⟨IsAlgClosed.lift⟩

/-! ### The generic statement (data of `EtaleTheta/ThetaClassPullEval.lean`) -/

namespace GaussThetaGeneric

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {i : Kˣ} (hi : i ^ 2 = -1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  (Q : Type*) [Field Q] [Algebra K Q] [IsGalois K Q] [IsSepClosed Q]

include hi in
/-- **"The pulled-back theta class at the evaluation point labelled `a` is the pull-back of
`y ∈ H¹(Gal(Q/K), Ẑ(1))`"** (generic form of `MonoTheta.ThetaEvalKummer`, which documents it).
A definition (a statement); no property is asserted here. -/
def ThetaEvalKummerG (a : ℤ) (m : ℕ) (u : Kˣ) (hu : u ^ (2 * (m + 1)) = evalPoint s i a)
    (y : ContH1 (Q ≃ₐ[K] Q) (ZHatOne K Q)) : Prop :=
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  ∃ (x : RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO m)
      (thetaSysL_open h2 h12 hs O hO m))),
    LiesOverEval h2 h12 hs hO hi a m u hu x ∧
    ∀ (V : ValuationSubring (Ω E)) (hV : V.comap (algebraMap K (Ω E)) = O),
    valX hC (V := V) ≤ x.A →
    ∀ (ψ : Q →ₐ[K] Ω E) (k : KummerIndex K), k.n ∣ 2 * (m + 1) →
    ∀ (c : ContH1.cocycles (piYddPre h2 h12 hs hO hgp hC hV) (Mu k.n (Ω E)))
      (_ : ContH1.mk c = thetaClassFull h2 h12 hs hO hgp hC hV k.n)
      (d : ContH1.cocycles (Q ≃ₐ[K] Q) (Mu k.n Q)) (_ : ContH1.mk d = h1Proj K Q k y),
    ∃ w : Ω E, w ≠ 0 ∧
      ∀ (τ : decompositionGroup (galoisData E ℓ M false).R V)
        (hτ0 : ∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : FFClosure (curveE t.tateCurve) ≃ₐ[
            (dataX t.tateCurve).R] FFClosure (curveE t.tateCurve)) x = x)
        (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO m, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : FFClosure (curveE t.tateCurve) ≃ₐ[
            (dataX t.tateCurve).R] FFClosure (curveE t.tateCurve)) x = x),
        ((Mu.val (c ⟨_, galoisToTempered_mem_piYddPre h2 h12 hs hO hgp hC hV τ hτ0⟩) :
          (Ω E)ˣ) : Ω E) =
          ψ ((Mu.val (d (resOf ψ ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E).restrictScalars
            K))) : Qˣ) : Q) * ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) w / w)

set_option maxHeartbeats 2000000 in
-- as for `thetaClassFull_evalPoint`
include hi in
/-- **Generic form of `MonoTheta.thetaEvalKummer_kum`** (proved): `ThetaEvalKummerG` holds for
`y = κ(s^{−a²}·θ)`, `θ = Θ̈(i)`. -/
theorem thetaEvalKummerG_kummerZHat (a : ℤ) (m : ℕ) (u : Kˣ)
    (hu : u ^ (2 * (m + 1)) = evalPoint s i a) (θ : Kˣ) (hθ : (θ : K) = etaleTheta t i) :
    ThetaEvalKummerG h2 h12 hs hO hi hgp hC Q a m u hu (kummerZHat K Q (s ^ (-a ^ 2) * θ)) := by
  obtain ⟨x, hx, -, H⟩ := thetaClassFull_evalPoint h2 h12 hs hO hi hgp hC a m u hu
  refine ⟨x, hx, fun V hV hle ψ k hk c hc d hd => ?_⟩
  obtain ⟨β, ζ, hβ, hβ0, -, hζ0, Hc⟩ := H V hV hle k.n hk c hc
  rw [h1Proj_kummerZHat] at hd
  have hβ' : β ^ k.n = algebraMap K (Ω E) ((s ^ (-a ^ 2) * θ : Kˣ) : K) := by
    rw [hβ, Units.val_mul, Units.val_zpow_eq_zpow_val, hθ]
  obtain ⟨z, hz0, Hz⟩ := exists_kummer_pullback ψ _ d hd hβ' hβ0
  refine ⟨ζ / z, div_ne_zero hζ0 hz0, fun τ hτ0 hτm => ?_⟩
  have hfz : (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) z ≠ 0 :=
    (map_ne_zero_iff _ (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E).injective).2 hz0
  exact kummer_coboundary_div (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E).toRingEquiv.toRingHom
    hβ0 hζ0 hz0 hfz (Hc τ hτ0 hτm) (Hz _)

end GaussThetaGeneric

section Eval

variable (hv : v ∈ D.VBad) {i : (Kv D v)ˣ} (hi : i ^ 2 = -1)

include hi in
/-- **"The theta class of `X̲_v` at the evaluation point labelled `a` is the pull-back of `y`"**,
for a class `y ∈ H¹(G_v, Ẑ(1))` (`G_v = Gal(\bar{ℚ}_p/K_v)`, `PsiLGP.HG v`), at the level
`N = 2(m+1)` and a point `u ∈ K_v^×` with `u^N = s_v^a·i`. Spelled out
(`GaussThetaGeneric.ThetaEvalKummerG` at the data of `D`): there is MR14's `K_v`-rational point
`x` of the level `L m` of the chosen theta system over `u` (`LiesOverEval`) such that for every
base point `V'` of `Ω_v` over `x` (`φ(V') ≤ x.A`), every `K_v`-embedding
`ψ : \bar{ℚ}_p → Ω_v`, every `n ∣ N`, every representative `c` of the theta class
`thetaClassAtV hv V' hV' n` (on `ι⁻¹(Π^tp_Ÿ) ⊆ Π^tp_{X̲_v}` at the base point `V'`) and every
representative `d` of the mod-`n` reduction of `y`, there is `w ∈ Ω_v^×` with
`c(τ) = ψ(d(τ|_{\bar{ℚ}_p})) · τw/w` for all Galois elements `τ ∈ D_{V'}` whose conjugate fixes
the levels `L 0` and `L m`; `τ|_{\bar{ℚ}_p}` is the restriction along `ψ`
(`PsiLGPTheta.resOf`). **A definition (a statement); no property is asserted here.** -/
abbrev ThetaEvalKummer (a : ℤ) (m : ℕ) (u : (Kv D v)ˣ)
    (hu : u ^ (2 * (m + 1)) = evalPoint (sv hv) i a) (y : HG v) : Prop :=
  GaussThetaGeneric.ThetaEvalKummerG (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hi hgp_Xv_le (tateS hv).hC (PadicAlgCl (pv D v)) a m u hu y

set_option maxHeartbeats 2000000 in
-- as for `thetaClassAtV_evalPoint`
include hi in
/-- **The theta class of `X̲_v` at the evaluation point labelled `a` is the pull-back of
`κ(s_v^{−a²}·Θ̈(i))`** (proved; no flagged hypothesis): `ThetaEvalKummer` for
`y = κ(s_v^{−a²}·Θ̈(i)) ∈ H¹(G_v, Ẑ(1))` (`PsiLGP.kum`). From WP-B2c's
`thetaClassFull_evalPoint` (the class is the Kummer cocycle of an `n`-th root `β ∈ Ω_v` of
`s_v^{−a²}·Θ̈(i)`) and `PsiLGPTheta.exists_kummer_pullback` (the mod-`n` reduction of `κ(b)`,
pulled back along `ψ`, is the Kummer cocycle of any `n`-th root of `b` in `Ω_v`), with
`h1Proj_kummerZHat`. -/
theorem thetaEvalKummer_kum (a : ℤ) (m : ℕ) (u : (Kv D v)ˣ)
    (hu : u ^ (2 * (m + 1)) = evalPoint (sv hv) i a) :
    ThetaEvalKummer hv hi a m u hu (kum v (sv hv ^ (-a ^ 2) * thetaI hv hi)) :=
  GaussThetaGeneric.thetaEvalKummerG_kummerZHat (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hi hgp_Xv_le (tateS hv).hC (PadicAlgCl (pv D v)) a m u hu
    (thetaI hv hi) rfl

include hi in
/-- **The label-`0` normalisation** (proved): at the evaluation point labelled `0` the theta
class is the pull-back of `κ(Θ̈(i))` (`thetaEvalKummer_kum` at `a = 0`). -/
theorem thetaEvalKummer_zero (m : ℕ) (u : (Kv D v)ˣ)
    (hu : u ^ (2 * (m + 1)) = evalPoint (sv hv) i 0) :
    ThetaEvalKummer hv hi 0 m u hu (kum v (thetaI hv hi)) := by
  have h := thetaEvalKummer_kum hv hi 0 m u hu
  rwa [show (-(0 : ℤ) ^ 2) = 0 by norm_num, zpow_zero, one_mul] at h

include hi in
/-- **The theta class of `X̲_v` at the evaluation point labelled `j + 1` is the pull-back of
`gaussEt_j^{−ℓ}`, up to `κ(±1)` and the label-`0` value `κ(Θ̈(i))`** (proved; no flagged
hypothesis): `ThetaEvalKummer` for `y = (κ(svSign)^{j+1} · gaussEt_j^ℓ)^{−1} · κ(Θ̈(i))`, where
`gaussEt v j = κ(q_v^{(j+1)²})` is WP-PSI's Gaussian element (`PsiLGP.gaussEt`) and
`svSign = s_v/q_v^ℓ ∈ {±1}` (`PsiLGPTheta.svSign_sq`). From `thetaEvalKummer_kum` and
`PsiLGPTheta.kum_sv_zpow_neg_sq`. -/
theorem thetaEvalKummer_gaussEt (j : Fin (Iut.Wall.nC D)) (m : ℕ) (u : (Kv D v)ˣ)
    (hu : u ^ (2 * (m + 1)) = evalPoint (sv hv) i ((j.1 + 1 : ℕ) : ℤ)) :
    ThetaEvalKummer hv hi ((j.1 + 1 : ℕ) : ℤ) m u hu
      ((kum v (svSign hv) ^ (j.1 + 1) * gaussEt v j ^ D.ℓ)⁻¹ * kum v (thetaI hv hi)) := by
  have h := thetaEvalKummer_kum hv hi ((j.1 + 1 : ℕ) : ℤ) m u hu
  rwa [map_mul, kum_sv_zpow_neg_sq] at h

end Eval

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes (see
-- `Iut/Util/SkipPremiseIndex.lean`)
skip_premise_index
