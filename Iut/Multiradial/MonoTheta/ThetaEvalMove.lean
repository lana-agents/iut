/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.GaussThetaV
import Iut.Multiradial.MonoTheta.ThetaClassBasePoint
import Iut.Util.SkipPremiseIndex

/-!
# The Gaussian factor from the theta class of `Π_v`: base point and label-`0` normalisation
# (MR30 Phase I, WP-PSI3)

IUT I, Example 4.4 (i) (`references/iut1.txt` l.6374–6420) defines the evaluation sections
`G_v → Π_v` of the evaluation points of `X̿_v` ("the value of the theta function `Θ_v` … at a point
lying over an evaluation point arising from a cusp with label `j` is contained in the
`μ_{2l}`-orbit of `{q_v^{j²}}`"); IUT II, Cor. 2.5 (ii) (`references/iut2.txt` l.4131–4200)
restricts the theta class of `Π_v` to these decomposition groups, and IUT III, Prop. 3.5 (i)
builds `Ψ⊥_LGP` from the resulting values. WP-PSI2 (`MonoTheta/GaussThetaV.lean`) compared the
theta class of `X̲_v` at MR14's rational points over the evaluation points with `gaussEt`, but at
base points `V'` over those points and keeping the label-`0` factor `κ(Θ̈(i))`. This file moves
the comparison to an arbitrary base point `V` — in particular to the base point `Vv D v` of
`Π_v` — along a change of base point, and divides label `a` by label `0`.

## The mathematics

The pulled-back theta class at an element acting trivially on `μ_n` is MR14's étale Kummer class
`κ_n(η_{n-1})` at a lift in `Π_X̲` of its image (WP-F2's `evalTriv_classOfIotaP_eq`); this is
base-point free. An isomorphism `η : F_V ≅ F_{V'}` of tempered fibre functors conjugates the image
in `Π_X̲` by its étale transport `e` (`tempToPi_conjEquiv_symm`). So the value at `η⁻¹ ∘ τ ∘ η`
(`τ ∈ D_{V'}`) is `κ_n(η_{n-1})` at `ê⁻¹ τ ê`, which equals its value at `τ` **if a lift `ê` of `e`
fixes `μ_n`, the level `L (n-1)` and an `n`-th root of `η_{n-1}`** (`evalTriv_kummerMap_conj`).
This condition is necessary in general, not an artefact: moving along `e` replaces the point over
the evaluation point by its translate under `e`, and the theta function changes by the factors of
its functional equation. We call such a change of base point *adapted* (`MovedEvalAt`); it is the
formal counterpart of IUT's choice of the conjugate `Π^γ_{v▶̈}` with its labelled cusps in
IUT II Cor. 2.4 (ii), Cor. 2.5 (ii), (iii).

## Results (all **proved**; no named or flagged hypothesis beyond those displayed)

* `evalTriv_kummerMap_conj` (generic): `κ_n(u)` at `c⁻¹hc` equals its value at `h` if `c` fixes
  `μ_n` and `u^{1/n}`.
* `evalTriv_thetaClassPull_conj`, **`evalTriv_thetaClassPull_moved`** (generic, chosen system):
  the theta class at two base points; at `η⁻¹ τ η` (base point `V`) it equals `thetaClassFull` at
  `τ` (base point `V'`), for an adapted lift `ê`.
* **`thetaClassPull_moved_evalPoint`**, **`thetaClassPull_movedEval`**: at moved evaluation
  elements `γ` over MR14's point `x` over `u` (`u^{2(j+1)} = s^a·i`), the theta class mod `j + 1`
  takes the value `σ(β)/β`, `σ = augT γ ∈ G_K` the image of `γ`, `β ∈ k̄` any `(j+1)`-th root of
  `s^{−a²}·Θ̈(i)`. In particular the value depends on `γ` only through `σ`.
* **`thetaClassPull_movedEval_div`**, `ThetaGaussRatioG`, `thetaGaussRatioG_holds`: label `a`
  against label `0` at the same level: for moved evaluation elements `γ` (label `a`) and `γ₀`
  (label `0`) **with the same image `σ` in `G_K`**, `θ(γ) = σ(β)/β · θ(γ₀)`, `β^{j+1} = s^{−a²}`:
  the label-`0` value `Θ̈(i)` is divided out.
* At `Π_v`: **`ThetaGaussRatio`**, **`thetaGaussRatio_holds`**: at the base point `Vv D v` of
  `Π_v`, on `Π^tp_Ÿ̲ = piYddTemp hv` with the class `thetaClassV hv (m+1) h` (which exists only
  under the flagged compatibility `h`, see `ThetaClassV.lean`; it enters only there), label `j + 1`
  against label `0` gives the Kummer character of `g = (svSign^{j+1} · (q_v^{(j+1)²})^ℓ)^{−1}`,
  i.e. of the element whose Kummer class is `(κ(±1)^{j+1}·gaussEt_j^ℓ)^{−1}`
  (`PsiLGPTheta.sv_zpow_neg_sq`; `gaussEt_j = κ(gaussUnit v j)` by definition).
  `moved_mem_piYddTemp` (generic `moved_mem_ker_sign`): a moved Galois element lies in
  `Π^tp_Ÿ̲ = Ker(χ_v, ε_v)` as soon as `τ` fixes `√(x − e)` (no condition on `η`).

**Inputs actually used.** The theta class is MR14's chosen system pulled back along `ι` (WP-B0c,
WP-B2c); at `Π_v` it depends on `D` through `K_v`, `X̲_v`, its Tate structure, `s_v`, `O_v` and
`Vv D v`. The statements quantify over the change of base point `η`, its lift `ê`, the base point
`V'` and `τ`; the Gaussian side depends on `D` only through `K_v`, `l`, `D.qroot` and `s_v`.
`i` (`i² = −1`) and the points `u`, `u₀` are inputs.

## What remains (precisely)

1. **Existence of adapted changes of base point.** `MovedEvalAt` requires a lift `ê` of the étale
   transport of `η` acting trivially at the finite level `(L j, μ_{j+1}, η_j^{1/(j+1)})`. Changes of
   base point exist from the debts `PivCountable`, `PivGalSurj` (`nonempty_fibreIso_V`); that one
   can be chosen adapted would follow from composing with an automorphism of the fibre functor at
   `V'` whose étale image approximates `e⁻¹` (density of the image of `Π^tp` in `Π` at finite
   level). **Not proved here**, and not stated as a debt (no consumer). So the statements are
   vacuous if there is no adapted change of base point. *Closed in `ThetaEvalAdapted.lean`
   (WP-PSI4)* from the density of the image of tfg's `Π^tp` in `Π` (a named debt there).
2. **The same image in `G_K`.** The label comparison is for `γ`, `γ₀` with equal image in `G_K`
   (as for two evaluation sections evaluated at the same `σ`). That every `σ` (in an open subgroup)
   is the image of moved evaluation elements at both labels is not proved here (it needs the
   surjectivity of `D_{V'} ∩ (open conditions) → G_K` and of item 1). *Closed in
   `ThetaEvalAdapted.lean` (WP-PSI4)* for `σ` in an open subgroup (`exists_movedEvalAt_pair`).
3. **Open subgroups, finite level, rational points**: as in WP-PSI2 (only `τ` fixing `μ_{j+1}`,
   `L 0`, `L j`; only mod `j + 1`; `u`, `u₀ ∈ K_v` are inputs).
4. **The `l`-th root.** Only `(q_v^{(j+1)²})^ℓ` occurs: `Π_v` is `X̲_v`, not `X̿_v` (WP-B0b).
5. **The sign.** `svSign ∈ {±1}` is not determined (`PsiLGPTheta.svSign_eq_one_or_neg_one`); it lies
   in the `μ_{2l}`-indeterminacy of IUT II Rem. 2.5.1 (i).
6. **Galois groups.** `σ` lies in `G_{K_v} = Gal(k̄/K_v)`, `k̄ ⊆ Ω_v` (the target of `augTemp`),
   while `gaussEt` lives in `H¹(Gal(\bar{ℚ}_p/K_v), Ẑ(1))`; the statement is the Kummer character
   of the element `g` itself, the comparison of the two Galois groups (through a `K_v`-embedding
   `\bar{ℚ}_p → Ω_v`) is not written out. Inflation from `G_{K_v}` to `Π_v` (debt H3 at `V^bad`)
   is not used: the values are computed at elements of `Π_v`. *Written out in
   `ThetaEvalAdapted.lean` (WP-PSI4, `gaussKummer_eval`)* for `σ` fixing `μ_{j+1}`.
7. **Flagged compatibility.** At `Π_v` the class `thetaClassV` exists only under the flagged
   compatibility of `ThetaClassV.lean` (no published source; possibly false as formalised); the
   generic results hold for every subgroup satisfying it, and for `thetaClassFull` without it.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.Multiradial.MonoTheta

attribute [local instance low] Classical.propDecidable

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.CoordChange

/-! ### The étale Kummer class at a conjugate (generic) -/

section KummerConj

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  [CharZero k] [IsGalois (K₀ k t) Ω] [IsSepClosed Ω]

/-- **The étale Kummer class `κ_n(u)` at `c⁻¹ h c` equals its value at `h`** if `c` fixes `μ_n`
and the chosen root `u^{1/n}` (and `h` acts trivially on `μ_n`): evaluation at elements acting
trivially is multiplicative (`ContH1.evalTriv_mul`), and `κ_n(u)` vanishes at `c^{±1}`
(`evalTriv_kummerMap_eq_one`). -/
theorem evalTriv_kummerMap_conj (D : Pi1.Orbifold.GaloisData k t) (n : ℕ) [NeZero n]
    (u : units D) (c h : D.H) (hc : ∀ ζ : Mu n Ω, (c : Pi D) • ζ = ζ)
    (hcr : (c : Ω ≃ₐ[K₀ k t] Ω) ((kummerRoot n (F D) Ω (u : (F D)ˣ) : Ωˣ) : Ω) =
      kummerRoot n (F D) Ω (u : (F D)ˣ))
    (hh : ∀ ζ : Mu n Ω, (h : Pi D) • ζ = ζ)
    (hchc : ∀ ζ : Mu n Ω, ((c⁻¹ * h * c : D.H) : Pi D) • ζ = ζ) :
    ContH1.evalTriv ((c⁻¹ * h * c : D.H) : Pi D) hchc (kummerMap D n u) =
      ContH1.evalTriv (h : Pi D) hh (kummerMap D n u) := by
  have hci : ∀ ζ : Mu n Ω, ((c⁻¹ : D.H) : Pi D) • ζ = ζ := fun ζ => by
    conv_lhs => rw [← hc ζ]
    rw [← mul_smul, ← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one, one_smul]
  have hcir : ((c⁻¹ : D.H) : Ω ≃ₐ[K₀ k t] Ω) ((kummerRoot n (F D) Ω (u : (F D)ˣ) : Ωˣ) : Ω) =
      kummerRoot n (F D) Ω (u : (F D)ˣ) := by
    conv_lhs => rw [← hcr]
    change ((c : Ω ≃ₐ[K₀ k t] Ω)⁻¹) ((c : Ω ≃ₐ[K₀ k t] Ω) _) = _
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hch : ∀ ζ : Mu n Ω, ((c⁻¹ * h : D.H) : Pi D) • ζ = ζ := fun ζ => by
    rw [QuotientGroup.mk_mul, mul_smul, hh, hci]
  have e1 : ((c⁻¹ * h * c : D.H) : Pi D) = ((c⁻¹ * h : D.H) : Pi D) * (c : Pi D) :=
    QuotientGroup.mk_mul _ _ _
  have e2 : ((c⁻¹ * h : D.H) : Pi D) = ((c⁻¹ : D.H) : Pi D) * (h : Pi D) :=
    QuotientGroup.mk_mul _ _ _
  have h1 : ∀ ζ : Mu n Ω, (((c⁻¹ * h : D.H) : Pi D) * (c : Pi D)) • ζ = ζ := fun ζ => by
    simpa only [e1] using hchc ζ
  have h2 : ∀ ζ : Mu n Ω, (((c⁻¹ : D.H) : Pi D) * (h : Pi D)) • ζ = ζ := fun ζ => by
    simpa only [e2] using hch ζ
  have k1 := evalTriv_kummerMap_eq_one D n u c hc hcr
  have k2 := evalTriv_kummerMap_eq_one D n u c⁻¹ hci hcir
  calc ContH1.evalTriv ((c⁻¹ * h * c : D.H) : Pi D) hchc (kummerMap D n u)
      = ContH1.evalTriv (((c⁻¹ * h : D.H) : Pi D) * (c : Pi D)) h1 (kummerMap D n u) :=
        evalTriv_congr (kummerMap D n u) e1 hchc h1
    _ = ContH1.evalTriv ((c⁻¹ * h : D.H) : Pi D) hch (kummerMap D n u) *
          ContH1.evalTriv (c : Pi D) hc (kummerMap D n u) :=
        ContH1.evalTriv_mul hch hc h1 _
    _ = ContH1.evalTriv (((c⁻¹ : D.H) : Pi D) * (h : Pi D)) h2 (kummerMap D n u) * 1 :=
        congrArg₂ (· * ·) (evalTriv_congr (kummerMap D n u) e2 hch h2) k1
    _ = (ContH1.evalTriv ((c⁻¹ : D.H) : Pi D) hci (kummerMap D n u) *
          ContH1.evalTriv (h : Pi D) hh (kummerMap D n u)) * 1 :=
        congrArg (· * 1) (ContH1.evalTriv_mul hci hh h2 _)
    _ = ContH1.evalTriv (h : Pi D) hh (kummerMap D n u) := by
        exact (mul_one _).trans ((congrArg (· * ContH1.evalTriv (h : Pi D) hh (kummerMap D n u))
          k2).trans (one_mul _))

omit [IsSepClosed Ω] in
/-- An element of `H` fixing the `n`-th roots of unity of `Ω` acts trivially on `μ_n`. -/
theorem mk_smul_mu_eq_self (D : Pi1.Orbifold.GaloisData k t) (n : ℕ) [NeZero n] (h : D.H)
    (hfix : ∀ y : Ω, y ^ n = 1 → (h : Ω ≃ₐ[K₀ k t] Ω) y = y) (ζ : Mu n Ω) :
    (h : Pi D) • ζ = ζ := by
  apply Mu.ext
  apply Units.ext
  change toGalF D h ((Mu.val ζ : Ωˣ) : Ω) = _
  rw [toGalF_apply]
  exact hfix _ (by rw [← Units.val_pow_eq_pow_val, Mu.val_pow_n, Units.val_one])

end KummerConj

/-! ### The pulled-back class at two base points (chosen system) -/

section Move

open Anabelian Anabelian.Genuine CurvesJacobian Reconstruction.HemiGenuine

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)
  {V' : ValuationSubring (Ω E)} (hV' : V'.comap (algebraMap K (Ω E)) = O)

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

set_option maxHeartbeats 4000000 in
-- the chosen system and `ι` at concrete Tate-curve objects are slow to unify
/-- **The pulled-back theta class at two base points** (generic in the data of
`ThetaClassPull.lean`, chosen system; **proved**). Let `γ ∈ P` (base point `V`) and `γ' ∈ P'`
(base point `V'`) act trivially on `μ_n`, let `σ' ∈ H_X̲` lift the image of `γ'` in `Π_X̲` and
`ê ∈ H_X̲` be such that `ê⁻¹ σ' ê` lifts the image of `γ`. If the conjugates `φ σ' φ⁻¹`,
`φ ê φ⁻¹` lie in the level `L (n - 1)` of the chosen system (`ρ'`, `c`), `ρ'` acts trivially on
`μ_n`, and `c` fixes `μ_n` and the chosen `n`-th root of `η_{n-1}`, then the two pulled-back
classes take the same value at `γ` and at `γ'`. (WP-F2's `evalTriv_classOfIotaP_eq` at both base
points and `evalTriv_kummerMap_conj`.) -/
theorem evalTriv_thetaClassPull_conj (n : ℕ) [NeZero n]
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P)
    (P' : Subgroup (TempPi (galoisData E ℓ M false) O V' hV'))
    (h1' : ThetaYddCompat h2 h12 hs hO hgp hC hV' P')
    (γ : P) (hγ : ∀ z : Mu n (Ω E), γ • z = z) (γ' : P') (hγ' : ∀ z : Mu n (Ω E), γ' • z = z)
    (σ' ê : (galoisData E ℓ M false).H)
    (hσ' : (σ' : Pi (galoisData E ℓ M false)) =
      tempToPi (galoisData E ℓ M false) O V' hV' (γ' : TempPi (galoisData E ℓ M false) O V' hV'))
    (hσ : ((ê⁻¹ * σ' * ê : (galoisData E ℓ M false).H) : Pi (galoisData E ℓ M false)) =
      tempToPi (galoisData E ℓ M false) O V hV (γ : TempPi (galoisData E ℓ M false) O V hV))
    (ρ' c : (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
      (thetaSysL_open h2 h12 hs O hO (n - 1))).H)
    (hρ' : (ρ' : Ωq ≃ₐ[K₀ K τq] Ωq) =
      galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (σ' : Ω E ≃ₐ[K₀ K (xG E)] Ω E))
    (hc : (c : Ωq ≃ₐ[K₀ K τq] Ωq) =
      galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E))
    (hρμ : ∀ z : Mu n Ωq, (ρ' : Pi (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z)
    (hcμ : ∀ z : Mu n Ωq, (c : Pi (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z)
    (hcr : (c : Ωq ≃ₐ[K₀ K τq] Ωq) ((kummerRoot n (F (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) Ωq
        (thetaSysEta h2 h12 hs O hO (n - 1) : (F (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))))ˣ) :
          Ωqˣ) : Ωq) =
      kummerRoot n (F (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) Ωq
        (thetaSysEta h2 h12 hs O hO (n - 1) : (F (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))))ˣ)) :
    ContH1.evalTriv γ hγ (thetaClassPull h2 h12 hs hO hgp hC hV P h1 n) =
      ContH1.evalTriv γ' hγ' (thetaClassPull h2 h12 hs hO hgp hC hV' P' h1' n) := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  set cj := galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
  have hcρc : ((c⁻¹ * ρ' * c : (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))).H) :
        Ωq ≃ₐ[K₀ K τq] Ωq) = cj (ê⁻¹ * σ' * ê : (galoisData E ℓ M false).H) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hρ', hc, Subgroup.coe_mul,
      Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv]
  have hcρcμ : ∀ z : Mu n Ωq, ((c⁻¹ * ρ' * c : (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))).H) :
        Pi (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
          (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z := fun z => by
    have hci : ∀ z : Mu n Ωq, ((c⁻¹ : (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))).H) :
          Pi (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
            (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z := fun z => by
      conv_lhs => rw [← hcμ z]
      rw [← mul_smul, ← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one, one_smul]
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, mul_smul, mul_smul, hcμ, hρμ, hci]
  refine (evalTriv_classOfIotaP_eq hgp hC O hV (tateDataX O hO hs h12) (thetaSysEta h2 h12 hs O hO)
    (thetaSysC1 h2 h12 hs O hO _ _) P h1 n γ hγ (ê⁻¹ * σ' * ê) hσ (c⁻¹ * ρ' * c) hcρc
    hcρcμ).trans ?_
  refine Eq.trans ?_ (evalTriv_classOfIotaP_eq hgp hC O hV' (tateDataX O hO hs h12)
    (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO _ _) P' h1' n γ' hγ' σ' hσ' ρ' hρ'
    hρμ).symm
  exact congrArg (muMap hC n) (evalTriv_kummerMap_conj _ n _ c ρ' hcμ hcr hρμ hcρcμ)

set_option synthInstance.maxHeartbeats 200000 in
-- `DivisionMonoid (Pi DG)` is slow to find
omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **The image in `Π_X̲` of a Galois element of `D_{V'}` moved to `V` along `η`** is the class
of `ê⁻¹ τ ê`, for any lift `ê` of `transportPi η` (`tempToPi_conjEquiv_symm`,
`tempToPi_galoisToTempered`). -/
theorem tempToPi_moved (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V
      hV ≅ tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
    (ê : (galoisData E ℓ M false).H)
    (hê : (ê : Pi (galoisData E ℓ M false)) = transportPi (galoisData E ℓ M false) O V hV V' hV' ηF)
    (τ : decompositionGroup (galoisData E ℓ M false).R V') :
    tempToPi (galoisData E ℓ M false) O V hV
        ((PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ)) =
      ((ê⁻¹ * galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) * ê :
        (galoisData E ℓ M false).H) : Pi (galoisData E ℓ M false)) := by
  rw [tempToPi_conjEquiv_symm, tempToPi_galoisToTempered, ← hê, QuotientGroup.mk_mul,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv]

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **The moved Galois element acts trivially on `μ_n`** if `τ` and the lift `ê` of the
transport fix the `n`-th roots of unity of `Ω(E)`. -/
theorem moved_smul_mu (n : ℕ) [NeZero n]
    (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V
      hV ≅ tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
    (ê : (galoisData E ℓ M false).H)
    (hê : (ê : Pi (galoisData E ℓ M false)) = transportPi (galoisData E ℓ M false) O V hV V' hV' ηF)
    (hêμ : ∀ y : Ω E, y ^ n = 1 → (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) y = y)
    (τ : decompositionGroup (galoisData E ℓ M false).R V')
    (hτμ : ∀ y : Ω E, y ^ n = 1 → (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y)
    (z : Mu n (Ω E)) :
    (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) • z = z := by
  change tempToPi (galoisData E ℓ M false) O V hV
    ((PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ)) • z = z
  rw [tempToPi_moved hV hV' ηF ê hê τ]
  refine mk_smul_mu_eq_self _ n _ (fun y hy => ?_) z
  have h1 : (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)⁻¹ y = y := by
    conv_lhs => rw [← hêμ y hy]
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  change (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)⁻¹ ((galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) :
    Ω E ≃ₐ[K₀ K (xG E)] Ω E) ((ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) y)) = y
  rw [hêμ y hy, galoisToH_apply, hτμ y hy, h1]

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `φ ê φ⁻¹` fixes the `n`-th roots of unity of `K(Ē_q)^alg` if `ê` fixes those of `Ω(E)`. -/
lemma galConj_fix_roots (n : ℕ) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)
    (hêμ : ∀ y : Ω E, y ^ n = 1 → ê y = y) (y : Ωq) (hy : y ^ n = 1) :
    galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) ê y = y := by
  rw [galConjMul_apply]
  have : ((omegaEquiv hC).toRingEquiv.symm y) ^ n = 1 := by rw [← map_pow, hy, map_one]
  rw [hêμ _ this]
  exact (omegaEquiv hC).toRingEquiv.apply_symm_apply y

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- Galois elements of `D_{V'}` fixing the `n`-th roots of unity act trivially on `μ_n`. -/
lemma galoisToTempered_smul_mu (n : ℕ) [NeZero n]
    (τ : decompositionGroup (galoisData E ℓ M false).R V')
    (hτμ : ∀ y : Ω E, y ^ n = 1 → (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y)
    (z : Mu n (Ω E)) :
    galoisToTempered O (galoisData E ℓ M false).R (galoisData E ℓ M false).A hV' τ • z = z := by
  apply Mu.ext
  apply Units.ext
  rw [val_galoisToTempered_smul (O := O) (hV := hV') (galoisData E ℓ M false) n τ z]
  exact hτμ _ (by rw [← Units.val_pow_eq_pow_val, Mu.val_pow_n, Units.val_one])

set_option maxHeartbeats 4000000 in
-- the chosen system and `ι` at concrete Tate-curve objects are slow to unify
include h2 in
/-- **The theta class at a Galois element moved from `V'` to `V`** (generic in the data of
`ThetaClassPull.lean`, chosen system; **proved**). Let `η : F_V ≅ F_{V'}` be an isomorphism of
tempered fibre functors, `ê ∈ H_X̲` a lift of its étale transport (`transportPi η`) such that `ê`
fixes `μ_n(Ω(E))` and `φ ê φ⁻¹` fixes the level `L (n - 1)` of the chosen system and the chosen
`n`-th root of `η_{n-1}`. Let `τ ∈ D_{V'}` fix `μ_n` with `φ τ φ⁻¹` fixing `L 0` and `L (n - 1)`.
Then the pulled-back class at `V` (on any `P` containing the moved element and satisfying
`ThetaYddCompat`) takes at `η⁻¹ ∘ τ ∘ η` the value of `thetaClassFull` at `V'` at `τ`. -/
theorem evalTriv_thetaClassPull_moved (n : ℕ) [NeZero n]
    (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V
      hV ≅ tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
    (ê : (galoisData E ℓ M false).H)
    (hê : (ê : Pi (galoisData E ℓ M false)) = transportPi (galoisData E ℓ M false) O V hV V' hV' ηF)
    (hêμ : ∀ y : Ω E, y ^ n = 1 → (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) y = y)
    (hêL : ∀ x ∈ thetaSysL h2 h12 hs O hO (n - 1),
      galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) x = x)
    (hêr : galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)
        ((kummerRoot n (F (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) Ωq
        (thetaSysEta h2 h12 hs O hO (n - 1) : (F (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))))ˣ) :
          Ωqˣ) : Ωq) =
      kummerRoot n (F (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) Ωq
        (thetaSysEta h2 h12 hs O hO (n - 1) : (F (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))))ˣ))
    (τ : decompositionGroup (galoisData E ℓ M false).R V')
    (hτμ : ∀ y : Ω E, y ^ n = 1 → (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y)
    (hτ0 : ∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
      decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x)
    (hτn : ∀ x ∈ thetaSysL h2 h12 hs O hO (n - 1), ((conjIota hgp hC τ :
      decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P)
    (hP : (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) ∈ P) :
    ContH1.evalTriv ⟨_, hP⟩ (moved_smul_mu hV hV' n ηF ê hê hêμ τ hτμ)
        (thetaClassPull h2 h12 hs hO hgp hC hV P h1 n) =
      ContH1.evalTriv ⟨_, galoisToTempered_mem_piYddPre h2 h12 hs hO hgp hC hV' τ hτ0⟩
        (galoisToTempered_smul_mu hV' n τ hτμ)
        (thetaClassFull h2 h12 hs hO hgp hC hV' n) := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  set cj := galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
  set ρ' : (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
      (thetaSysL_open h2 h12 hs O hO (n - 1))).H :=
    galoisToH ((decompLevel (thetaSysL_open h2 h12 hs O hO) (n - 1) (conjIota hgp hC τ) hτn :
      decompositionGroup _ _) : Ωq ≃ₐ[_] Ωq)
  set c : (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
      (thetaSysL_open h2 h12 hs O hO (n - 1))).H :=
    ⟨cj (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E), (IntermediateField.mem_fixingSubgroup_iff _ _).2 hêL⟩
  have hρ' : (ρ' : Ωq ≃ₐ[K₀ K τq] Ωq) =
      cj (galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) : Ω E ≃ₐ[K₀ K (xG E)] Ω E) :=
    AlgEquiv.ext fun x => by
      change (omegaEquiv hC) ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E)
        ((omegaEquiv hC).symm x)) = _
      rw [galConjMul_apply]
      rfl
  have hρμ : ∀ z : Mu n Ωq, (ρ' : Pi (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z :=
    mk_smul_mu_eq_self _ n ρ' fun y hy => by
      rw [hρ']
      exact galConj_fix_roots hC n _ (fun y hy => by rw [galoisToH_apply]; exact hτμ y hy) y hy
  have hcμ : ∀ z : Mu n Ωq, (c : Pi (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z :=
    mk_smul_mu_eq_self _ n c fun y hy => galConj_fix_roots hC n _ hêμ y hy
  exact evalTriv_thetaClassPull_conj h2 h12 hs hO hgp hC hV hV' n P h1 _
    (thetaYddCompat_piYddPre h2 h12 hs hO hgp hC hV') ⟨_, hP⟩ _ _ _
    (galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E)) ê
    (tempToPi_galoisToTempered _ _ _ _ τ).symm (tempToPi_moved hV hV' ηF ê hê τ).symm ρ' c hρ'
    rfl hρμ hcμ hêr

/-- Elementary: `τβ/β` does not depend on the `n`-th root `β` of a fixed element if `τ` fixes the
`n`-th roots of unity. -/
lemma div_root_eq {F : Type*} [Field F] (f : F →+* F) (n : ℕ) (hfμ : ∀ y : F, y ^ n = 1 → f y = y)
    {β β₀ : F} (hβ0 : β ≠ 0) (hβ₀0 : β₀ ≠ 0) (h : β ^ n = β₀ ^ n) : f β / β = f β₀ / β₀ := by
  have hξ : (β / β₀) ^ n = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hβ₀0)]
  have hfξ := hfμ _ hξ
  rw [map_div₀] at hfξ
  have hfβ₀ : f β₀ ≠ 0 := (map_ne_zero f).2 hβ₀0
  field_simp at hfξ ⊢
  linear_combination hfξ

variable {i : Kˣ} (hi : i ^ 2 = -1)

set_option maxHeartbeats 4000000 in
-- as for `thetaClassFull_evalPoint`
include h2 hi in
/-- **The theta class at the evaluation points, moved to an arbitrary base point** (generic in the
data of `ThetaClassPull.lean`, chosen system; **proved**, no flagged hypothesis). For every label
`a`, level `j` and `u ∈ K^×` with `u^{2(j+1)} = s^a·i`, there is MR14's rational point `x` of the
level `L j` over `u` (`LiesOverEval`) such that: for every base point `V'` with `φ(V') ≤ x.A`,
every base point `V`, every isomorphism `η : F_V ≅ F_{V'}` of tempered fibre functors with a
lift `ê` of its étale transport as in `evalTriv_thetaClassPull_moved` (fixing `μ_{j+1}`, the level
`L j` and the chosen `(j+1)`-th root of `η_j`), every `τ ∈ D_{V'}` fixing `μ_{j+1}` whose
conjugate fixes `L 0`, `L j`, and every `P ∋ η⁻¹ τ η` with `ThetaYddCompat`, the theta class mod
`j + 1` at `V` takes at `η⁻¹ τ η` the value `τβ/β`, for every `(j+1)`-th root `β` of
`s^{−a²}·Θ̈(i)`. -/
theorem thetaClassPull_moved_evalPoint (a : ℤ) (j : ℕ) (u : Kˣ)
    (hu : u ^ (2 * (j + 1)) = evalPoint s i a) :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∃ (x : RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
        (thetaSysL_open h2 h12 hs O hO j))),
      LiesOverEval h2 h12 hs hO hi a j u hu x ∧
      ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      valX hC (V := V') ≤ x.A →
      ∀ (V : ValuationSubring (Ω E)) (hV : V.comap (algebraMap K (Ω E)) = O)
        (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V
          hV ≅ tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
        (ê : (galoisData E ℓ M false).H)
        (hê : (ê : Pi (galoisData E ℓ M false)) =
          transportPi (galoisData E ℓ M false) O V hV V' hV' ηF)
        (hêμ : ∀ y : Ω E, y ^ (j + 1) = 1 → (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) y = y)
        (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO j,
          galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) x =
            x)
        (_ : galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
            (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)
            ((kummerRoot (j + 1) (F (fieldData (transcendental_tau t.tateCurve)
            (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j))) Ωq
            (thetaSysEta h2 h12 hs O hO j : (F (fieldData (transcendental_tau t.tateCurve)
              (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j)))ˣ) : Ωqˣ) : Ωq) =
          kummerRoot (j + 1) (F (fieldData (transcendental_tau t.tateCurve)
            (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j))) Ωq
            (thetaSysEta h2 h12 hs O hO j : (F (fieldData (transcendental_tau t.tateCurve)
              (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j)))ˣ))
        (τ : decompositionGroup (galoisData E ℓ M false).R V')
        (hτμ : ∀ y : Ω E, y ^ (j + 1) = 1 →
          (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y)
        (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x)
        (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO j, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x)
        (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
        (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P)
        (hP : (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) ∈ P)
        (β : Ω E), β ^ (j + 1) = algebraMap K (Ω E) ((s : K) ^ (-a ^ 2) * etaleTheta t i) →
        β ≠ 0 →
        ((Mu.val (ContH1.evalTriv ⟨_, hP⟩ (moved_smul_mu hV hV' (j + 1) ηF ê hê hêμ τ hτμ)
          (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) =
          (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) β / β := by
  obtain ⟨x, hx, -, H⟩ := thetaClassFull_evalPoint h2 h12 hs hO hi hgp hC a j u hu
  refine ⟨x, hx, fun V' hV' hle V hV ηF ê hê hêμ hêL hêr τ hτμ hτ0 hτj P h1 hP β hβ hβ0 => ?_⟩
  rw [evalTriv_thetaClassPull_moved h2 h12 hs hO hgp hC hV hV' (j + 1) ηF ê hê hêμ hêL hêr τ hτμ
    hτ0 hτj P h1 hP]
  obtain ⟨c, hc⟩ := ContH1.mk_surjective (thetaClassFull h2 h12 hs hO hgp hC hV' (j + 1))
  obtain ⟨β₀, ζ, hβ₀, hβ₀0, hζ, hζ0, Hc⟩ := H V' hV' hle (j + 1) (dvd_mul_left (j + 1) 2) c hc
  rw [← hc, ContH1.evalTriv_mk, Hc τ hτ0 hτj, hτμ ζ hζ, div_self hζ0, mul_one]
  exact (div_root_eq (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E).toRingEquiv.toRingHom (j + 1)
    hτμ hβ₀0 hβ0 (hβ₀.trans hβ.symm))

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- Elementary: for automorphisms `e`, `τ` of a field fixing `b` and the `n`-th roots of unity,
`e⁻¹ τ e` and `τ` have the same Kummer value at an `n`-th root `β` of `b`. -/
lemma conj_root_div {F : Type*} [Field F] (e τ : F ≃+* F) (n : ℕ) {b β : F} (hβ : β ^ n = b)
    (hβ0 : β ≠ 0) (heb : e b = b) (hτb : τ b = b) (heμ : ∀ y : F, y ^ n = 1 → e y = y)
    (hτμ : ∀ y : F, y ^ n = 1 → τ y = y) : e.symm (τ (e β)) / β = τ β / β := by
  have heβ0 : e β ≠ 0 := (map_ne_zero_iff _ e.injective).2 hβ0
  have hb0 : b ≠ 0 := hβ ▸ pow_ne_zero _ hβ0
  have hξ : (τ β / β) ^ n = 1 := by
    rw [div_pow, ← map_pow, hβ, hτb, div_self hb0]
  have h1 : τ (e β) / e β = τ β / β :=
    div_root_eq τ.toRingHom n hτμ heβ0 hβ0 (by rw [← map_pow, hβ, heb])
  have h2 : τ (e β) = τ β / β * e β := by rw [← h1, div_mul_cancel₀ _ heβ0]
  have hξe : e.symm (τ β / β) = τ β / β := by
    conv_lhs => rw [← heμ _ hξ]
    exact e.symm_apply_apply _
  rw [h2, map_mul, hξe, e.symm_apply_apply, mul_div_assoc, div_self hβ0, mul_one]

/-- **`γ` is a Galois element at a base point over `x`, moved to `V`** (a definition; a statement
about `γ`, no property asserted): there are a base point `V'` with `φ(V') ≤ x.A`, an isomorphism
`η : F_V ≅ F_{V'}` of tempered fibre functors with a lift `ê ∈ H_X̲` of its étale transport such
that `ê` fixes `μ_{j+1}(Ω(E))` and `φ ê φ⁻¹` fixes the level `L j` and the chosen `(j+1)`-th
root of `η_j`, and `τ ∈ D_{V'}` fixing `μ_{j+1}` whose conjugate fixes `L 0` and `L j`, with
`γ = η⁻¹ ∘ τ ∘ η`. The conditions on `ê` say that the change of base point is trivial at the
finite level `(L j, μ_{j+1}, η_j^{1/(j+1)})`; the conditions on `τ` cut out an open subgroup. -/
def MovedEvalAt (j : ℕ)
    (x : haveI := thetaSysL_fact h2 h12 hs O hO
      haveI := thetaSysL_etale h2 h12 hs O hO
      RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
        (thetaSysL_open h2 h12 hs O hO j)))
    (γ : TempPi (galoisData E ℓ M false) O V hV) : Prop :=
  ∃ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O)
    (_ : valX hC (V := V') ≤ x.A)
    (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V
      hV ≅ tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
    (ê : (galoisData E ℓ M false).H)
    (_ : (ê : Pi (galoisData E ℓ M false)) =
      transportPi (galoisData E ℓ M false) O V hV V' hV' ηF)
    (_ : ∀ y : Ω E, y ^ (j + 1) = 1 → (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) y = y)
    (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO j,
      galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) x = x)
    (_ : galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
        (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)
        ((kummerRoot (j + 1) (F (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j))) Ωq
        (thetaSysEta h2 h12 hs O hO j : (F (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j)))ˣ) : Ωqˣ) : Ωq) =
      kummerRoot (j + 1) (F (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j))) Ωq
        (thetaSysEta h2 h12 hs O hO j : (F (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j)))ˣ))
    (τ : decompositionGroup (galoisData E ℓ M false).R V')
    (_ : ∀ y : Ω E, y ^ (j + 1) = 1 → (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y)
    (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
      decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x)
    (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO j, ((conjIota hgp hC τ :
      decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x),
    γ = (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ)

/-- A moved evaluation element acts trivially on `μ_{j+1}` (`moved_smul_mu`). -/
theorem MovedEvalAt.smul_mu {j : ℕ} {x} {γ : TempPi (galoisData E ℓ M false) O V hV}
    (hγ : MovedEvalAt h2 h12 hs hO hgp hC hV j x γ) (z : Mu (j + 1) (Ω E)) : γ • z = z := by
  obtain ⟨V', hV', -, ηF, ê, hê, hêμ, -, -, τ, hτμ, -, -, rfl⟩ := hγ
  exact moved_smul_mu hV hV' (j + 1) ηF ê hê hêμ τ hτμ z

set_option maxHeartbeats 4000000 in
-- as for `thetaClassFull_evalPoint`
include h2 hi in
/-- **The theta class at moved evaluation elements is the Kummer character of the theta value**
(generic in the data of `ThetaClassPull.lean`, chosen system; **proved**, no flagged hypothesis).
For every label `a`, level `j` and `u ∈ K^×` with `u^{2(j+1)} = s^a·i` there is MR14's rational
point `x` of the level `L j` over `u` such that, at every base point `V`, for every `γ` with
`MovedEvalAt … x γ` and every `P ∋ γ` with `ThetaYddCompat`, the value of the theta class
mod `j + 1` at `γ` is `σ(β)/β`, `σ = augT γ ∈ G_K = Gal(k̄/K)` the image of `γ`, for every
`(j+1)`-th root `β ∈ k̄` of `s^{−a²}·Θ̈(i)`. So the value depends on `γ` only through its image in
`G_K`. (`thetaClassPull_moved_evalPoint` and `conj_root_div`.) -/
theorem thetaClassPull_movedEval (a : ℤ) (j : ℕ) (u : Kˣ)
    (hu : u ^ (2 * (j + 1)) = evalPoint s i a) :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∃ (x : RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
        (thetaSysL_open h2 h12 hs O hO j))),
      LiesOverEval h2 h12 hs hO hi a j u hu x ∧
      ∀ (V : ValuationSubring (Ω E)) (hV : V.comap (algebraMap K (Ω E)) = O)
        (γ : TempPi (galoisData E ℓ M false) O V hV)
        (hγ : MovedEvalAt h2 h12 hs hO hgp hC hV j x γ)
        (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
        (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (hP : γ ∈ P)
        (β : kbar K (Ω E)),
        (β : Ω E) ^ (j + 1) = algebraMap K (Ω E) ((s : K) ^ (-a ^ 2) * etaleTheta t i) →
        (β : Ω E) ≠ 0 →
        ((Mu.val (ContH1.evalTriv (⟨γ, hP⟩ : P) (MovedEvalAt.smul_mu h2 h12 hs hO hgp hC hV hγ)
          (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) =
          ((augT (galoisData E ℓ M false) O V hV γ β : kbar K (Ω E)) : Ω E) / β := by
  obtain ⟨x, hx, H⟩ := thetaClassPull_moved_evalPoint h2 h12 hs hO hgp hC hi a j u hu
  refine ⟨x, hx, fun V hV γ hγ P h1 hP β hβ hβ0 => ?_⟩
  obtain ⟨V', hV', hle, ηF, ê, hê, hêμ, hêL, hêr, τ, hτμ, hτ0, hτj, rfl⟩ := hγ
  refine (H V' hV' hle V hV ηF ê hê hêμ hêL hêr τ hτμ hτ0 hτj P h1 hP β hβ hβ0).trans ?_
  have haug : augT (galoisData E ℓ M false) O V hV
      ((PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ)) =
      hToGk (galoisData E ℓ M false)
        (ê⁻¹ * galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) * ê) := by
    rw [augT, MonoidHom.comp_apply, tempToPi_moved hV hV' ηF ê hê τ, piToGk_mk]
  rw [haug]
  refine Eq.trans ?_ (congrArg (· / (β : Ω E)) (algebraMap_hToGk_apply
    (galoisData E ℓ M false) (ê⁻¹ * galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) * ê)
    β).symm)
  set b := algebraMap K (Ω E) ((s : K) ^ (-a ^ 2) * etaleTheta t i)
  have heb : (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) b = b :=
    ((ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E).restrictScalars K).commutes _
  have hτb : (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) b = b :=
    ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E).restrictScalars K).commutes _
  exact (conj_root_div (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E).toRingEquiv
    (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E).toRingEquiv (j + 1) hβ hβ0 heb hτb hêμ
    hτμ).symm

set_option maxHeartbeats 4000000 in
-- as for `thetaClassPull_movedEval`
include h2 hi in
/-- **Label `a` against label `0`: the Gaussian factor from the theta class** (generic in the
data of `ThetaClassPull.lean`, chosen system; **proved**, no flagged hypothesis). For the labels
`a` and `0` at the same level `j` (`u^{2(j+1)} = s^a·i`, `u₀^{2(j+1)} = i`), there are MR14's
rational points `x` over `u` and `x₀` over `u₀` such that at every base point `V`, for moved
evaluation elements `γ` (over `x`) and `γ₀` (over `x₀`) in a common `P` with `ThetaYddCompat`
and **with the same image `σ` in `G_K`**, the values of the theta class mod `j + 1` satisfy
`θ(γ) = σ(β)/β · θ(γ₀)` for every `(j+1)`-th root `β ∈ k̄` of `s^{−a²}`: the label-`0` value
`Θ̈(i)` is divided out. (`thetaClassPull_movedEval` at both labels.) -/
theorem thetaClassPull_movedEval_div (a : ℤ) (j : ℕ) (u u₀ : Kˣ)
    (hu : u ^ (2 * (j + 1)) = evalPoint s i a) (hu₀ : u₀ ^ (2 * (j + 1)) = evalPoint s i 0) :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∃ (x x₀ : RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
        (thetaSysL_open h2 h12 hs O hO j))),
      LiesOverEval h2 h12 hs hO hi a j u hu x ∧ LiesOverEval h2 h12 hs hO hi 0 j u₀ hu₀ x₀ ∧
      ∀ (V : ValuationSubring (Ω E)) (hV : V.comap (algebraMap K (Ω E)) = O)
        (γ γ₀ : TempPi (galoisData E ℓ M false) O V hV)
        (hγ : MovedEvalAt h2 h12 hs hO hgp hC hV j x γ)
        (hγ₀ : MovedEvalAt h2 h12 hs hO hgp hC hV j x₀ γ₀)
        (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
        (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (hP : γ ∈ P) (hP₀ : γ₀ ∈ P),
        augT (galoisData E ℓ M false) O V hV γ = augT (galoisData E ℓ M false) O V hV γ₀ →
        ∀ β : kbar K (Ω E), (β : Ω E) ^ (j + 1) = algebraMap K (Ω E) ((s : K) ^ (-a ^ 2)) →
        (β : Ω E) ≠ 0 →
        ((Mu.val (ContH1.evalTriv (⟨γ, hP⟩ : P) (MovedEvalAt.smul_mu h2 h12 hs hO hgp hC hV hγ)
          (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) =
          ((augT (galoisData E ℓ M false) O V hV γ β : kbar K (Ω E)) : Ω E) / β *
          ((Mu.val (ContH1.evalTriv (⟨γ₀, hP₀⟩ : P) (MovedEvalAt.smul_mu h2 h12 hs hO hgp hC hV hγ₀)
            (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) := by
  obtain ⟨x, hx, H⟩ := thetaClassPull_movedEval h2 h12 hs hO hgp hC hi a j u hu
  obtain ⟨x₀, hx₀, H₀⟩ := thetaClassPull_movedEval h2 h12 hs hO hgp hC hi 0 j u₀ hu₀
  refine ⟨x, x₀, hx, hx₀, fun V hV γ γ₀ hγ hγ₀ P h1 hP hP₀ hσ β hβ hβ0 => ?_⟩
  have hθ0 : etaleTheta t i ≠ 0 := by
    have h := etaleTheta_evalPoint_ne_zero (t := t) (by norm_num) hs hi 0
    simpa [evalPoint] using h
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (kbar K (Ω E)) (etaleTheta t i)) (Nat.succ_pos j)
  have hβ₀' : (β₀ : Ω E) ^ (j + 1) = algebraMap K (Ω E) ((s : K) ^ (-(0 : ℤ) ^ 2) *
      etaleTheta t i) := by
    rw [show (-(0 : ℤ) ^ 2) = 0 by norm_num, zpow_zero, one_mul, ← IntermediateField.coe_pow,
      hβ₀]
    rfl
  have hβ₀0 : (β₀ : Ω E) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero j), eq_comm, map_eq_zero_iff _
      (algebraMap K (Ω E)).injective] at hβ₀'
    rw [show (-(0 : ℤ) ^ 2) = 0 by norm_num, zpow_zero, one_mul] at hβ₀'
    exact hθ0 hβ₀'
  have hββ₀ : ((β * β₀ : kbar K (Ω E)) : Ω E) ^ (j + 1) =
      algebraMap K (Ω E) ((s : K) ^ (-a ^ 2) * etaleTheta t i) := by
    rw [IntermediateField.coe_mul, mul_pow, hβ, map_mul, hβ₀', show (-(0 : ℤ) ^ 2) = 0 by
      norm_num, zpow_zero, one_mul]
  have hββ₀0 : ((β * β₀ : kbar K (Ω E)) : Ω E) ≠ 0 := by
    rw [IntermediateField.coe_mul]
    exact mul_ne_zero hβ0 hβ₀0
  rw [H V hV γ hγ P h1 hP (β * β₀) hββ₀ hββ₀0, H₀ V hV γ₀ hγ₀ P h1 hP₀ β₀ hβ₀' hβ₀0, ← hσ,
    map_mul, IntermediateField.coe_mul, IntermediateField.coe_mul]
  field_simp

include hi in
/-- **"The theta class divides label `a` by label `0` to the Kummer character of `g`"**
(generic form of `MonoTheta.ThetaGaussRatio`, which documents it), at a fixed base point `V` and
subgroup `P` (`ThetaYddCompat`). A definition (a statement); no property is asserted here. -/
def ThetaGaussRatioG (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (a : ℤ) (j : ℕ) (u u₀ : Kˣ)
    (hu : u ^ (2 * (j + 1)) = evalPoint s i a) (hu₀ : u₀ ^ (2 * (j + 1)) = evalPoint s i 0)
    (g : K) : Prop :=
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  ∃ (x x₀ : RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
      (thetaSysL_open h2 h12 hs O hO j))),
    LiesOverEval h2 h12 hs hO hi a j u hu x ∧ LiesOverEval h2 h12 hs hO hi 0 j u₀ hu₀ x₀ ∧
    ∀ (γ γ₀ : TempPi (galoisData E ℓ M false) O V hV)
      (hγ : MovedEvalAt h2 h12 hs hO hgp hC hV j x γ)
      (hγ₀ : MovedEvalAt h2 h12 hs hO hgp hC hV j x₀ γ₀) (hP : γ ∈ P) (hP₀ : γ₀ ∈ P),
      augT (galoisData E ℓ M false) O V hV γ = augT (galoisData E ℓ M false) O V hV γ₀ →
      ∀ β : kbar K (Ω E), (β : Ω E) ^ (j + 1) = algebraMap K (Ω E) g → (β : Ω E) ≠ 0 →
      ((Mu.val (ContH1.evalTriv (⟨γ, hP⟩ : P) (MovedEvalAt.smul_mu h2 h12 hs hO hgp hC hV hγ)
        (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) =
        ((augT (galoisData E ℓ M false) O V hV γ β : kbar K (Ω E)) : Ω E) / β *
        ((Mu.val (ContH1.evalTriv (⟨γ₀, hP₀⟩ : P) (MovedEvalAt.smul_mu h2 h12 hs hO hgp hC hV hγ₀)
          (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E)

include hi in
/-- **`ThetaGaussRatioG` holds for `g = s^{−a²}`** (proved; `thetaClassPull_movedEval_div`). -/
theorem thetaGaussRatioG_holds (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (a : ℤ) (j : ℕ) (u u₀ : Kˣ)
    (hu : u ^ (2 * (j + 1)) = evalPoint s i a) (hu₀ : u₀ ^ (2 * (j + 1)) = evalPoint s i 0)
    (g : K) (hg : (s : K) ^ (-a ^ 2) = g) :
    ThetaGaussRatioG h2 h12 hs hO hgp hC hV hi P h1 a j u u₀ hu hu₀ g := by
  obtain ⟨x, x₀, hx, hx₀, H⟩ := thetaClassPull_movedEval_div h2 h12 hs hO hgp hC hi a j u u₀ hu hu₀
  exact ⟨x, x₀, hx, hx₀, fun γ γ₀ hγ hγ₀ hP hP₀ hσ β hβ hβ0 =>
    H V hV γ γ₀ hγ hγ₀ P h1 hP hP₀ hσ β (hg ▸ hβ) hβ0⟩

end Move

/-! ### Moved Galois elements and the characters `χ`, `ε` (generic) -/

section Chars

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (DG : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω]
  (O : ValuationSubring k)
  {V : ValuationSubring Ω} (hV : V.comap (algebraMap k Ω) = O)
  {V' : ValuationSubring Ω} (hV' : V'.comap (algebraMap k Ω) = O)
  (ηF : tempFibre O DG.R DG.A V hV ≅ tempFibre O DG.R DG.A V' hV')

set_option synthInstance.maxHeartbeats 200000 in
-- `DivisionMonoid (Pi DG)` is slow to find
/-- **A Galois element of `D_{V'}` moved to `V` along `η` lies in the kernel of the graph
character `χ` of every Tate model and of the sign character `ε` of `√(γ²)` if it fixes `γ`**
(generic; proved; no hypothesis on `η`): `χ` is invariant under the change of base point
(`character_conjEquiv_symm`) and kills Galois elements (`character_galoisToTempered`); `ε`
factors through `Π_U` with abelian target, so the conjugation by the étale transport cancels,
and on Galois elements it is the action on `γ`. The conclusion is stated as membership in the
kernel of `(χ, ε)`. -/
theorem moved_mem_ker_sign [Subsingleton DG.A] (T : TateObject.Data O DG.R) {γ : Ω}
    (hγ0 : γ ≠ 0) (hfix : ∀ σ ∈ DG.H, (σ : Ω ≃ₐ[K₀ k t] Ω) (γ ^ 2) = γ ^ 2)
    (hS : ∀ σ ∈ DG.S, σ γ = γ) (τ : decompositionGroup DG.R V')
    (hτγ : (τ : Ω ≃ₐ[DG.R] Ω) γ = γ) :
    (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O DG.R DG.A hV' τ) ∈
      ((TateObject.character (A := DG.A) T V hV).prod
        (Iut.Anabelian.TateChar.tempSign DG hγ0 hfix O V hV hS)).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.mk_eq_one]
  refine ⟨?_, ?_⟩
  · rw [character_conjEquiv_symm]
    exact character_galoisToTempered hV' T τ
  · rw [Iut.Anabelian.TateChar.tempSign, MonoidHom.comp_apply, tempToPi_conjEquiv_symm, map_mul,
      map_mul, map_inv, mul_comm, mul_inv_cancel_left, ← MonoidHom.comp_apply,
      ← Iut.Anabelian.TateChar.tempSign, Iut.Anabelian.TateChar.tempSign_galoisToTempered,
      if_pos hτγ]

end Chars

/-! ### At the genuine `Π_v` -/

section Genuine

open NumberField Anabelian Anabelian.Genuine Iut.Multiradial.PrimeStrip
open Iut.Multiradial.PsiLGP Iut.Multiradial.PsiLGPTheta

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}
variable (hv : v ∈ D.VBad) {i : (Kv D v)ˣ} (hi : i ^ 2 = -1)

include hi in
/-- **"At `Π_v`, the theta class divides label `j + 1` by label `0` to the Gaussian factor"**:
`ThetaGaussRatioG` at the data of `D` (`X̲_v`, its Tate structure, `s_v`, `O_v`), the base point
`Vv D v` of `Π_v`, `P = Π^tp_Ÿ̲ = piYddTemp hv` (so the class is `thetaClassV hv (m+1) h`, by
definition of `thetaClassV`), the label `j + 1`, the level `m`, and
`g = (svSign^{j+1} · (q_v^{(j+1)²})^ℓ)^{−1}` (`gaussUnit v j = q_v^{(j+1)²}`, so
`κ(g) = (κ(±1)^{j+1}·gaussEt_j^ℓ)^{−1}`). Spelled out: there are MR14's rational points `x` over
`u` (label `j + 1`) and `x₀` over `u₀` (label `0`) such that for all `γ, γ₀ ∈ Π^tp_Ÿ̲ ⊆ Π_v`
which are Galois elements at base points over `x`, `x₀` moved to `Vv` along adapted changes of
base point (`MovedEvalAt`) and **have the same image `σ ∈ G_{K_v} = Gal(k̄/K_v)`**,
`θ(γ) = σ(β)/β · θ(γ₀)` for every `(m+1)`-th root `β ∈ k̄` of `g`. **A definition (a
statement).** -/
abbrev ThetaGaussRatio (h : ThetaYddCompatV hv) (j : Fin (Iut.Wall.nC D)) (m : ℕ)
    (u u₀ : (Kv D v)ˣ) (hu : u ^ (2 * (m + 1)) = evalPoint (sv hv) i ((j.1 + 1 : ℕ) : ℤ))
    (hu₀ : u₀ ^ (2 * (m + 1)) = evalPoint (sv hv) i 0) : Prop :=
  ThetaGaussRatioG (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff hgp_Xv_le
    (tateS hv).hC (Vv_comap D v) hi (piYddTemp hv) h ((j.1 + 1 : ℕ) : ℤ) m u u₀ hu hu₀
    (((svSign hv ^ (j.1 + 1) * gaussUnit v j ^ D.ℓ)⁻¹ : (Kv D v)ˣ) : Kv D v)

include hi in
/-- **The Gaussian factor `(svSign^{j+1}·(q_v^{(j+1)²})^ℓ)^{−1}` from the theta class of `Π_v`**
(proved; takes the flagged `ThetaYddCompatV hv` only because `thetaClassV` needs it):
`ThetaGaussRatio` holds. From `thetaGaussRatioG_holds` and `PsiLGPTheta.sv_zpow_neg_sq`. -/
theorem thetaGaussRatio_holds (h : ThetaYddCompatV hv) (j : Fin (Iut.Wall.nC D)) (m : ℕ)
    (u u₀ : (Kv D v)ˣ) (hu : u ^ (2 * (m + 1)) = evalPoint (sv hv) i ((j.1 + 1 : ℕ) : ℤ))
    (hu₀ : u₀ ^ (2 * (m + 1)) = evalPoint (sv hv) i 0) :
    ThetaGaussRatio hv hi h j m u u₀ hu hu₀ :=
  thetaGaussRatioG_holds (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    hgp_Xv_le (tateS hv).hC (Vv_comap D v) hi (piYddTemp hv) h ((j.1 + 1 : ℕ) : ℤ) m u u₀ hu hu₀
    _ (by rw [← Units.val_zpow_eq_zpow_val, sv_zpow_neg_sq])

/-- **A Galois element of `D_{V'}` fixing `√(x − e)`, moved to the base point `Vv` of `Π_v`
along any change of base point, lies in `Π^tp_Ÿ̲ = Ker(χ_v, ε_v)`** (proved; no hypothesis on
`η`; `moved_mem_ker_sign` at the data of `D`). -/
theorem moved_mem_piYddTemp (V' : ValuationSubring (OmV D v))
    (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v))
    (ηF : tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Vv D v)
      (Vv_comap D v) ≅ tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A V'
        hV')
    (τ : decompositionGroup (DGv D v).R V')
    (hτγ : (τ : OmV D v ≃ₐ[(DGv D v).R] OmV D v) (gammaV hv) = gammaV hv) :
    (PrimeStrip.FibreIso.conjEquiv ηF).symm
      (galoisToTempered (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A hV' τ) ∈
        piYddTemp hv :=
  haveI : Subsingleton (DGv D v).A := Iut.EtaleTheta.subsingleton_A_of_le _ (DGv_HL D v).ge
  (moved_mem_ker_sign (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv_comap D v) hV' ηF
    (tateDataV hv) (gammaV_ne_zero hv) (gammaV_sq_fix hv) (gammaV_fix_S hv) τ hτγ)

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes (see
-- `Iut/Util/SkipPremiseIndex.lean`)
skip_premise_index
