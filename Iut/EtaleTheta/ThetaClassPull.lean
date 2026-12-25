/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaClassTransport
import Iut.EtaleTheta.ThetaKerTheta

/-!
# MR14's theta system, chosen, and its class on a subgroup of `Π^tp_X̲` (WP-B0c)

Setting (generic): a complete nonarchimedean field `K` of characteristic `0` with `‖2‖ = 1`,
a Tate parameter `t` with `s² = q`, the closed unit ball `O`, an elliptic curve `E/K` with a
change of variables `C • E = E_q`, and a model curve `X̲ = (E, ℓ, M, false)` over `X = E ∖ {O}`
(`hgp`).

* `thetaSys`: **one** theta system `(L, η)` of MR14 for `E_q ∖ {O}`, chosen (`Classical.choose`)
  from `exists_thetaClassTemp_thetaKernel` (its levels `L j`, units `η j`, the proof `hC1` of C1
  at every base point, and the facts of that existential: transitions, compatibility, and
  [EtTh] Prop 1.3 in the form "`classAt η j n` vanishes on `Π^tp_Ÿ ∩ Kθ`", `thetaSys_kerTheta`).
  This is a *choice*: MR14 does not single out a system; the class mod `N` does not depend on
  it by [EtTh] Thm 1.6-type rigidity, which is not proved here.
* `ThetaYddCompat hgp hC hO hs h12 hV P`: the **compatibility** `ι(P) ⊆ Π^tp_Ÿ`
  (`ι = iota`: `Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}` of `ThetaClassTransport.lean`, `Π^tp_Ÿ = piYddotX`
  of the chosen system and MR14's Tate data `tateDataX`). A statement about constructed objects
  (no class in it); not proved here, see its docstring.
* **`thetaClassPull`**: MR14's étale theta class mod `N` of the chosen system on `Π^tp_Ÿ`,
  pulled back to `P` along `ι|_P` and `μ_N(K(Ē_q)^alg) ≅ μ_N(Ω(E))` (`classOfIotaP`), under
  `ThetaYddCompat`. Depends on the data only through `E`, `ℓ`, `M`, `C`, `t`, `s`, `O`, `V`, `P`
  and the chosen system.
-/

universe u

open WeierstrassCurve AffOrbicurve Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.Kummer KummerTheory KummerTheory.Curve TateCurvesTheta

noncomputable section

namespace Iut.EtaleTheta.CoordChange

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp

/-! ### The chosen theta system -/

section System

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) (O : ValuationSubring K) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)

include h2 in
/-- The existential the system is chosen from (`exists_thetaClassTemp_thetaKernel`). -/
theorem thetaSys_exists := exists_thetaClassTemp_thetaKernel h2 h12 hs O hO

/-- The levels `L j` of the chosen theta system. -/
def thetaSysL := (thetaSys_exists h2 h12 hs O hO).choose

/-- The levels are open. -/
lemma thetaSysL_open := (thetaSys_exists h2 h12 hs O hO).choose_spec.choose

/-- `L_X ≤ L j`. -/
lemma thetaSysL_fact := (thetaSys_exists h2 h12 hs O hO).choose_spec.choose_spec.choose

/-- The levels are étale over `R_X`. -/
lemma thetaSysL_etale :=
  (thetaSys_exists h2 h12 hs O hO).choose_spec.choose_spec.choose_spec.choose

/-- The units `η j` of the chosen theta system. -/
def thetaSysEta :=
  (thetaSys_exists h2 h12 hs O hO).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- C1 for the chosen system at every base point (proved: `levelsDominated_tate`). -/
lemma thetaSysC1 :=
  (thetaSys_exists h2 h12 hs O hO).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- The facts of `exists_thetaClassTemp_thetaKernel` for the chosen system: transitions,
compatibility, and the vanishing of `classAt η j n` on `Π^tp_Ÿ ∩ Kθ` ([EtTh] Prop 1.3). -/
lemma thetaSys_spec :=
  (thetaSys_exists h2 h12 hs O hO).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

end System

/-! ### The class on `P ⊆ Π^tp_X̲` -/

section Pull

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **`ι(P) ⊆ Π^tp_Ÿ`** for the chosen theta system: the image of `P ⊆ Π^tp_X̲` under
`ι : Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}` lies in MR14's `Π^tp_Ÿ = Π^tp_Y ∩ Π^tp_{L 0}` (graph character
of `tateDataX`, level `L 0`). For `P = Ker(χ, ε)` with `χ` the graph character of the Tate data
of `X̲` in the coordinates of `C` and `ε` the character of `√(x − e)` this is expected true
(naturality of tfg's graph character along the cover and along `tempPiXEquiv`, and
`Π^tp_{L 0} ⊇ Ker ε` on `Π^tp_Y`), but **not proved** (flagged; not a published theorem, an
identification of two constructions of the same subgroup). -/
def ThetaYddCompat (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) : Prop :=
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  ∀ γ ∈ P, iota hgp hC O hV γ ∈
    piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)
      (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO)

/-- **MR14's étale theta class mod `N` (chosen system), pulled back to `P ⊆ Π^tp_X̲`** along `ι`
and `μ_N(K(Ē_q)^alg) ≅ μ_N(Ω(E))`, under `ThetaYddCompat` (the action compatibility is
`muMap_iota_smul`, proved). A construction (`classOfIotaP` at the chosen system); no property of
the class is asserted here. -/
def thetaClassPull (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (N : ℕ) [NeZero N] :
    ContH1 P (Mu N (Ω E)) :=
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  classOfIotaP hgp hC O hV (tateDataX O hO hs h12) (thetaSysEta h2 h12 hs O hO)
    (thetaSysC1 h2 h12 hs O hO _ _) P h1 N

end Pull

end Iut.EtaleTheta.CoordChange
