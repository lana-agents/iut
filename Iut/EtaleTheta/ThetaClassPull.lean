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
  at every base point, and [EtTh] Prop 1.3 in the form "`classAt η j n` vanishes on
  `Π^tp_Ÿ ∩ Kθ`", `thetaSys_kerTheta`; the other facts of the existential are not exposed).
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

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section


namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp

/-! ### The chosen theta system -/

section System

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) (O : ValuationSubring K) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

/-- The levels `L j` of the chosen theta system (from `exists_thetaClassTemp_thetaKernel`). -/
def thetaSysL : ℕ → IntermediateField (K₀ K τq) Ωq :=
  (exists_thetaClassTemp_thetaKernel h2 h12 hs O hO).choose

/-- The levels are open. -/
theorem thetaSysL_open :
    ∀ j, IsOpen ((thetaSysL h2 h12 hs O hO j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq)) :=
  (exists_thetaClassTemp_thetaKernel h2 h12 hs O hO).choose_spec.choose

/-- `L_X ≤ L j`. -/
theorem thetaSysL_fact : ∀ j, Fact ((hemiData t.tateCurve).L ≤ thetaSysL h2 h12 hs O hO j) :=
  (exists_thetaClassTemp_thetaKernel h2 h12 hs O hO).choose_spec.choose_spec.choose

/-- The levels are étale over `R_X`. -/
theorem thetaSysL_etale :
    haveI := thetaSysL_fact h2 h12 hs O hO
    ∀ j, Algebra.Etale (DX t).R (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j)).R :=
  (exists_thetaClassTemp_thetaKernel h2 h12 hs O hO).choose_spec.choose_spec.choose_spec.choose

/-- The units `η j` of the chosen theta system. -/
def thetaSysEta :
    ∀ j, units (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
      (thetaSysL_open h2 h12 hs O hO j)) :=
  (exists_thetaClassTemp_thetaKernel h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose

/-- C1 for the chosen system at every base point (proved in MR14: `levelsDominated_tate`). -/
theorem thetaSysC1 :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O),
      LevelsDominated V hV (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO) :=
  (exists_thetaClassTemp_thetaKernel h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose

/-- **[EtTh] Prop 1.3 for the chosen system** (the last conjunct of
`exists_thetaClassTemp_thetaKernel`, proved in MR14): `classAt η j n` vanishes on
`Π^tp_Ÿ ∩ Kθ` for `n ∣ N_j`. -/
theorem thetaSys_kerTheta :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O) (j n : ℕ) [NeZero n],
      n ∣ 2 * (j + 1) →
      ∀ (γ : piYddotX V hV (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO))
        (hγ : (γ : TempPi (fieldData (transcendental_tau t.tateCurve) (hemiData t.tateCurve).L
            (hemiL_open t)) O V hV) ∈
          thetaKernelTemp (fieldData (transcendental_tau t.tateCurve) (hemiData t.tateCurve).L
            (hemiL_open t)) O V hV),
        ContH1.evalTriv γ (thetaKernelTemp_smul_mu hγ n)
          (classAt (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO V hV) j n) = 1 :=
  (exists_thetaClassTemp_thetaKernel h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2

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
