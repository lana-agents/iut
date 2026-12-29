/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaYCompatProof
import Iut.Multiradial.MonoTheta.ThetaClassVAutLift
import Iut.Util.SkipPremiseIndex

/-!
# `ThetaYddCompatV` and `ThetaYCompatV` hold (WP-YDD)

The flagged compatibility `ThetaYddCompatV hv` (`MonoTheta/ThetaClassV.lean`: `ι(Π^tp_Ÿ̲) ⊆
Π^tp_Ÿ`, the hypothesis of `thetaClassV`, `envDTheta` and everything built on them) is **proved**
here, `thetaYddCompatV`, from the generic `CoordChange.thetaYddCompat_of`
(`EtaleTheta/ThetaYddProof.lean`):

* `Π^tp_Ÿ̲ = Ker(χ_v, ε_v) ⊆ Ker χ_v`, and `χ_v` is the graph character of `tateDataV hv`, which is
  `CoordChange.tateDataCover` at the data of `X̲_v` (`tateDataV_eq`, an equality of Tate data:
  same `π = s_v`, `b₄`, `b₆` (`s_v² = q_v`) and the same coordinates `x, y` of `C • E_v`);
* `ε_v` is the sign character of `γ_v = √(x − e_v)` (`gammaV`), `e_v = X(s_v)` (the Tate
  structure's `iso_x`), so `Ker ε_v` fixes `γ_v` (`TateChar.sqrtSign_eq_one_iff`).

So `ThetaYddCompatV` is a **theorem**; it is not a published statement and needed none (it is an
identification of two constructions of the same subgroup, proved from tfg's base change, MR14's
`(Z_0)` and an explicit computation on the Tate curve; see `ThetaYddChi.lean`,
`ThetaYddLevel.lean`, `TateTwoTorsSqrt.lean`). The hypothesis `h : ThetaYddCompatV hv` of the
downstream results can be discharged by `thetaYddCompatV hv`; `thetaClassVU`, `envDThetaU` are the
theta class and the mono-theta environment at this proof (by definition).

**`thetaYCompatV`**: WP-B0d's flagged `ThetaYCompatV hv` (`ι⁻¹(Π^tp_Y) = Π^tp_Y̲`,
`ι⁻¹(Π^tp_Ÿ) = Π^tp_Ÿ̲`, `MonoTheta/ThetaClassVAutLift.lean`) holds as well, from the generic
`CoordChange.thetaYCompat_of` (`EtaleTheta/ThetaYCompatProof.lean`; the new input is that the level
`L 0` of the chosen system contains `φ₂(√([2]^*x − X(s)))`, `sqrtTT_mem_L0`, from its explicit form
`thetaSys_explicit`). So `thetaAutLift_thetaClassV` no longer depends on a flagged identification
(it still uses its two published [EtTh] inputs, Thm 1.6 and Prop 2.4).
-/

open CategoryTheory TemperedFundamentalGroups Pi1.Orbifold KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- `CoordChange.tateDataCover` at the data of `X̲_v` (by definition). -/
abbrev tateDataCoverV : TemperedFundamentalGroups.TateObject.Data
    (canonicalValuationSubring (Kv D v)) (DGv D v).R :=
  CoordChange.tateDataCover twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    (Xv D v).level (Xv D v).M (tateS hv).hC

/-- **The Tate data of `X̲_v` is `CoordChange.tateDataCover`** at the data of `X̲_v` (same entries;
`s_v² = q_v`). -/
lemma tateDataV_eq : tateDataV hv = tateDataCoverV hv := by
  refine CoordChange.tateData_ext (Subtype.ext rfl) (Subtype.ext ?_) (Subtype.ext ?_) rfl rfl
  · change (tateS hv).t.a₄ / (qv D v hv : Kv D v) = (tateS hv).t.a₄ / ((sv hv : Kv D v)) ^ 2
    rw [sv_sq_val]
  · change (tateS hv).t.a₆ / (qv D v hv : Kv D v) = (tateS hv).t.a₆ / ((sv hv : Kv D v)) ^ 2
    rw [sv_sq_val]

/-- `e_v = X(s_v)`: the `x`-coordinate of the `2`-torsion point `P_v = s_v` in the Tate model. -/
lemma eV_eq : eV hv = (tateS hv).t.X (sv hv) :=
  (tateS hv).iso_x (sv hv) fun n hn => sv_notMem hv
    ⟨-n, by
      have h1 : ((tateS hv).t.q : Kv D v) ^ (-n) = (sv hv : Kv D v) := by
        rw [zpow_neg, ← mul_eq_one_iff_inv_eq₀ (zpow_ne_zero _ (tateS hv).t.q.ne_zero), hn]
      exact Units.ext (by rw [Units.val_zpow_eq_zpow_val]; exact h1)⟩

set_option maxHeartbeats 4000000 in
-- the kernel membership unfolds `piYddTemp` at `K_v` (slow, not a loop)
/-- `Π^tp_Ÿ̲ = Ker(χ_v, ε_v)` lies in the kernel of the graph character of `tateDataCover`. -/
lemma piYddTemp_le_ker :
    piYddTemp hv ≤ (TateObject.character (A := (DGv D v).A) (tateDataCoverV hv) (Vv D v)
      (Vv_comap D v)).ker := by
  intro γ hγ
  have h1 : TateObject.character (A := (DGv D v).A) (tateDataV hv) (Vv D v) (Vv_comap D v) γ =
      1 := (Prod.ext_iff.1 hγ).1
  rw [tateDataV_eq hv] at h1
  exact h1

/-- `γ_v² = x − X(s_v)` in `Ω_v`. -/
lemma gammaV_sq' : gammaV hv ^ 2 = Anabelian.Genuine.xMod (Xv D v).E (tateS hv).C -
    algebraMap (Kv D v) (Anabelian.Genuine.Ω (Xv D v).E) ((tateS hv).t.X (sv hv)) := by
  rw [gammaV_sq hv, ← eV_eq hv]
  simp only [cV, Anabelian.Genuine.cR, map_sub, Anabelian.Genuine.algebraMap_xR,
    Anabelian.Genuine.algebraMap_R_k]

/-- Generic: an element of the kernel of the tempered sign character fixes the square root
through every lift of its image in `Π_U`. -/
lemma fix_of_tempSign_eq_one {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero k]
    {t : Ω} [IsGalois (AffOrbicurve.K₀ k t) Ω] {Dg : GaloisData k t} {γ₀ : Ω} (hγ0 : γ₀ ≠ 0)
    (hfix : ∀ σ ∈ Dg.H, (σ : Ω ≃ₐ[AffOrbicurve.K₀ k t] Ω) (γ₀ ^ 2) = γ₀ ^ 2)
    (O : ValuationSubring k) (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)
    (hS : ∀ σ ∈ Dg.S, σ γ₀ = γ₀) (γ : Kummer.TempPi Dg O V hV)
    (hγ : Anabelian.TateChar.tempSign Dg hγ0 hfix O V hV hS γ = 1) (σ : Dg.H)
    (hσ : (σ : KummerTheory.Curve.Pi Dg) = Kummer.tempToPi Dg O V hV γ) :
    (σ : Ω ≃ₐ[AffOrbicurve.K₀ k t] Ω) γ₀ = γ₀ := by
  rw [Anabelian.TateChar.tempSign, MonoidHom.comp_apply, ← hσ] at hγ
  exact (Anabelian.TateChar.sqrtSign_eq_one_iff Dg hγ0 hfix σ).1 hγ

/-- `Ker ε_v` fixes `γ_v` through every lift. -/
lemma piYddTemp_fix : ∀ γ ∈ piYddTemp hv, ∀ σ : (DGv D v).H,
    (σ : KummerTheory.Curve.Pi (DGv D v)) =
      Kummer.tempToPi (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v) γ →
    (σ : Anabelian.Genuine.Ω (Xv D v).E ≃ₐ[AffOrbicurve.K₀ (Kv D v)
      (Anabelian.Genuine.xG (Xv D v).E)] Anabelian.Genuine.Ω (Xv D v).E) (gammaV hv) =
      gammaV hv := fun γ hγ σ hσ =>
  fix_of_tempSign_eq_one (gammaV_ne_zero hv) (gammaV_sq_fix hv) _ (Vv D v) (Vv_comap D v)
    (gammaV_fix_S hv) γ (Prod.ext_iff.1 hγ).2 σ hσ

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- **`ThetaYddCompatV` holds** (proved; see the module docstring). -/
theorem thetaYddCompatV : ThetaYddCompatV hv :=
  CoordChange.thetaYddCompat_of (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYddTemp hv)
    (piYddTemp_le_ker hv) (gammaV_sq' hv) (piYddTemp_fix hv)

/-- Generic: the converse of `fix_of_tempSign_eq_one`. -/
lemma tempSign_eq_one_of_fix {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero k]
    {t : Ω} [IsGalois (AffOrbicurve.K₀ k t) Ω] {Dg : GaloisData k t} {γ₀ : Ω} (hγ0 : γ₀ ≠ 0)
    (hfix : ∀ σ ∈ Dg.H, (σ : Ω ≃ₐ[AffOrbicurve.K₀ k t] Ω) (γ₀ ^ 2) = γ₀ ^ 2)
    (O : ValuationSubring k) (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)
    (hS : ∀ σ ∈ Dg.S, σ γ₀ = γ₀) (γ : Kummer.TempPi Dg O V hV) (σ : Dg.H)
    (hσ : (σ : KummerTheory.Curve.Pi Dg) = Kummer.tempToPi Dg O V hV γ)
    (hσγ : (σ : Ω ≃ₐ[AffOrbicurve.K₀ k t] Ω) γ₀ = γ₀) :
    Anabelian.TateChar.tempSign Dg hγ0 hfix O V hV hS γ = 1 := by
  rw [Anabelian.TateChar.tempSign, MonoidHom.comp_apply, ← hσ]
  exact (Anabelian.TateChar.sqrtSign_eq_one_iff Dg hγ0 hfix σ).2 hσγ

set_option maxHeartbeats 4000000 in
-- as `piYddTemp_le_ker`
/-- `Π^tp_Y̲ = Ker χ_v` is the kernel of the graph character of `tateDataCover`. -/
lemma piYTemp_iff (γ : TempPiv D v) : γ ∈ piYTemp hv ↔
    TemperedFundamentalGroups.TateObject.character (A := (DGv D v).A) (tateDataCoverV hv)
      (Vv D v) (Vv_comap D v) γ = 1 := by
  rw [← tateDataV_eq hv]
  rfl

set_option maxHeartbeats 4000000 in
-- as `piYddTemp_le_ker`
/-- `Π^tp_Ÿ̲ = Ker(χ_v, ε_v)` is the subgroup of `Π^tp_Y̲` of the elements whose lifts fix `γ_v`. -/
lemma piYddTemp_iff (γ : TempPiv D v) : γ ∈ piYddTemp hv ↔ (γ ∈ piYTemp hv ∧
    ∀ σ : (DGv D v).H, (σ : KummerTheory.Curve.Pi (DGv D v)) =
      Kummer.tempToPi (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v) γ →
    (σ : Anabelian.Genuine.Ω (Xv D v).E ≃ₐ[AffOrbicurve.K₀ (Kv D v)
      (Anabelian.Genuine.xG (Xv D v).E)] Anabelian.Genuine.Ω (Xv D v).E) (gammaV hv) =
      gammaV hv) := by
  refine ⟨fun hγ => ⟨(Prod.ext_iff.1 hγ).1, piYddTemp_fix hv γ hγ⟩, fun h => ?_⟩
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective
    (Kummer.tempToPi (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v) γ)
  exact Prod.ext h.1 (tempSign_eq_one_of_fix (gammaV_ne_zero hv) (gammaV_sq_fix hv) _ (Vv D v)
    (Vv_comap D v) (gammaV_fix_S hv) γ σ hσ (h.2 σ hσ))

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- **`ThetaYCompatV` holds** (WP-B0d's flagged identification `ι⁻¹(Π^tp_Y) = Π^tp_Y̲`,
`ι⁻¹(Π^tp_Ÿ) = Π^tp_Ÿ̲`), from the generic `CoordChange.thetaYCompat_of`. -/
theorem thetaYCompatV : ThetaYCompatV hv :=
  CoordChange.thetaYCompat_of (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYTemp hv) (piYddTemp hv) (piYTemp_iff hv)
    (gammaV_sq' hv) (piYddTemp_iff hv)

variable (N : ℕ) [NeZero N]

/-- **The theta class mod `N` of the genuine `Π_v`, unconditionally**: `thetaClassV` at the proof
`thetaYddCompatV hv` (by definition; MR14's class of the chosen system pulled back along `ι`). -/
def thetaClassVU : ContH1 (piYddTemp hv) (Mu N (OmV D v)) :=
  thetaClassV hv N (thetaYddCompatV hv)

/-- **The mono-theta environment of the genuine `Π_v` at the theta class, unconditionally** (by
definition: `envDTheta` at `thetaYddCompatV hv`). -/
def envDThetaU : MonoThetaEnv.{0} :=
  envDTheta hv N (thetaYddCompatV hv)

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
