/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaYddProof
import Iut.Multiradial.MonoTheta.ThetaClassV
import Iut.Util.SkipPremiseIndex

/-!
# `ThetaYddCompatV` holds (WP-YDD)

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
downstream results can be discharged by `thetaYddCompatV hv`.
-/

open CategoryTheory TemperedFundamentalGroups Pi1.Orbifold KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-- **The Tate data of `X̲_v` is `CoordChange.tateDataCover`** at the data of `X̲_v` (same entries;
`s_v² = q_v`). -/
lemma tateDataV_eq :
    tateDataV hv = CoordChange.tateDataCover twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
      (Xv D v).level (Xv D v).M (tateS hv).hC := by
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

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- **`ThetaYddCompatV` holds** (proved; see the module docstring). -/
theorem thetaYddCompatV : ThetaYddCompatV hv := by
  refine CoordChange.thetaYddCompat_of (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYddTemp hv) ?_ (γV := gammaV hv)
    ?_ ?_
  · intro γ hγ
    have h1 : chiTemp hv γ = 1 := (Prod.ext_iff.1 hγ).1
    rw [MonoidHom.mem_ker, ← tateDataV_eq hv]
    exact h1
  · rw [gammaV_sq hv, ← eV_eq hv]
    simp only [cV, Genuine.cR, map_sub, Genuine.algebraMap_xR, Genuine.algebraMap_R_k]
  · intro γ hγ σ hσ
    have h2 : epsTemp hv γ = 1 := (Prod.ext_iff.1 hγ).2
    rw [epsTemp, Anabelian.TateChar.tempSign, MonoidHom.comp_apply, ← hσ] at h2
    exact (Anabelian.TateChar.sqrtSign_eq_one_iff _ _ _ σ).1 h2

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
