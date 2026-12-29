/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TemperedCovering
import Pi1.Orbifold.Smooth
import Iut.Multiradial.PrimeStrip.PivTate
import Iut.Util.SkipPremiseIndex

/-!
# Theorem B at `v ∈ V^bad`: the graph character `χ_v` of `Π_v` is nontrivial (WP-CYC3)

tfg's Theorem B (`TateObject.exists_character_ne_one_of_zariski`, here through
`Iut.EtaleTheta.TateObject.exists_character_ne_one'`) says that the `ℤ`-character of tfg's Tate
object is nontrivial for **good** Tate data: `dpoly π b₄ b₆` squarefree, `b₆` a unit (or a
condition on `b₆ − π² b₄²`), and `x` transcendental. This file checks these hypotheses for the
Tate data `tateDataV hv` of `v ∈ V^bad` (`π = q_v^{1/2}`, `b₄ = a₄(q_v)/q_v`, `b₆ = a₆(q_v)/q_v`
in the coordinates `x' = (x − r)/u²` of the Tate model `C • E_v = E_{q_v}`):

* `isUnit_b₆V`: `b₆` is a unit, since `‖a₆(q) + q‖ ≤ ‖q‖²` (tate-curves-theta's
  `TateParameter.norm_a₆_add_q_le`; the same computation as `TateParameter.exists_normalForm`);
* `tateDisc_ne_zero_V`: the discriminant of the Tate normal form is that of `C • E_v`
  (tfg's `TateNormal.Δ_eq_tateDisc`), nonzero as `E_v` is elliptic; hence `dpoly` is squarefree
  (tfg's `TateNormal.squarefree_dpoly`);
* `transcendental_xR`: `x' = (x − r)/u²` is transcendental over `k` (from `transcendental_xG`);
* **`exists_chiTemp_ne_one`** (proved, no named hypothesis): some `α ∈ Π_v` has `χ_v(α) ≠ 1`.

So the image of `χ_v` is `nℤ` with `n ≠ 0`. That `n = 1` is **not** shown (it is `TateLoopV`,
`PrimeStrip/PivTateLoop.lean`); it is not needed where only `Ker χ_v` matters: the normalised
character `normChar χ_v = χ_v / n` (`EtaleTheta/TemperedCovering.lean`) has the same kernel and
takes the value `1`. Inputs: the Tate structure `D.localData.tateX v hv` of `E_v` (through
`tateDataV`), the Galois data `DGv D v` and the base point `Vv D v`.
-/

open TemperedFundamentalGroups Pi1.Orbifold NumberField

namespace Iut.Multiradial.PrimeStrip

noncomputable section

open Iut.Anabelian

attribute [local instance low] Classical.propDecidable

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-- **`b₆ = a₆(q_v)/q_v` is a unit of `O_v`** (from `‖a₆(q) + q‖ ≤ ‖q‖²`). -/
theorem isUnit_b₆V : IsUnit (b₆V hv) := by
  set q : Kv D v := ((qv D v hv : (Kv D v)ˣ) : Kv D v) with hqdef
  have hq0 : q ≠ 0 := q_ne_zero hv
  have hqpos : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hq1 : ‖q‖ < 1 := (tateS hv).t.norm_lt_one
  have h12 : (12 : Kv D v) ≠ 0 := by exact_mod_cast (by norm_num : (12 : ℕ) ≠ 0)
  have ha₆q : ‖(tateS hv).t.a₆ + q‖ < ‖q‖ :=
    ((tateS hv).t.norm_a₆_add_q_le h12).trans_lt (by
      change ‖q‖ ^ 2 < ‖q‖
      nlinarith)
  have ha₆ : ‖(tateS hv).t.a₆‖ = ‖q‖ := by
    apply le_antisymm
    · calc ‖(tateS hv).t.a₆‖ = ‖((tateS hv).t.a₆ + q) + (-q)‖ := by ring_nf
        _ ≤ max ‖(tateS hv).t.a₆ + q‖ ‖-q‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = ‖q‖ := by rw [norm_neg]; exact max_eq_right ha₆q.le
    · have : ‖q‖ ≤ max ‖(tateS hv).t.a₆ + q‖ ‖-(tateS hv).t.a₆‖ := by
        calc ‖q‖ = ‖((tateS hv).t.a₆ + q) + (-(tateS hv).t.a₆)‖ := by ring_nf
          _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
      rw [norm_neg] at this
      rcases le_max_iff.1 this with h | h
      · exact absurd h (not_le.2 ha₆q)
      · exact h
  have hc : ‖(tateS hv).t.a₆ / q‖ = 1 := by rw [norm_div, ha₆, div_self hqpos.ne']
  have hc' : ‖((tateS hv).t.a₆ / q)⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
  have hc0 : (tateS hv).t.a₆ / q ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  refine ⟨Units.mkOfMulEqOne (b₆V hv) ⟨((tateS hv).t.a₆ / q)⁻¹, (mem_canonical_iff _).2 hc'.le⟩
    (Subtype.ext (mul_inv_cancel₀ hc0)), rfl⟩

/-- **The discriminant of the Tate normal form of `v` is nonzero** (it is the discriminant of
`C • E_v`, tfg's `TateNormal.Δ_eq_tateDisc`). -/
theorem tateDisc_ne_zero_V : TateNormal.tateDisc (piV hv) (b₄V hv) (b₆V hv) ≠ 0 := by
  intro h
  have hW := TateNormal.Δ_eq_tateDisc (π := piV hv) (b₄ := b₄V hv) (b₆ := b₆V hv)
    (canonicalValuationSubring (Kv D v)).subtype ((tateS hv).C • (Xv D v).E) (hC₁ hv) (hC₂ hv)
    (hC₃ hv) (by
      rw [(tateS hv).hC]
      change (tateS hv).t.a₄ = ((sv hv : Kv D v)) ^ 2 * ((tateS hv).t.a₄ / (qv D v hv : Kv D v))
      rw [sv_sq_val]
      field_simp [q_ne_zero hv]) (by
      rw [(tateS hv).hC]
      change (tateS hv).t.a₆ = ((sv hv : Kv D v)) ^ 2 * ((tateS hv).t.a₆ / (qv D v hv : Kv D v))
      rw [sv_sq_val]
      field_simp [q_ne_zero hv])
  rw [h, map_zero] at hW
  exact ((tateS hv).C • (Xv D v).E).isUnit_Δ.ne_zero hW

/-- **`x' = (x − r)/u²` is transcendental over `K_v`** as an element of the coordinate ring of
the Galois presentation of `X̲_v` (from `transcendental_xG`). -/
theorem transcendental_tateDataV_x : Transcendental (Kv D v) (tateDataV hv).x := by
  change Transcendental (Kv D v) (Genuine.xR (Xv D v).level (Xv D v).M false (tateS hv).C)
  rw [← transcendental_algebraMap_iff (A := Genuine.Ω (Xv D v).E)
    (CoordRing.algebraMap_injective)]
  intro h
  apply Genuine.transcendental_xG (Xv D v).E
  rw [Genuine.algebraMap_xR] at h
  have hu : algebraMap (Kv D v) (Genuine.Ω (Xv D v).E) ((tateS hv).C.u : Kv D v) ≠ 0 :=
    (map_ne_zero _).2 (tateS hv).C.u.ne_zero
  have hx : Genuine.xG (Xv D v).E =
      algebraMap (Kv D v) _ (((tateS hv).C.u : Kv D v) ^ 2) * Genuine.xMod (Xv D v).E (tateS hv).C
        + algebraMap (Kv D v) _ (tateS hv).C.r := by
    rw [Genuine.xMod, map_pow]
    field_simp
    ring
  rw [hx]
  exact ((isAlgebraic_algebraMap _).mul h).add (isAlgebraic_algebraMap _)

/-- **Theorem B at `v`: `χ_v` is nontrivial** (proved; no named hypothesis). tfg's
`exists_character_ne_one_of_zariski` (through `TateObject.exists_character_ne_one'`) for the Tate
data `tateDataV hv`, whose hypotheses are `isUnit_b₆V`, `tateDisc_ne_zero_V` (with tfg's
`TateNormal.squarefree_dpoly`) and `transcendental_tateDataV_x`; `O_v` is a complete DVR of
mixed characteristic with finite residue field, `ringKrullDim R = 1`. This is a statement about
tfg's model `temperedPi1` (that tfg's group is André's is not claimed). -/
theorem exists_chiTemp_ne_one : ∃ α : TempPiv D v, chiTemp hv α ≠ 1 := by
  haveI : Algebra.Smooth (Kv D v) (DGv D v).R := Pi1.Orbifold.GaloisData.smooth_R _
  haveI : IsDomain (DGv D v).R := inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)
  have hp := AdicCompletion.exists_prime_canonical (D.V.sectFin v).maximalIdeal
  have hϖ := IsDiscreteValuationRing.exists_irreducible (canonicalValuationSubring (Kv D v))
  have h2 : (2 : canonicalValuationSubring (Kv D v)) ≠ 0 := fun h =>
    two_ne_zero (congrArg Subtype.val h : ((2 : canonicalValuationSubring (Kv D v)) : Kv D v) = 0)
  exact Iut.EtaleTheta.TateObject.exists_character_ne_one' (tateDataV hv) (Vv D v) (Vv_comap D v)
    hp.choose hp.choose_spec.1 hp.choose_spec.2 (Pi1.Orbifold.GaloisData.ringKrullDim_R _)
    hϖ.choose hϖ.choose_spec
    (TateNormal.squarefree_dpoly _ _ _ h2 (tateDisc_ne_zero_V hv))
    (Or.inl (isUnit_b₆V hv)) (transcendental_tateDataV_x hv)

end

end Iut.Multiradial.PrimeStrip

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
