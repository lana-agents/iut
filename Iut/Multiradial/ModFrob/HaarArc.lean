/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.ModFrob.Haar

/-!
# Global degrees of `F^⊛_mod` by Haar log-volumes at all places (IUT III, Prop 3.9 (iii); WP-ARC2)

`ModFrob/Haar.lean` (WP-MOD) computes the global degree of an object `J` of `F^⊛_mod` of the
datum (c) by Haar log-volumes at `V^non`, and keeps the archimedean term `weight_v · log r_v(J)`
as it is (by definition of the degree). This file replaces that term by the archimedean Haar
computation.

IUT III, Proposition 3.9 (i) (`references/iut3.txt` l.6629–6647): at `v | v_ℚ ∈ V^arc_ℚ`, "the sum
of the radial log-volumes on each of the direct summand complex archimedean fields […] determines
[cf. [AbsTopIII], Proposition 5.7, (ii)] log-volumes […] normalized so that multiplication of an
element of “M(−)” by `e = 2.71828 …` corresponds to adding the quantity `1 = log(e)`".

## Generic part (proved)

For a normed field `L` with an additive isometric bijection `e : L ≃+ E` onto a finite-dimensional
real normed space `E` (for `K_v`, `v ∈ V^arc`: `E = ℂ` or `ℝ`, through Mathlib's
`extensionEmbedding`), and `logVol L S = log (μ(S) / μ(O_L))` (`ModFrob.logVol`, `μ` the Haar
measure `addHaar` of `L`, `O_L` the closed unit ball):

* **`logVol_closedBall_of_isometry`**: `logVol L (closedBall 0 r) = dim_ℝ E · log r` for `r > 0`
  (the image of `μ` under `e` is a Haar measure of `E`, and Haar measures of finite-dimensional
  real normed spaces scale balls by `r^{dim}`, Mathlib `addHaar_closedBall'`);
* **`logVol_smul_unitBall_of_isometry`**: `logVol L (x · O_L) = dim_ℝ E · log ‖x‖`.

## For the datum (c) (proved, no named hypothesis)

At `v ∈ V^arc` over `w ∈ V_mod^arc` (`K_v = Karc D w`, the completion of `K` at the place
`sectInf w`), `dArc w = [K_v : ℝ] ∈ {1, 2}` (**`logVol_Karc`**: `logVol_v (x · O_{K_v}) =
dArc w · log ‖x‖`). **`deg_eq_logVol_all`**: for every object `J` of `F^⊛_mod` of the datum (c),

  `deg J = Σ_{v ∈ V^non} (weight_v / c_v) · logVol_v(J_v) + Σ_{v ∈ V^arc} (weight_v / d_v) ·
  logVol_v(J_v)`,

with `d_v = [K_v : ℝ]` computed (the non-archimedean `c_v` of `Haar.lean` is 1, by `cV_eq_one`
in `HaarModulus.lean`).
`weight_v = mult(w) = [(F_mod)_w : ℝ]` (`ModFrob.weight`), so the archimedean scalar is
`[(F_mod)_w : ℝ] / [K_v : ℝ] = [K_v : (F_mod)_w]⁻¹`, the weight of IUT III, Remark 3.1.1 (ii)
(`references/iut3.txt` l.5260–5266).

## What this uses, and what is not done

* The local log-volumes are the normalised Haar log-volumes of the fields `K_v` (`logVol`), with
  `log μ(O_{K_v})` subtracted: `logVol_v(O_{K_v}) = 0`, and multiplication by `e` adds `d_v`
  (not `1`: the division by `[K_v : ℝ]` is in the scalar `weight_v / d_v`, as the division by the
  dimension is in `componentVol` of the packets). The "radial log-volume" of [AbsTopIII]
  Prop 5.7 (ii) is not formalised; that it is `logVol_v / d_v` is our reading **(verify)**.
* `deg_eq_logVol_all` uses only the object `J` (its local fractional ideals `J_v ⊆ K_v`,
  `J_v = x_v · O_{K_v}`), not the procession or the strips. As in `Haar.lean`, these are the
  log-volumes of the local fields `K_v`, not of the archimedean tensor packets
  (`LogShell/ArcPacketVol.lean`); for one label the packet factor at `v` is `ℂ` in the coordinate
  `z / π` of the mono-analytic log-shell, and the comparison of the two normalisations (the factor
  `π` and the "discrepancy" of IUT III, Remark 3.9.1 (ii)) is not formalised here; for one-label
  packets it is in `ModFrob/ArcPacketHaar.lean` (WP-ARC3).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.ModFrob

open MeasureTheory Metric NumberField Iut.HodgeTheater Module
open scoped Pointwise NNReal ENNReal

/-! ### Generic: Haar log-volumes of balls in a field isometric to a real normed space -/

section Generic

variable {L : Type*} [NormedField L] [ProperSpace L] [MeasurableSpace L] [BorelSpace L]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The inverse of an additive isometric bijection is continuous. -/
lemma continuous_symm_of_isometry (e : L ≃+ E) (he : Isometry e) : Continuous e.symm := by
  have hi : Isometry e.symm := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [← he.dist_eq, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact hi.continuous

/-- The preimage of a ball around `0` under an additive isometry is the ball around `0`. -/
lemma preimage_closedBall_of_isometry (e : L ≃+ E) (he : Isometry e) (r : ℝ) :
    e ⁻¹' closedBall (0 : E) r = closedBall (0 : L) r := by
  ext x
  simp only [Set.mem_preimage, mem_closedBall]
  rw [← map_zero e, he.dist_eq]

/-- **`μ_L(closedBall 0 r) = r^{dim_ℝ E} · μ_L(closedBall 0 1)`** for an additive isometric
bijection `e : L ≃+ E` (the image of the Haar measure of `L` is a Haar measure of `E`). -/
theorem addHaar_closedBall_of_isometry (e : L ≃+ E) (he : Isometry e) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.addHaar : Measure L) (closedBall 0 r) =
      ENNReal.ofReal (r ^ finrank ℝ E) * (Measure.addHaar : Measure L) (closedBall 0 1) := by
  haveI := e.isAddHaarMeasure_map (Measure.addHaar : Measure L) he.continuous
    (continuous_symm_of_isometry e he)
  have hm : Measurable e := he.continuous.measurable
  have key : ∀ s : ℝ, (Measure.addHaar : Measure L) (closedBall 0 s) =
      (Measure.map e (Measure.addHaar : Measure L)) (closedBall 0 s) := fun s => by
    rw [Measure.map_apply hm measurableSet_closedBall, preimage_closedBall_of_isometry e he]
  rw [key, key, Measure.addHaar_closedBall' _ _ hr]

/-- **`logVol L (closedBall 0 r) = dim_ℝ E · log r`** for `r > 0`. -/
theorem logVol_closedBall_of_isometry (e : L ≃+ E) (he : Isometry e) {r : ℝ} (hr : 0 < r) :
    logVol L (closedBall 0 r) = finrank ℝ E * Real.log r := by
  have h1 := addHaar_unitBall_ne_zero L
  have h2 := addHaar_closedBall_ne_top L 1
  unfold logVol
  rw [addHaar_closedBall_of_isometry e he hr.le, ENNReal.toReal_mul, mul_div_assoc,
    div_self (ENNReal.toReal_pos h1 h2).ne', mul_one, ENNReal.toReal_ofReal (by positivity),
    Real.log_pow]

/-- **`logVol L (x · O_L) = dim_ℝ E · log ‖x‖`** for `x ≠ 0`. -/
theorem logVol_smul_unitBall_of_isometry (e : L ≃+ E) (he : Isometry e) {x : L} (hx : x ≠ 0) :
    logVol L (x • closedBall (0 : L) 1) = finrank ℝ E * Real.log ‖x‖ := by
  rw [smul_unitClosedBall, logVol_closedBall_of_isometry e he (norm_pos_iff.2 hx)]

end Generic

/-! ### The local fields `K_v`, `v ∈ V^arc`, of the D-data -/

variable {D : InitialThetaData.{0}}

/-- **`[K_v : ℝ]`** at `v ∈ V^arc` (`2` if the place `sectInf w` of `K` is complex, else `1`). -/
def dArc (w : InfinitePlace (Fmod D)) : ℕ := by
  classical exact if (D.V.sectInf w).IsComplex then 2 else 1

lemma dArc_pos (w : InfinitePlace (Fmod D)) : 0 < dArc w := by
  unfold dArc; split <;> norm_num

/-- **The additive isometry `K_v ≃+ ℂ` or `K_v ≃+ ℝ`** (Mathlib's `extensionEmbedding`), packaged
with the dimension of the target. -/
theorem exists_isometry_Karc (w : InfinitePlace (Fmod D)) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (_ : MeasurableSpace E) (_ : BorelSpace E) (e : Karc D w ≃+ E),
      Isometry e ∧ finrank ℝ E = dArc w := by
  by_cases hc : (D.V.sectInf w).IsComplex
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).toAddEquiv,
      InfinitePlace.Completion.isometry_extensionEmbedding _, ?_⟩
    rw [dArc, if_pos hc, Complex.finrank_real_complex]
  · have hr : (D.V.sectInf w).IsReal := InfinitePlace.not_isComplex_iff_isReal.1 hc
    refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      (InfinitePlace.Completion.ringEquivRealOfIsReal hr).toAddEquiv,
      InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hr, ?_⟩
    rw [dArc, if_neg hc, Module.finrank_self]

section Measure

variable [∀ w : FinitePlace (Fmod D), MeasurableSpace (Kfin D w)]
  [∀ w : FinitePlace (Fmod D), BorelSpace (Kfin D w)]
  [∀ w : InfinitePlace (Fmod D), MeasurableSpace (Karc D w)]
  [∀ w : InfinitePlace (Fmod D), BorelSpace (Karc D w)]

instance (w : InfinitePlace (Fmod D)) : ProperSpace (Karc D w) := by
  obtain ⟨E, _, _, _, _, _, e, he, -⟩ := exists_isometry_Karc w
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  let h : Karc D w ≃ᵢ E := { toEquiv := e.toEquiv, isometry_toFun := he }
  refine ⟨fun x r => ?_⟩
  have hx : closedBall x r = h.symm '' closedBall (h x) r := by
    rw [h.symm.image_closedBall, h.symm_apply_apply]
  rw [hx]
  exact (isCompact_closedBall _ _).image h.symm.continuous

/-- **`logVol_v (x · O_{K_v}) = [K_v : ℝ] · log ‖x‖`** at `v ∈ V^arc` (proved). -/
theorem logVol_Karc (w : InfinitePlace (Fmod D)) {x : Karc D w} (hx : x ≠ 0) :
    logVol (Karc D w) (x • closedBall (0 : Karc D w) 1) = dArc w * Real.log ‖x‖ := by
  obtain ⟨E, _, _, _, _, _, e, he, hd⟩ := exists_isometry_Karc w
  rw [logVol_smul_unitBall_of_isometry e he hx, hd]

/-- The Haar log-volume of the local "ideal" `J_v`, `v ∈ V^arc`, of an object of `F^⊛_mod`:
`logVol_v(J_v) = d_v · log r_v(J)`. -/
theorem logVol_J_arc (P : Input D) (J : IdFrob (MD D P)) (w : InfinitePlace (Fmod D)) :
    logVol (Karc D w) (J.J (.inr w)) = dArc w * Real.log (J.rad (.inr w)) := by
  obtain ⟨x, hx⟩ := J.principal (.inr w)
  rw [hx, IdObj.rad_eq_norm J x hx]
  exact logVol_Karc w x.ne_zero

/-- **IUT III, Proposition 3.9 (iii), the global degree by Haar log-volumes at all places**: for
an object `J` of `F^⊛_mod` of the datum (c), `deg J` is the sum over `v ∈ V^non` of the Haar
log-volumes of the local fractional ideals `J_v ⊆ K_v` with the positive scalars `weight_v / c_v`
(`Haar.lean`; `c_v = 1` by `cV_eq_one`, see `deg_eq_logVol_weight`) plus the sum over
`v ∈ V^arc` of the Haar log-volumes of `J_v ⊆ K_v` with the scalars
`weight_v / [K_v : ℝ] = [K_v : (F_mod)_v]⁻¹` (computed). -/
theorem deg_eq_logVol_all (P : Input D) (J : IdFrob (MD D P)) :
    IdObj.deg (weight D) J =
      (J.logRad.support.preimage Sum.inl Sum.inl_injective.injOn).sum
          (fun w => weight D (.inl w) / cV w * logVol (Kfin D w) (J.J (.inl w))) +
        ∑ w : InfinitePlace (Fmod D),
          weight D (.inr w) / dArc w * logVol (Karc D w) (J.J (.inr w)) := by
  rw [deg_eq_logVol]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have hd : (dArc w : ℝ) ≠ 0 := by exact_mod_cast (dArc_pos w).ne'
  rw [logVol_J_arc, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hd]

end Measure

end Iut.Multiradial.ModFrob
