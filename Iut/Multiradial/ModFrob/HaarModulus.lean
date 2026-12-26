/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.ModFrob.Haar

/-!
# The Haar modulus of `K_v` is Mathlib's normalised `‖·‖_v`; `c_v = 1` (WP-P39)

`ModFrob/Haar.lean` (WP-MOD) proves the Haar scaling law `logVol_v (x · O_{K_v}) = c_v · log ‖x‖_v`
at `v ∈ V^non` with a positive factor `c_v` that it does not compute. As a result its
`deg_eq_logVol` (IUT III, Prop 3.9 (iii) at `V^non`) has place-by-place scalars `weight_v / c_v`.
This file computes the factor.

## Main results (proved, no named hypothesis)

* **`distribHaarChar_adicCompletion`**: for a number field `K` and a maximal ideal `v` of `𝓞_K`,
  the Haar character of `K_v^×` acting on `K_v = v.adicCompletion K` is Mathlib's normalised
  absolute value: `Δ(x) = ‖x‖_v` (with `‖x‖_v = N(v)^{-ord_v(x)}`, `FinitePlace.norm_def`).
  Proof: `O_v` is the disjoint union of the `N(v) = #(𝓞_K / v)` translates
  `ι(a) + {‖y‖ < 1}`, `a` running through representatives of `𝓞_K / v` (approximation of
  `v`-integral elements of `K` by elements of `𝓞_K`, Mathlib's `exists_valuation_sub_lt_of_integer`,
  and density of `K` in `K_v`). So `μ{‖y‖ < 1} = μ(O_v) / N(v)`. Moreover `{‖y‖ < 1} = π · O_v`
  for a uniformiser `π` with `‖π‖_v = N(v)⁻¹`. Hence `Δ(π) = ‖π‖_v`, and the scaling law of
  `Haar.lean` gives `Δ = ‖·‖_v`.
* **`logVol_adicCompletion`**: `logVol (x · O_v) = log ‖x‖_v`.
* **`cV_eq_one`**: the factor `c_v` of `Haar.lean` is `1` at every `v ∈ V^non`.
* **`deg_eq_logVol_weight`**: for an object `J` of `F^⊛_mod` of the datum (c),
  `deg J = Σ_{v ∈ V^non} weight_v · logVol_v(J_v) + Σ_{v ∈ V^arc} weight_v · log r_v(J)`.

`deg_eq_logVol_weight` uses one normalisation for all `v ∈ V^non`: the Haar measure of `K_v`
normalised by `μ(O_{K_v}) = 1`, with the weights of the degree. Each `weight_v` is the global weight
of the place `v` in `deg`, fixed before any log-volume is chosen (`ModFrob/Data.lean`). Relation
with the text's "packet-normalization" (multiplication by `p_v` adds `-log p_v`): see
`LogShell/PacketHaar.lean`, where the packet log-volume `componentVol` at the one-factor packet
`K_v` is identified with `logVol_v / [K_v : ℚ_p]`, and `ModFrob/PacketDeg.lean` (the degree with the
packet log-volumes, `deg_eq_componentVol`).

**Inputs used.** Only the number field `K`, the maximal ideal `v` and Mathlib's completion `K_v`
with its normalised norm. Nothing from IUT. The archimedean analogue (factor
`[K_v : (F_mod)_v]⁻¹`) is `ModFrob/HaarArc.lean` (WP-ARC2).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.ModFrob

open MeasureTheory Metric NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Iut.HodgeTheater
open scoped NNReal ENNReal Pointwise

section Modulus

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

local notation "Kv" => v.adicCompletion K

/-- `N(v) > 1`, as a real number. -/
lemma one_lt_absNorm_real : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

/-- The nonzero norms of `K_v` are integral powers of `N(v)`. -/
lemma norm_adicCompletion_eq_zpow {y : Kv} (hy : y ≠ 0) :
    ‖y‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ WithZero.log (Valued.v y) := by
  have hv : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [FinitePlace.norm_def, toNNReal_eq_zpow_log _ hv, NNReal.coe_zpow]
  rfl

/-- `{‖y‖ < 1} = {‖y‖ ≤ N(v)⁻¹}` in `K_v`. -/
lemma ball_one_eq_closedBall :
    ball (0 : Kv) 1 = closedBall (0 : Kv) (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  have hq := one_lt_absNorm_real v
  ext y
  rw [mem_ball_zero_iff, mem_closedBall_zero_iff]
  constructor
  · intro h
    by_cases hy : y = 0
    · rw [hy, norm_zero]; positivity
    rw [norm_adicCompletion_eq_zpow v hy] at h ⊢
    rw [zpow_lt_one_iff_right₀ hq] at h
    rw [← zpow_neg_one]
    exact zpow_le_zpow_right₀ hq.le (by omega)
  · intro h
    exact h.trans_lt (inv_lt_one_of_one_lt₀ hq)

/-- The image of `a ∈ 𝓞_K` in `K_v`. -/
abbrev iotaInt (a : 𝓞 K) : Kv := FinitePlace.embedding v (algebraMap (𝓞 K) K a)

/-- **`O_v` is the disjoint union of the balls `ι(a) + {‖y‖ < 1}`, `a ∈ 𝓞_K / v`.** -/
lemma closedBall_eq_iUnion :
    closedBall (0 : Kv) 1 = ⋃ s : 𝓞 K ⧸ v.asIdeal, ball (iotaInt v (Quotient.out s)) 1 := by
  ext y
  simp only [Set.mem_iUnion, mem_closedBall_zero_iff, mem_ball, dist_eq_norm]
  constructor
  · intro hy
    -- approximate `y` by `x ∈ K`, then `x` by `a ∈ 𝓞_K`
    obtain ⟨x, hx⟩ : ∃ x : K, ‖y - FinitePlace.embedding v x‖ < 1 := by
      obtain ⟨x, hx⟩ := (denseRange_algebraMap (K := K) v).exists_dist_lt y one_pos
      exact ⟨x, by rw [← dist_eq_norm]; exact hx⟩
    have hxle : ‖FinitePlace.embedding v x‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (FinitePlace.embedding v x - y) y
      rw [sub_add_cancel, norm_sub_rev] at this
      exact this.trans (max_le hx.le hy)
    have hval : v.valuation K x ≤ 1 := by
      rw [FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_le_coe] at hxle
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 hxle
    obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer v hval 1
    have ha' : ‖iotaInt v a - FinitePlace.embedding v x‖ < 1 := by
      rw [iotaInt, ← map_sub, FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_lt_coe]
      exact (WithZeroMulInt.toNNReal_lt_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).2 (by exact_mod_cast ha)
    refine ⟨Ideal.Quotient.mk v.asIdeal a, ?_⟩
    have hmem : Quotient.out (Ideal.Quotient.mk v.asIdeal a) - a ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq]
      exact Quotient.out_eq _
    have hsmall : ‖iotaInt v (Quotient.out (Ideal.Quotient.mk v.asIdeal a)) - iotaInt v a‖ < 1 := by
      rw [iotaInt, iotaInt, ← map_sub, ← map_sub]
      exact (FinitePlace.norm_lt_one_iff_mem (K := K) (v := v) _).2 hmem
    have h1 := IsUltrametricDist.norm_add_le_max (y - FinitePlace.embedding v x)
      (FinitePlace.embedding v x - iotaInt v a)
    have h2 := IsUltrametricDist.norm_add_le_max (y - iotaInt v a)
      (iotaInt v a - iotaInt v (Quotient.out (Ideal.Quotient.mk v.asIdeal a)))
    rw [sub_add_sub_cancel] at h1 h2
    rw [norm_sub_rev (FinitePlace.embedding v x)] at h1
    rw [norm_sub_rev (iotaInt v a)] at h2
    exact h2.trans_lt (max_lt (h1.trans_lt (max_lt hx ha')) hsmall)
  · rintro ⟨s, hs⟩
    have h1 := IsUltrametricDist.norm_add_le_max (y - iotaInt v (Quotient.out s))
      (iotaInt v (Quotient.out s))
    rw [sub_add_cancel] at h1
    exact h1.trans (max_le hs.le (FinitePlace.norm_le_one (K := K) v _))

/-- The balls `ι(a) + {‖y‖ < 1}` for distinct classes of `𝓞_K / v` are disjoint. -/
lemma pairwise_disjoint_ball :
    Pairwise (Function.onFun Disjoint
      fun s : 𝓞 K ⧸ v.asIdeal => ball (iotaInt v (Quotient.out s)) 1) := by
  intro s t hst
  rw [Function.onFun, Set.disjoint_left]
  intro y hys hyt
  rw [mem_ball, dist_eq_norm] at hys hyt
  apply hst
  have h := IsUltrametricDist.norm_add_le_max (iotaInt v (Quotient.out s) - y)
    (y - iotaInt v (Quotient.out t))
  rw [sub_add_sub_cancel] at h
  rw [norm_sub_rev] at hys
  have hlt : ‖iotaInt v (Quotient.out s - Quotient.out t)‖ < 1 := by
    rw [iotaInt, map_sub, map_sub]
    exact h.trans_lt (max_lt hys hyt)
  have hmem := (FinitePlace.norm_lt_one_iff_mem (K := K) (v := v) _).1 hlt
  rw [← Quotient.out_eq s, ← Quotient.out_eq t]
  exact Ideal.Quotient.eq.2 hmem

variable [ProperSpace (v.adicCompletion K)] [MeasurableSpace (v.adicCompletion K)]
  [BorelSpace (v.adicCompletion K)]

/-- **`μ(O_v) = N(v) · μ{‖y‖ < 1}`** for the Haar measure `μ` of `K_v`. -/
lemma addHaar_closedBall_eq :
    (Measure.addHaar : Measure Kv) (closedBall 0 1) =
      (Ideal.absNorm v.asIdeal : ℝ≥0∞) * (Measure.addHaar : Measure Kv) (ball 0 1) := by
  haveI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  rw [closedBall_eq_iUnion v, measure_iUnion (pairwise_disjoint_ball v)
    (fun _ => measurableSet_ball), tsum_fintype]
  simp_rw [Measure.addHaar_ball_center]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, Nat.card_eq_fintype_card]

/-- A uniformiser `π ∈ K_v^×`: `‖π‖_v = N(v)⁻¹`. -/
lemma exists_unit_norm_eq_inv :
    ∃ π : Kvˣ, ‖(π : Kv)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  obtain ⟨x, hx⟩ := v.valuation_exists_uniformizer K
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact WithZero.zero_ne_coe hx
  refine ⟨Units.mk0 (FinitePlace.embedding v x) ((map_ne_zero _).2 hx0), ?_⟩
  have hv : v.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  rw [Units.val_mk0, FinitePlace.norm_embedding', toNNReal_eq_zpow_log _ hv, hx,
    WithZero.log_exp, NNReal.coe_zpow, zpow_neg_one]
  rfl

/-- **The Haar character of `K_v^×` is Mathlib's normalised absolute value**: `Δ(x) = ‖x‖_v`. -/
theorem distribHaarChar_adicCompletion (g : Kvˣ) :
    (distribHaarChar Kv g : ℝ) = ‖(g : Kv)‖ := by
  set q : ℝ := (Ideal.absNorm v.asIdeal : ℝ) with hqdef
  have hq : 1 < q := one_lt_absNorm_real v
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨π, hπ⟩ := exists_unit_norm_eq_inv v
  -- `Δ(π) = q⁻¹`
  have hΔπ : (distribHaarChar Kv π : ℝ) = q⁻¹ := by
    have h := distribHaarChar_eq_div_unitBall Kv π
    rw [hπ, ← ball_one_eq_closedBall, addHaar_closedBall_eq v] at h
    have hb0 : (Measure.addHaar : Measure Kv) (ball 0 1) ≠ 0 :=
      (isOpen_ball.measure_pos _ ⟨0, mem_ball_self one_pos⟩).ne'
    have hbt : (Measure.addHaar : Measure Kv) (ball 0 1) ≠ ⊤ :=
      (measure_mono ball_subset_closedBall).trans_lt
        (addHaar_closedBall_ne_top Kv 1).lt_top |>.ne
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr hbt) (Or.inr hb0), mul_assoc,
      ENNReal.inv_mul_cancel hb0 hbt, mul_one] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.coe_toReal, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h'
    exact h'
  have hval : ∀ g : Kvˣ, ∃ n : ℤ, ‖(g : Kv)‖ = q ^ n := fun g =>
    ⟨_, norm_adicCompletion_eq_zpow v g.ne_zero⟩
  have hlaw := log_distribHaarChar_mul hq hval π g
  rw [hΔπ, hπ, ← hqdef] at hlaw
  have hl : Real.log q⁻¹ ≠ 0 := by
    rw [Real.log_inv, neg_ne_zero]
    exact (Real.log_pos hq).ne'
  have hlog : Real.log (distribHaarChar Kv g) = Real.log ‖(g : Kv)‖ := by
    have := hlaw
    rw [mul_comm (Real.log q⁻¹)] at this
    exact mul_right_cancel₀ hl this
  exact Real.log_injOn_pos (NNReal.coe_pos.2 distribHaarChar_pos)
    (norm_pos_iff.2 g.ne_zero) hlog

/-- **`logVol (x · O_v) = log ‖x‖_v`** (normalisation `μ(O_v) = 1`, Mathlib's `‖·‖_v`). -/
theorem logVol_adicCompletion (g : Kvˣ) :
    logVol Kv ((g : Kv) • closedBall (0 : Kv) 1) = Real.log ‖(g : Kv)‖ := by
  rw [logVol_smul_unitBall, distribHaarChar_adicCompletion]

/-- The factor `c_L` of the scaling law is `1` for `L = K_v`, whatever `h₀` with `‖h₀‖ ≠ 1`. -/
theorem haarExp_adicCompletion {h₀ : Kvˣ} (hh₀ : ‖(h₀ : Kv)‖ ≠ 1) : haarExp h₀ = 1 := by
  have hl : Real.log ‖(h₀ : Kv)‖ ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.1 h with h | h | h
    · exact h₀.ne_zero (norm_eq_zero.1 h)
    · exact hh₀ h
    · linarith [norm_nonneg (h₀ : Kv)]
  rw [haarExp, distribHaarChar_adicCompletion, div_self hl]

end Modulus

/-! ### The local fields `K_v`, `v ∈ V^non`, of the D-data -/

variable {D : InitialThetaData.{0}}
  [∀ w : FinitePlace (Fmod D), MeasurableSpace (Kfin D w)]
  [∀ w : FinitePlace (Fmod D), BorelSpace (Kfin D w)]

/-- **`c_v = 1`** at every `v ∈ V^non`: the Haar scaling factor of `ModFrob/Haar.lean` is `1` for
Mathlib's normalised `‖·‖_v`. -/
theorem cV_eq_one (w : FinitePlace (Fmod D)) : cV w = 1 :=
  haarExp_adicCompletion (D.V.sectFin w).maximalIdeal (norm_unif_lt_one w).ne

/-- **IUT III, Proposition 3.9 (iii) at `V^non`, with the global weights**: for an object `J` of
`F^⊛_mod` of the datum (c),
`deg J = Σ_{v ∈ V^non} weight_v · logVol_v(J_v) + Σ_{v ∈ V^arc} weight_v · log r_v(J)`,
where `logVol_v` is the Haar log-volume of `K_v` normalised by `logVol_v(O_{K_v}) = 0`. This is
`deg_eq_logVol` with `c_v = 1` (`cV_eq_one`). -/
theorem deg_eq_logVol_weight (P : Input D) (J : IdFrob (MD D P)) :
    IdObj.deg (weight D) J =
      (J.logRad.support.preimage Sum.inl Sum.inl_injective.injOn).sum
          (fun w => weight D (.inl w) * logVol (Kfin D w) (J.J (.inl w))) +
        ∑ w : InfinitePlace (Fmod D), weight D (.inr w) * Real.log (J.rad (.inr w)) := by
  rw [deg_eq_logVol]
  simp only [cV_eq_one, div_one]

end Iut.Multiradial.ModFrob
