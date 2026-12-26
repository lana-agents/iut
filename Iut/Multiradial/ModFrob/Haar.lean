/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.ModFrob.Data
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-!
# Global degrees of `F^⊛_mod` by Haar log-volumes at `V^non` (IUT III, Prop 3.9 (iii); WP-MOD)

IUT III, Proposition 3.9 (iii) (`references/iut3.txt` l.6704–6736): "by adding the log-volumes of
(i) [all but finitely many of which are zero!] at the various `v_ℚ ∈ V_ℚ`, one obtains a global
log-volume `μ^log_{A,V_ℚ} : M(I^ℚ(^AF_{V_ℚ})) → ℝ` which is invariant with respect to
multiplication by elements of `(†M^⊛_mod)_α = (†M^⊛_MOD)_α ⊆ I^ℚ(^AF_{V_ℚ})` [...], and,
moreover, satisfies the following property concerning [the elements of `M(−)` determined by]
objects `J = {J_v}_{v∈V}` of `(†F^⊛_mod)_α`: the global log-volume `μ^log_{A,V_ℚ}(J)` is equal to
the degree of the arithmetic line bundle determined by `J` [...], relative to a suitable
normalization." The local log-volumes of (i) are "the `p_{v_ℚ}`-adic log-volume on each of the
direct summand `p_{v_ℚ}`-adic fields" ([AbsTopIII], Prop 5.7 (i)).

## Generic part (proved)

For a proper normed field `L` (e.g. a finite extension of `ℚ_p`; ultrametric only where stated)
with its Haar measure `addHaar`:

* `logVol L S = log (μ(S) / μ(O_L))` (normalised so that `logVol O_L = 0`, `O_L = closedBall 0 1`);
* **`logVol_smul_unitBall`**: `logVol (x · O_L) = log Δ(x)`, where `Δ = distribHaarChar L` is the
  Haar character of `L^×` acting on `L` (Mathlib); **`distribHaarChar_eq_of_norm_eq`**: `Δ(x)`
  depends only on `‖x‖`;
* **`log_distribHaarChar_eq`** (scaling law): if the norms of `L^×` are integral powers of some
  `q > 1` (discrete valuation) and `‖h₀‖ < 1`, then `log Δ(x) = c_L · log ‖x‖` with
  `c_L = log Δ(h₀) / log ‖h₀‖ > 0` (`haarExp_pos`). Hence `logVol (x · O_L) = c_L · log ‖x‖`.

## For the datum (c) (proved, no named hypothesis)

At `v ∈ V^non` over `w ∈ V_mod^non` (`K_v = Kfin D w`, `q = N(v)`, `h₀` a nonzero element of the
maximal ideal): **`deg_eq_logVol`**: for every object `J` of `F^⊛_mod` of the datum (c),

  `deg J = Σ_{v ∈ V^non} (weight_v / c_v) · logVol_v(J_v) + Σ_{v ∈ V^arc} weight_v · log r_v(J)`.

So the global degree of `J` (which agrees with that of its image in `F^⊛_MOD`, `thm311_i_c_degree`,
and is invariant under multiplication by `M^⊛_MOD`, by the product formula `productFormula_MD`) is
computed at `V^non` by the Haar log-volumes of the local fractional ideals `J_v ⊆ K_v`, with the
positive scalars `weight_v / c_v`, chosen place by place so that the identity holds. This is not
the single global normalisation of the text ("a suitable normalization"), and `c_v` is not computed
here. The real content of `deg_eq_logVol` is the Haar scaling law `logVol_v(x·O) = c_v · log ‖x‖`.
**`c_v` is computed in `ModFrob/HaarModulus.lean` (WP-P39): `c_v = 1`** (`cV_eq_one`), i.e. the
Haar modulus of `K_v` is Mathlib's normalised `‖·‖_v`. So the degree is
`Σ_{V^non} weight_v · logVol_v(J_v) + Σ_{V^arc} weight_v · log r_v(J)` (`deg_eq_logVol_weight`).

## Not done

* At `V^arc` the term is `weight_v · log r_v(J)` (the "radial log-volume" of `r_v · O_{K_v}` in the
  text's packet normalisation, i.e. by definition). The archimedean Haar computation is
  `ModFrob/HaarArc.lean` (WP-ARC2, `deg_eq_logVol_all`).
* The log-volumes here are those of the local fields `K_v`, not WP-A3's packet log-volumes
  `componentVol` of `Raw.volRun`. For the one-label packets (`j = 0`) the two are identified in
  `LogShell/PacketHaar.lean` (WP-P39): `componentVol (E(S)) = logVol_v(S) / [K_v : ℚ_p]`. For
  packets with several labels there is no such comparison with one `K_v`; product regions
  `Φ(∏ A_i)` are compared with the Haar measures of a factor in `LogShell/PacketProduct.lean`
  (WP-P39b).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.ModFrob

open MeasureTheory Metric NumberField Iut.HodgeTheater
open scoped Pointwise NNReal ENNReal

/-! ### Generic: the Haar character of a local field -/

section Generic

variable (L : Type*) [NormedField L] [ProperSpace L] [MeasurableSpace L] [BorelSpace L]

lemma units_smul_unitBall (u : Lˣ) :
    u • closedBall (0 : L) 1 = closedBall (0 : L) ‖(u : L)‖ := by
  rw [← smul_unitClosedBall]
  ext y
  simp only [Set.mem_smul_set, Units.smul_def]

lemma addHaar_unitBall_ne_zero : (Measure.addHaar : Measure L) (closedBall 0 1) ≠ 0 :=
  (lt_of_lt_of_le (isOpen_ball.measure_pos _ ⟨0, mem_ball_self one_pos⟩)
    (measure_mono ball_subset_closedBall)).ne'

lemma addHaar_closedBall_ne_top (r : ℝ) : (Measure.addHaar : Measure L) (closedBall 0 r) ≠ ⊤ :=
  (isCompact_closedBall _ _).measure_lt_top.ne

/-- `Δ(x) = μ(x · O_L) / μ(O_L)`. -/
lemma distribHaarChar_eq_div_unitBall (u : Lˣ) :
    (distribHaarChar L u : ℝ≥0∞) = (Measure.addHaar : Measure L) (closedBall 0 ‖(u : L)‖) /
      (Measure.addHaar : Measure L) (closedBall 0 1) := by
  rw [distribHaarChar_eq_div (addHaar_unitBall_ne_zero L) (addHaar_closedBall_ne_top L 1),
    units_smul_unitBall]

/-- **`Δ(x)` depends only on `‖x‖`.** -/
lemma distribHaarChar_eq_of_norm_eq {g h : Lˣ} (hgh : ‖(g : L)‖ = ‖(h : L)‖) :
    distribHaarChar L g = distribHaarChar L h := by
  apply ENNReal.coe_injective
  rw [distribHaarChar_eq_div_unitBall, distribHaarChar_eq_div_unitBall, hgh]

/-- **The normalised Haar log-volume** `log (μ(S) / μ(O_L))` (`μ = addHaar`). -/
def logVol (S : Set L) : ℝ :=
  Real.log (((Measure.addHaar : Measure L) S).toReal /
    ((Measure.addHaar : Measure L) (closedBall 0 1)).toReal)

lemma toReal_addHaar_unitBall_pos :
    0 < ((Measure.addHaar : Measure L) (closedBall 0 1)).toReal :=
  ENNReal.toReal_pos (addHaar_unitBall_ne_zero L) (addHaar_closedBall_ne_top L 1)

/-- **`logVol (x · O_L) = log Δ(x)`.** -/
theorem logVol_smul_unitBall (u : Lˣ) :
    logVol L ((u : L) • closedBall (0 : L) 1) = Real.log (distribHaarChar L u) := by
  have h := distribHaarChar_mul (Measure.addHaar : Measure L) u (closedBall (0 : L) 1)
  have hset : u • closedBall (0 : L) 1 = (u : L) • closedBall (0 : L) 1 := by
    ext y
    simp only [Set.mem_smul_set, Units.smul_def]
  rw [hset] at h
  unfold logVol
  rw [← h, ENNReal.toReal_mul, ENNReal.coe_toReal,
    mul_div_assoc, div_self (toReal_addHaar_unitBall_pos L).ne', mul_one]

variable {L}

/-- **The scaling law of the Haar character for a discrete valuation**: if all norms of `L^×` are
integral powers of `q > 1` and `‖h₀‖ ≠ 1`, then `log Δ(g) · log ‖h₀‖ = log Δ(h₀) · log ‖g‖`. -/
theorem log_distribHaarChar_mul {q : ℝ} (hq : 1 < q) (hval : ∀ g : Lˣ, ∃ n : ℤ, ‖(g : L)‖ = q ^ n)
    (h₀ g : Lˣ) :
    Real.log (distribHaarChar L g) * Real.log ‖(h₀ : L)‖ =
      Real.log (distribHaarChar L h₀) * Real.log ‖(g : L)‖ := by
  obtain ⟨n₀, hn₀⟩ := hval h₀
  obtain ⟨n, hn⟩ := hval g
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hnorm : ‖((g ^ n₀ : Lˣ) : L)‖ = ‖((h₀ ^ n : Lˣ) : L)‖ := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, norm_zpow, norm_zpow, hn, hn₀,
      ← zpow_mul, ← zpow_mul, mul_comm]
  have hchi := distribHaarChar_eq_of_norm_eq L hnorm
  rw [map_zpow, map_zpow] at hchi
  have hpos : ∀ x : Lˣ, (0 : ℝ) < distribHaarChar L x := fun x =>
    NNReal.coe_pos.2 distribHaarChar_pos
  have hlog := congrArg (fun t : ℝ≥0 => Real.log (t : ℝ)) hchi
  simp only [NNReal.coe_zpow, Real.log_zpow] at hlog
  rw [hn, hn₀, Real.log_zpow, Real.log_zpow]
  linear_combination (Real.log q) * hlog

/-- `c_L = log Δ(h₀) / log ‖h₀‖`. -/
def haarExp (h₀ : Lˣ) : ℝ := Real.log (distribHaarChar L h₀) / Real.log ‖(h₀ : L)‖

/-- **`log Δ(g) = c_L · log ‖g‖`** (discrete valuation, `‖h₀‖ ≠ 1`). -/
theorem log_distribHaarChar_eq {q : ℝ} (hq : 1 < q)
    (hval : ∀ g : Lˣ, ∃ n : ℤ, ‖(g : L)‖ = q ^ n) {h₀ : Lˣ} (hh₀ : ‖(h₀ : L)‖ ≠ 1) (g : Lˣ) :
    Real.log (distribHaarChar L g) = haarExp h₀ * Real.log ‖(g : L)‖ := by
  have hl : Real.log ‖(h₀ : L)‖ ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.1 h with h | h | h
    · exact h₀.ne_zero (norm_eq_zero.1 h)
    · exact hh₀ h
    · linarith [norm_nonneg (h₀ : L)]
  rw [haarExp, div_mul_eq_mul_div, eq_div_iff hl]
  exact log_distribHaarChar_mul hq hval h₀ g

/-- **`logVol (x · O_L) = c_L · log ‖x‖`.** -/
theorem logVol_smul_unitBall_eq {q : ℝ} (hq : 1 < q)
    (hval : ∀ g : Lˣ, ∃ n : ℤ, ‖(g : L)‖ = q ^ n) {h₀ : Lˣ} (hh₀ : ‖(h₀ : L)‖ ≠ 1) (g : Lˣ) :
    logVol L ((g : L) • closedBall (0 : L) 1) = haarExp h₀ * Real.log ‖(g : L)‖ := by
  rw [logVol_smul_unitBall, log_distribHaarChar_eq hq hval hh₀]

variable [IsUltrametricDist L]

/-- `Δ(h₀) < 1` for `‖h₀‖ < 1`: `h₀ · O_L ⊊ O_L` misses the open ball around `1`. -/
lemma distribHaarChar_lt_one {h₀ : Lˣ} (hh₀ : ‖(h₀ : L)‖ < 1) : distribHaarChar L h₀ < 1 := by
  have hsub : closedBall (0 : L) ‖(h₀ : L)‖ ∪ ball (1 : L) 1 ⊆ closedBall 0 1 := by
    rintro y (hy | hy)
    · exact closedBall_subset_closedBall hh₀.le hy
    · rw [mem_closedBall_zero_iff]
      rw [mem_ball, dist_eq_norm] at hy
      have := IsUltrametricDist.norm_add_le_max (y - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le hy.le le_rfl)
  have hdisj : Disjoint (closedBall (0 : L) ‖(h₀ : L)‖) (ball (1 : L) 1) := by
    rw [Set.disjoint_left]
    intro y hy hy'
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_ball, dist_eq_norm] at hy'
    have h1 : ‖(1 : L)‖ ≤ max ‖y‖ ‖1 - y‖ := by
      have := IsUltrametricDist.norm_add_le_max y (1 - y)
      rwa [add_sub_cancel] at this
    rw [norm_one, norm_sub_rev] at h1
    rcases le_max_iff.1 h1 with h | h
    · exact absurd (h.trans hy) (not_le.2 hh₀)
    · exact absurd h (not_le.2 hy')
  have hball : (Measure.addHaar : Measure L) (ball (1 : L) 1) ≠ 0 :=
    (isOpen_ball.measure_pos _ ⟨1, mem_ball_self one_pos⟩).ne'
  have hmeas := measure_mono (μ := (Measure.addHaar : Measure L)) hsub
  rw [measure_union hdisj measurableSet_ball] at hmeas
  have hlt : (Measure.addHaar : Measure L) (closedBall 0 ‖(h₀ : L)‖) <
      (Measure.addHaar : Measure L) (closedBall 0 1) :=
    lt_of_lt_of_le (ENNReal.lt_add_right (addHaar_closedBall_ne_top L _) hball) hmeas
  have h := distribHaarChar_eq_div_unitBall L h₀
  have hlt' : (distribHaarChar L h₀ : ℝ≥0∞) < 1 := by
    rw [h, ENNReal.div_lt_iff (Or.inl (addHaar_unitBall_ne_zero L))
      (Or.inl (addHaar_closedBall_ne_top L 1)), one_mul]
    exact hlt
  exact_mod_cast hlt'

/-- **`c_L > 0`** for `0 < ‖h₀‖ < 1`. -/
theorem haarExp_pos {h₀ : Lˣ} (hh₀ : ‖(h₀ : L)‖ < 1) : 0 < haarExp h₀ := by
  have h0 : (distribHaarChar L h₀ : ℝ) < 1 := by exact_mod_cast distribHaarChar_lt_one hh₀
  have h1 : Real.log (distribHaarChar L h₀) < 0 :=
    Real.log_neg (NNReal.coe_pos.2 distribHaarChar_pos) h0
  have h2 : Real.log ‖(h₀ : L)‖ < 0 := Real.log_neg (norm_pos_iff.2 h₀.ne_zero) hh₀
  exact div_pos_of_neg_of_neg h1 h2

end Generic

/-! ### The local fields `K_v`, `v ∈ V^non`, of the D-data -/

variable {D : InitialThetaData.{0}}

/-- **The norms of `K_v^×` are integral powers of `N(v)`** (`v` the place of `K` over `w`). -/
lemma norm_Kfin_eq_zpow (w : FinitePlace (Fmod D)) (g : (Kfin D w)ˣ) :
    ∃ n : ℤ, ‖(g : Kfin D w)‖ =
      (Ideal.absNorm (D.V.sectFin w).maximalIdeal.asIdeal : ℝ) ^ n := by
  have hv : Valued.v (g : Kfin D w) ≠ 0 := (Valuation.ne_zero_iff _).2 g.ne_zero
  refine ⟨WithZero.log (Valued.v (g : Kfin D w)), ?_⟩
  rw [FinitePlace.norm_def, toNNReal_eq_zpow_log _ hv, NNReal.coe_zpow]
  rfl

lemma one_lt_absNorm_sect (w : FinitePlace (Fmod D)) :
    (1 : ℝ) < (Ideal.absNorm (D.V.sectFin w).maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm (D.V.sectFin w).maximalIdeal

/-- An element of `K_v^×` of norm `< 1` (the image of a nonzero element of the prime of `𝓞_K`). -/
lemma exists_units_norm_lt_one (w : FinitePlace (Fmod D)) :
    ∃ h₀ : (Kfin D w)ˣ, ‖(h₀ : Kfin D w)‖ < 1 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (D.V.sectFin w).maximalIdeal.ne_bot
  have hx' : algebraMap (𝓞 D.Kt) D.Kt x ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)]
  have hne : FinitePlace.embedding (D.V.sectFin w).maximalIdeal (algebraMap (𝓞 D.Kt) D.Kt x) ≠ 0 :=
    (map_ne_zero _).2 hx'
  exact ⟨Units.mk0 _ hne,
    (FinitePlace.norm_lt_one_iff_mem (K := D.Kt) (v := (D.V.sectFin w).maximalIdeal) (x := x)).2 hx⟩

/-- A chosen `h₀ ∈ K_v^×` with `‖h₀‖ < 1`. -/
def unif (w : FinitePlace (Fmod D)) : (Kfin D w)ˣ := (exists_units_norm_lt_one w).choose

lemma norm_unif_lt_one (w : FinitePlace (Fmod D)) : ‖(unif w : Kfin D w)‖ < 1 :=
  (exists_units_norm_lt_one w).choose_spec

section Measure

variable [∀ w : FinitePlace (Fmod D), MeasurableSpace (Kfin D w)]
  [∀ w : FinitePlace (Fmod D), BorelSpace (Kfin D w)]

/-- **The Haar scaling factor `c_v > 0` of `K_v`, `v ∈ V^non`.** -/
def cV (w : FinitePlace (Fmod D)) : ℝ := haarExp (unif w)

lemma cV_pos (w : FinitePlace (Fmod D)) : 0 < cV w := haarExp_pos (norm_unif_lt_one w)

/-- **`logVol_v (x · O_{K_v}) = c_v · log ‖x‖`** at `v ∈ V^non`. -/
theorem logVol_Kfin (w : FinitePlace (Fmod D)) (g : (Kfin D w)ˣ) :
    logVol (Kfin D w) ((g : Kfin D w) • closedBall (0 : Kfin D w) 1) =
      cV w * Real.log ‖(g : Kfin D w)‖ :=
  logVol_smul_unitBall_eq (one_lt_absNorm_sect w) (norm_Kfin_eq_zpow w)
    (norm_unif_lt_one w).ne g

/-- The Haar log-volume of the local fractional ideal `J_v`, `v ∈ V^non`, of an object of
`F^⊛_mod`: `logVol_v(J_v) = c_v · log r_v(J)`. -/
theorem logVol_J (P : Input D) (J : IdFrob (MD D P)) (w : FinitePlace (Fmod D)) :
    logVol (Kfin D w) (J.J (.inl w)) = cV w * Real.log (J.rad (.inl w)) := by
  obtain ⟨x, hx⟩ := J.principal (.inl w)
  rw [hx, IdObj.rad_eq_norm J x hx]
  exact logVol_Kfin w x

/-- **IUT III, Proposition 3.9 (iii), the global degree by log-volumes, at `V^non`**: for an object
`J` of `F^⊛_mod` of the datum (c), `deg J` is the sum over `v ∈ V^non` of the Haar log-volumes of
the local fractional ideals `J_v ⊆ K_v`, with the positive scalars `weight_v / c_v` (chosen place
by place; `c_v` is not computed here), plus the archimedean terms `weight_v · log r_v(J)`. In fact
`c_v = 1` (`cV_eq_one`, `ModFrob/HaarModulus.lean`, WP-P39), see `deg_eq_logVol_weight`. -/
theorem deg_eq_logVol (P : Input D) (J : IdFrob (MD D P)) :
    IdObj.deg (weight D) J =
      (J.logRad.support.preimage Sum.inl Sum.inl_injective.injOn).sum
          (fun w => weight D (.inl w) / cV w * logVol (Kfin D w) (J.J (.inl w))) +
        ∑ w : InfinitePlace (Fmod D), weight D (.inr w) * Real.log (J.rad (.inr w)) := by
  have hsupp : J.logRad.support ⊆ (J.logRad.support.preimage Sum.inl
      Sum.inl_injective.injOn).disjSum Finset.univ := by
    rintro (w | w) hw
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_preimage.2 hw)
    · exact Finset.inr_mem_disjSum.2 (Finset.mem_univ _)
  rw [IdObj.deg, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => mul_zero _),
    Finset.sum_disjSum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [logVol_J, IdObj.logRad_apply, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _
    (cV_pos w).ne']

end Measure

end Iut.Multiradial.ModFrob
