/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaValues

/-!
# The value `Θ̈(√−1)` is a unit (MR30 Phase I, WP-DV2)

[EtTh] Def. 1.9 (ii) (`references/etth.txt` l.1527–1531) refers to "the unique value `∈ O^×_K`
[cf. the value at `√−1` of the series representation of `Θ̈` given in Proposition 1.4; Proposition
1.4, (ii)]": the value of the étale theta function at `√−1` is a unit of `O_K`. This file proves
this for the project's `etaleTheta` (`Theta.lean`: `Θ̈(U) = U·θ(−U²)` with `tate-curves-theta`'s
series `θ(u) = ∑_{n ∈ ℤ} q^{n(n+1)/2} u^n`), when `‖2‖ = 1`:

* `norm_theta_one`: `‖θ(1)‖ = 1`. Proof: the terms `n = 0` and `n = −1` of
  `θ(1) = ∑ q^{n(n+1)/2}` are `1`, all other exponents are `≥ 1`, so
  `θ(1) = 2 + R` with `‖R‖ ≤ ‖q‖ < 1` (ultrametric bound for the `tsum`), and `‖2‖ = 1`.
* `norm_etaleTheta_sqrtNeg`: `‖Θ̈(i)‖ = 1` for `i² = −1` (`Θ̈(i) = i·θ(1)`, `‖i‖ = 1`).

Inputs: a complete ultrametric normed field `K` with `‖2‖ = 1` (odd residue characteristic; at
`v ∈ V^bad` this is `norm_two_Kv`), a Tate parameter `q`, and `i ∈ K` with `i² = −1`. Nothing else.
-/

noncomputable section

namespace Iut.EtaleTheta

open TateCurvesTheta TateCurvesTheta.TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  (t : TateParameter K)

/-- The triangular exponent `n(n+1)/2` is `≥ 1` away from `n = 0, −1`. -/
lemma one_le_thetaExp {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ -1) : 1 ≤ thetaExp n := by
  have h := two_mul_thetaExp n
  have : 2 ≤ n * (n + 1) := by
    rcases lt_or_gt_of_ne h0 with hn | hn
    · have : n ≤ -2 := by omega
      nlinarith
    · nlinarith
  omega

/-- **`‖θ(1)‖ = 1`** when `‖2‖ = 1` (see the module docstring). -/
theorem norm_theta_one (h2 : ‖(2 : K)‖ = 1) : ‖t.theta 1‖ = 1 := by
  set f : ℤ → K := t.thetaTerm 1 with hf
  have hfs : Summable f := t.thetaTerm_summable 1
  have hfn : ∀ n, f n = (t.q : K) ^ thetaExp n := fun n => by
    simp [hf, thetaTerm]
  set g : ℤ → K := fun n => if n = 0 then 0 else f n with hg
  have hgs : Summable g := by
    have e : g = Function.update f 0 0 := by
      funext n
      by_cases hn : n = 0 <;> simp [hg, Function.update_apply, hn]
    rw [e]
    exact hfs.update 0 0
  set R : ℤ → K := fun n => if n = -1 then 0 else g n with hR
  have h1 : t.theta 1 = f 0 + (g (-1) + ∑' n, R n) := by
    rw [← hgs.tsum_eq_add_tsum_ite (-1), ← hfs.tsum_eq_add_tsum_ite 0]
    rfl
  have hf0 : f 0 = 1 := by rw [hfn]; simp [thetaExp]
  have hg1 : g (-1) = 1 := by
    simp only [hg, show (-1 : ℤ) ≠ 0 by norm_num, if_false]
    rw [hfn]
    simp [thetaExp]
  have hq0 : 0 ≤ ‖(t.q : K)‖ := norm_nonneg _
  have hRle : ‖∑' n, R n‖ ≤ ‖(t.q : K)‖ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hq0 fun n => ?_
    by_cases hn1 : n = -1
    · simp [hR, hn1]
    by_cases hn0 : n = 0
    · simp [hR, hg, hn0]
    simp only [hR, hg, hn1, hn0, if_false, hfn, norm_zpow]
    have he := one_le_thetaExp hn0 hn1
    calc ‖(t.q : K)‖ ^ thetaExp n ≤ ‖(t.q : K)‖ ^ (1 : ℤ) :=
          zpow_le_zpow_right_of_le_one₀ t.norm_q_pos t.norm_lt_one.le he
      _ = ‖(t.q : K)‖ := zpow_one _
  have hRlt : ‖∑' n, R n‖ < 1 := lt_of_le_of_lt hRle t.norm_lt_one
  rw [h1, hf0, hg1, ← add_assoc, one_add_one_eq_two]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h2]; exact hRlt.ne'), h2]
  exact max_eq_left hRlt.le

/-- **`‖Θ̈(i)‖ = 1`** for `i² = −1`, when `‖2‖ = 1` ([EtTh] Def. 1.9 (ii): the value at `√−1`
of the series of Prop. 1.4 lies in `O^×_K`). -/
theorem norm_etaleTheta_sqrtNeg (h2 : ‖(2 : K)‖ = 1) {i : Kˣ} (hi : i ^ 2 = -1) :
    ‖etaleTheta t i‖ = 1 := by
  have hi1 : -(i ^ 2) = 1 := by rw [hi, neg_neg]
  have hni : ‖(i : K)‖ = 1 := by
    have e : ‖(i : K)‖ ^ 2 = 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, hi, Units.val_neg, Units.val_one, norm_neg,
        norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e
  rw [etaleTheta_def, hi1, norm_mul, hni, norm_theta_one t h2, one_mul]

end Iut.EtaleTheta
