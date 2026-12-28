/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# `⋂_N (L^×)^N = 1` for finite extensions `L` of `ℚ_p` (WP-KUMINJ)

The elementary fact behind the injectivity of the Kummer map of a `p`-adic field: an element
`a ≠ 0` of a finite extension `L` of `ℚ_p` which is an `N`-th power in `L` for every `N ≥ 1` is
`1`. Proved here for an abstract field, without any input from IUT.

* `Iut.Util.eq_one_of_forall_pow_eq_of_proper`: in a normed field `E` with ultrametric norm,
  compact closed balls (`ProperSpace`) and `‖p‖ < 1` for some natural number `p ≠ 0`.
  Proof: (1) the open unit ball is closed, hence compact, so `‖·‖` has a maximum `r < 1` on it;
  hence `‖a‖ = 1` (else `‖a‖^{1/N}` would lie strictly between `r` and `1`). (2) The closed unit
  ball is covered by finitely many (`K`) balls of radius `ε < 1`; by pigeonhole every `β` with
  `‖β‖ = 1` has `‖β^{K!} − 1‖ < ε`. (3) `‖x^p − 1‖ ≤ ‖x − 1‖ · max(‖p‖, ‖x − 1‖)`
  (`x^p − 1 = (x − 1)·(p + ∑_{i<p} (x^i − 1))`), so `‖x^{p^n} − 1‖ ≤ c^n ε` with
  `c = max(‖p‖, ε) < 1`. Writing `a = (β^{K!})^{p^n}` for every `n` gives `a = 1`.
* `Iut.Util.eq_one_of_forall_pow_eq_of_padic`: every field `L` finite-dimensional over `ℚ_p`
  (through an embedding `L → \bar{ℚ}_p`, whose image is proper for the spectral norm).
-/

namespace Iut.Util

open Metric

section Normed

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

/-- `‖x^n − 1‖ ≤ ‖x − 1‖` for `‖x‖ ≤ 1`. -/
lemma norm_pow_sub_one_le {x : E} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

/-- **`‖x^p − 1‖ ≤ ‖x − 1‖ · max(‖p‖, ‖x − 1‖)`** for `‖x‖ ≤ 1`. -/
lemma norm_pow_sub_one_le_mul {x : E} (hx : ‖x‖ ≤ 1) (p : ℕ) :
    ‖x ^ p - 1‖ ≤ ‖x - 1‖ * max ‖(p : E)‖ ‖x - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have e : ∑ i ∈ Finset.range p, x ^ i = (p : E) + ∑ i ∈ Finset.range p, (x ^ i - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl ?_)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    fun i _ => norm_pow_sub_one_le hx i

/-- Iterating `norm_pow_sub_one_le_mul`: `‖x^{p^n} − 1‖ ≤ c^n ε` if `‖x − 1‖ ≤ ε ≤ 1` and
`max(‖p‖, ε) ≤ c`. -/
lemma norm_pow_pow_sub_one_le {x : E} {ε c : ℝ} (p : ℕ) (hx : ‖x - 1‖ ≤ ε) (hε : ε < 1)
    (hc : max ‖(p : E)‖ ε ≤ c) (hc1 : c ≤ 1) (n : ℕ) : ‖x ^ p ^ n - 1‖ ≤ c ^ n * ε := by
  have hx1 : ∀ y : E, ‖y - 1‖ < 1 → ‖y‖ ≤ 1 := fun y hy => by
    have := IsUltrametricDist.norm_add_le_max (y - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le hy.le le_rfl)
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have hc0 : 0 ≤ c := (norm_nonneg _).trans ((le_max_left _ _).trans hc)
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans hx
    have hlt : ‖x ^ p ^ n - 1‖ ≤ ε :=
      ih.trans (mul_le_of_le_one_left hε0 (pow_le_one₀ hc0 hc1))
    rw [pow_succ, pow_mul]
    refine (norm_pow_sub_one_le_mul (hx1 _ (hlt.trans_lt hε)) p).trans ?_
    calc ‖x ^ p ^ n - 1‖ * max ‖(p : E)‖ ‖x ^ p ^ n - 1‖ ≤ (c ^ n * ε) * c :=
          mul_le_mul ih ((max_le_max le_rfl hlt).trans hc)
            (le_max_left _ _ |>.trans' (norm_nonneg _)) (mul_nonneg (pow_nonneg hc0 _) hε0)
      _ = c ^ (n + 1) * ε := by ring

variable [ProperSpace E]

/-- **The norms `< 1` are bounded away from `1`**: the open unit ball is closed (ultrametric),
hence compact, so the norm attains a maximum `r < 1` on it. -/
lemma exists_norm_le_of_norm_lt_one : ∃ r < 1, ∀ x : E, ‖x‖ < 1 → ‖x‖ ≤ r := by
  have hK : IsCompact (ball (0 : E) 1) :=
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset (IsUltrametricDist.isClosed_ball 0 1)
      ball_subset_closedBall
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn ⟨0, mem_ball_self one_pos⟩
    continuous_norm.continuousOn
  refine ⟨‖x₀‖, by simpa using hx₀, fun x hx => ?_⟩
  exact hmax (show x ∈ ball (0 : E) 1 by simpa using hx)

/-- **Pigeonhole on the unit sphere**: for `ε > 0` there is `M ≥ 1` with `‖β^M − 1‖ < ε` for all
`‖β‖ = 1` (finitely many `ε`-balls cover the compact closed unit ball). -/
lemma exists_pow_norm_sub_one_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ β : E, ‖β‖ = 1 → ‖β ^ M - 1‖ < ε := by
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E) 1) hε
  haveI := htf.fintype
  refine ⟨(Fintype.card t).factorial, Nat.factorial_pos _, fun β hβ => ?_⟩
  have hmem : ∀ i : ℕ, β ^ i ∈ closedBall (0 : E) 1 := fun i => by
    rw [mem_closedBall_zero_iff, norm_pow, hβ, one_pow]
  have hc : ∀ i : ℕ, ∃ z : t, β ^ i ∈ ball (z : E) ε := fun i => by
    obtain ⟨z, hz, hβz⟩ := Set.mem_iUnion₂.1 (hcov (hmem i))
    exact ⟨⟨z, hz⟩, hβz⟩
  choose f hf using hc
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card t + 1) => f i) (by simp)
  -- `‖β^i − β^j‖ < ε`
  have hd : ‖β ^ (i : ℕ) - β ^ (j : ℕ)‖ < ε := by
    have h1 := hf i
    have h2 := hf j
    rw [hfij] at h1
    rw [mem_ball, dist_eq_norm] at h1 h2
    have := IsUltrametricDist.norm_add_le_max (β ^ (i : ℕ) - f j) (f j - β ^ (j : ℕ))
    rw [sub_add_sub_cancel, ← norm_neg ((f j : E) - _), neg_sub] at this
    exact this.trans_lt (max_lt h1 h2)
  -- reduce to `i < j`
  have key : ∀ a b : ℕ, a < b → b ≤ Fintype.card t → ‖β ^ a - β ^ b‖ < ε →
      ‖β ^ (Fintype.card t).factorial - 1‖ < ε := fun a b hab hb h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have hm : β ^ (a + m + 1) - β ^ a = β ^ a * (β ^ (m + 1) - 1) := by ring
    rw [← norm_neg, neg_sub, hm, norm_mul, norm_pow, hβ, one_pow, one_mul] at h
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.succ_pos m) (by omega : m + 1 ≤ Fintype.card t)
    rw [hq, pow_mul]
    refine (norm_pow_sub_one_le ?_ q).trans_lt h
    rw [norm_pow, hβ, one_pow]
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
  · exact key _ _ h (Nat.lt_succ_iff.1 j.2) hd
  · rw [← norm_neg, neg_sub] at hd
    exact key _ _ h (Nat.lt_succ_iff.1 i.2) hd

/-- If `a ≠ 0` is an `N`-th power for every `N ≥ 1`, then `1 ≤ ‖a‖`. -/
lemma one_le_norm_of_forall_pow_eq {a : E} (ha : a ≠ 0)
    (h : ∀ N : ℕ, 0 < N → ∃ β : E, β ^ N = a) : 1 ≤ ‖a‖ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr1, hr⟩ := exists_norm_le_of_norm_lt_one (E := E)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 ha) hr1
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h0
    · rw [pow_zero] at hN
      exact absurd (hN.trans hlt) (lt_irrefl _)
    · exact h0
  obtain ⟨β, rfl⟩ := h N hN0
  rw [norm_pow] at hlt hN
  have hβ : ‖β‖ < 1 := by
    by_contra hb
    push Not at hb
    exact absurd (one_le_pow₀ hb) (not_le.2 hlt)
  exact absurd (pow_le_pow_left₀ (norm_nonneg _) (hr β hβ) N) (not_le.2 hN)

/-- **`⋂_N (E^×)^N = 1`** in a normed field with ultrametric norm, compact closed balls and
`‖p‖ < 1` for a natural number `p ≠ 0` (**proved**; see the module docstring). -/
theorem eq_one_of_forall_pow_eq_of_proper (p : ℕ) (hp0 : p ≠ 0) (hp : ‖(p : E)‖ < 1) {a : E}
    (ha : a ≠ 0) (h : ∀ N : ℕ, 0 < N → ∃ β : E, β ^ N = a) : a = 1 := by
  -- `‖a‖ = 1`
  have h1 := one_le_norm_of_forall_pow_eq ha h
  have h2 : 1 ≤ ‖a⁻¹‖ := one_le_norm_of_forall_pow_eq (inv_ne_zero ha) fun N hN => by
    obtain ⟨β, hβ⟩ := h N hN
    exact ⟨β⁻¹, by rw [inv_pow, hβ]⟩
  rw [norm_inv] at h2
  have hna : ‖a‖ = 1 := le_antisymm (by
    by_contra hc
    push Not at hc
    exact absurd h2 (not_le.2 (inv_lt_one_of_one_lt₀ hc))) h1
  -- the estimate
  set ε : ℝ := 1 / 2
  have hε : 0 < ε := by norm_num
  have hε1 : ε < 1 := by norm_num
  obtain ⟨M, hM, hMβ⟩ := exists_pow_norm_sub_one_lt (E := E) hε
  set c : ℝ := max ‖(p : E)‖ ε
  have hc1 : c < 1 := max_lt hp hε1
  have hbound : ∀ n : ℕ, ‖a - 1‖ ≤ c ^ n * ε := fun n => by
    obtain ⟨β, hβ⟩ := h (M * p ^ n) (Nat.mul_pos hM (pow_pos (Nat.pos_of_ne_zero hp0) n))
    have hβ1 : ‖β‖ = 1 := by
      have := congrArg norm hβ
      rw [norm_pow, hna] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
        (Nat.mul_pos hM (pow_pos (Nat.pos_of_ne_zero hp0) n)).ne').1 this
    rw [← hβ, pow_mul]
    exact norm_pow_pow_sub_one_le p (hMβ β hβ1).le hε1 le_rfl hc1.le n
  by_contra hne
  have hpos : 0 < ‖a - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hc1
  have := hbound n
  have : c ^ n * ε ≤ c ^ n := mul_le_of_le_one_right
    (pow_nonneg ((norm_nonneg _).trans (le_max_left _ _)) n) hε1.le
  linarith

end Normed

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- `‖p‖ < 1` in an intermediate field of `\bar{ℚ}_p / ℚ_p`. -/
lemma norm_natCast_p_lt_one (L : IntermediateField ℚ_[p] (PadicAlgCl p)) : ‖(p : L)‖ < 1 := by
  have e : ((p : L) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by
    simp
  change ‖((p : L) : PadicAlgCl p)‖ < 1
  rw [e, norm_algebraMap']
  exact Padic.norm_p_lt_one

/-- **`⋂_N (L^×)^N = 1` for every field `L` finite-dimensional over `ℚ_p`** (**proved**): embed
`L` into `\bar{ℚ}_p`; the image is a finite-dimensional normed `ℚ_p`-space, hence proper, and
`eq_one_of_forall_pow_eq_of_proper` applies. -/
theorem eq_one_of_forall_pow_eq_of_padic {L : Type*} [Field L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] {a : L} (ha : a ≠ 0) (h : ∀ N : ℕ, 0 < N → ∃ β : L, β ^ N = a) :
    a = 1 := by
  let ι : L →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  let F : IntermediateField ℚ_[p] (PadicAlgCl p) := ι.fieldRange
  let e : L ≃ₐ[ℚ_[p]] F := AlgEquiv.ofInjectiveField ι
  haveI : FiniteDimensional ℚ_[p] F := LinearEquiv.finiteDimensional e.toLinearEquiv
  haveI : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  have key : e a = 1 := eq_one_of_forall_pow_eq_of_proper (E := F) p (Fact.out : p.Prime).ne_zero
    (norm_natCast_p_lt_one p F) (by simpa using ha) fun N hN => by
      obtain ⟨β, hβ⟩ := h N hN
      exact ⟨e β, by rw [← map_pow, hβ]⟩
  simpa using congrArg e.symm key

end Padic

end Iut.Util
