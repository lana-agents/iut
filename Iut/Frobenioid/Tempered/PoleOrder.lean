/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Rational orders at a valuation subring relative to an element `T ∉ V` (WP-H2d)

Let `V` be a valuation subring of a field `L` and `T ∈ L` with `T ∉ V` (a "pole" of `V`). If an
element `u ≠ 0` satisfies a nonzero polynomial equation whose coefficients have values in
`v(T)^ℤ`, then some power of `v(u)` lies in `v(T)^ℤ` (`exists_val_pow_eq`: among the terms
`c_i u^i` two have the same value, otherwise the largest would dominate the sum). This defines the
**rational order of `u` relative to `T`**,

  `ordT V T u = −m/n`  for any `n > 0`, `m` with `v(u)^n = v(T)^m`,

which is well defined (`ordT_eq`, since `v(T) > 1` has no torsion) and additive (`ordT_mul`). It is
normalised by `ordT(T) = −1`. In the application (`GaloisFieldPrimes.lean`), `T = t` is the
coordinate whose poles are the cusps, `V` is a place of the function field of all finite étale
coverings over a cusp, and `ordT` is the order at the cusp normalised by `ord(1/t) = 1`.

Everything here is elementary valuation theory; there is no hypothesis about IUT objects.
-/

namespace Iut.Frobenioid.PoleOrder

open Polynomial

variable {L : Type*} [Field L] (V : ValuationSubring L) (T : L)

/-- `v(u)^n = v(T)^m`, in ring-theoretic form: `u^n T^{−m}` is a unit of `V`. -/
def Rel (u : L) (n : ℕ) (m : ℤ) : Prop :=
  u ^ n * T ^ (-m) ∈ V ∧ (u ^ n * T ^ (-m))⁻¹ ∈ V

variable {V T}

lemma val_eq_one_iff {x : L} (hx : x ≠ 0) : V.valuation x = 1 ↔ x ∈ V ∧ x⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀]
  have h0 : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 (by
      have := inv_le_one₀ (zero_lt_iff.2 h0) |>.1 h2
      exact this)

lemma rel_iff (hT : T ≠ 0) {u : L} (hu : u ≠ 0) (n : ℕ) (m : ℤ) :
    Rel V T u n m ↔ V.valuation u ^ n = V.valuation T ^ m := by
  have hx : u ^ n * T ^ (-m) ≠ 0 := mul_ne_zero (pow_ne_zero _ hu) (zpow_ne_zero _ hT)
  rw [Rel, ← val_eq_one_iff hx, map_mul, map_pow, map_zpow₀, zpow_neg]
  have hT' : V.valuation T ^ m ≠ 0 := zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 hT)
  constructor
  · intro h
    have := congrArg (· * V.valuation T ^ m) h
    simpa [hT'] using this
  · intro h
    rw [h, mul_inv_cancel₀ hT']

lemma one_lt_val (hT : T ∉ V) : 1 < V.valuation T := by
  rw [← not_le, V.valuation_le_one_iff]; exact hT

/-- **Some power of `v(u)` is a power of `v(T)`**, for `u ≠ 0` a root of a nonzero polynomial
whose nonzero coefficients have values in `v(T)^ℤ`. -/
theorem exists_val_pow_eq (hT : T ∉ V) {S : Set L}
    (hS : ∀ f ∈ S, f ≠ 0 → ∃ e : ℤ, V.valuation f = V.valuation T ^ e)
    {u : L} (hu : u ≠ 0) {p : L[X]} (hp : p ≠ 0) (hpS : ∀ i, p.coeff i ∈ S)
    (hpu : p.eval u = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, V.valuation u ^ n = V.valuation T ^ m := by
  classical
  set v := V.valuation
  have hvu : v u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  have hT0 : T ≠ 0 := fun h => hT (h ▸ V.zero_mem)
  have hvT : v T ≠ 0 := (Valuation.ne_zero_iff _).2 hT0
  by_contra hne
  push Not at hne
  let f : ℕ → L := fun i => p.coeff i * u ^ i
  have hdist : ∀ i ∈ p.support, ∀ j ∈ p.support, v (f i) = v (f j) → i = j := by
    intro i hi j hj hij
    by_contra hij'
    -- wlog `i < j`
    have key : ∀ a b : ℕ, a ∈ p.support → b ∈ p.support → a < b → v (f a) = v (f b) → False := by
      intro a b ha hb hab he
      obtain ⟨ea, hea⟩ := hS _ (hpS a) (mem_support_iff.1 ha)
      obtain ⟨eb, heb⟩ := hS _ (hpS b) (mem_support_iff.1 hb)
      apply hne (b - a) (by omega) (ea - eb)
      simp only [f, map_mul, map_pow] at he
      rw [hea, heb, show b = a + (b - a) by omega, pow_add] at he
      have hva : v u ^ a ≠ 0 := pow_ne_zero _ hvu
      have he' : v T ^ ea = v T ^ eb * v u ^ (b - a) :=
        mul_right_cancel₀ hva (he.trans (by rw [mul_comm (v u ^ a), ← mul_assoc]))
      rw [zpow_sub₀ hvT, he', mul_div_cancel_left₀ _ (zpow_ne_zero _ hvT)]
    rcases lt_or_gt_of_ne hij' with h | h
    · exact key i j hi hj h hij
    · exact key j i hj hi h hij.symm
  have hne_s : p.support.Nonempty := Finset.nonempty_of_ne_empty (by
    rwa [Ne, support_eq_empty])
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image p.support (fun i => v (f i)) hne_s
  have hsum : v (∑ i ∈ p.support, f i) = v (f j) :=
    Valuation.map_sum_eq_of_lt v hj fun i hi => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (hmax i hi.1) fun he => hi.2 (hdist i hi.1 j hj he)
  have heval : ∑ i ∈ p.support, f i = p.eval u := by
    rw [eval_eq_sum, Polynomial.sum_def]
  rw [heval, hpu, map_zero] at hsum
  have : f j ≠ 0 := mul_ne_zero (mem_support_iff.1 hj) (pow_ne_zero _ hu)
  exact this ((Valuation.zero_iff _).1 hsum.symm)

/-- **The value of a polynomial in `T` with coefficients of value `1`** is `v(T)^{deg}`. -/
theorem val_eval₂ {k : Type*} [Field k] (hT : T ∉ V) (c : k →+* L) (hc : ∀ a, c a ∈ V)
    {r : k[X]} (hr : r ≠ 0) : V.valuation (r.eval₂ c T) = V.valuation T ^ r.natDegree := by
  classical
  set v := V.valuation
  have hc1 : ∀ a : k, a ≠ 0 → v (c a) = 1 := fun a ha => by
    have hca : c a ≠ 0 := (map_ne_zero c).2 ha
    refine (val_eq_one_iff hca).2 ⟨hc a, ?_⟩
    rw [← map_inv₀]; exact hc _
  have hT1 := one_lt_val hT
  rw [eval₂_eq_sum_range]
  rw [Valuation.map_sum_eq_of_lt v (j := r.natDegree) (Finset.self_mem_range_succ _)]
  · rw [map_mul, map_pow, show r.coeff r.natDegree = r.leadingCoeff from rfl,
      hc1 _ (leadingCoeff_ne_zero.2 hr), one_mul]
  · intro i hi
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hi
    have hi' : i < r.natDegree := by omega
    rw [map_mul, map_pow, map_mul, map_pow, show r.coeff r.natDegree = r.leadingCoeff from rfl,
      hc1 _ (leadingCoeff_ne_zero.2 hr), one_mul]
    calc v (c (r.coeff i)) * v T ^ i ≤ 1 * v T ^ i := by
          gcongr; exact (V.valuation_le_one_iff _).2 (hc _)
      _ = v T ^ i := one_mul _
      _ < v T ^ r.natDegree := pow_lt_pow_right₀ hT1 hi'

/-! ### The rational order -/

open Classical in
/-- **The rational order relative to `T`**: `−m/n` for some `n > 0`, `m` with `v(u)^n = v(T)^m`
(`0` if there is none). -/
noncomputable def ordT (V : ValuationSubring L) (T u : L) : ℚ :=
  if h : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, Rel V T u n m then
    -((h.choose_spec.2.choose : ℚ) / (h.choose : ℚ))
  else 0

/-- Uniqueness: two relations give the same ratio. -/
lemma ratio_eq (hT : T ∉ V) {u : L} (hu : u ≠ 0) {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    {m m' : ℤ} (h : Rel V T u n m) (h' : Rel V T u n' m') : (m : ℚ) / n = m' / n' := by
  have hT0 : T ≠ 0 := fun e => hT (e ▸ V.zero_mem)
  rw [rel_iff hT0 hu] at h h'
  have e : V.valuation T ^ (m * n') = V.valuation T ^ (m' * n) := by
    rw [zpow_mul, zpow_mul, ← h, ← h', zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul,
      mul_comm n n']
  have hm := zpow_right_injective₀ (lt_trans zero_lt_one (one_lt_val hT))
    (ne_of_gt (one_lt_val hT)) e
  rw [div_eq_div_iff (by exact_mod_cast hn.ne') (by exact_mod_cast hn'.ne')]
  exact_mod_cast hm

lemma ordT_eq (hT : T ∉ V) {u : L} (hu : u ≠ 0) {n : ℕ} (hn : 0 < n) {m : ℤ}
    (h : Rel V T u n m) : ordT V T u = -((m : ℚ) / n) := by
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, Rel V T u n m := ⟨n, hn, m, h⟩
  rw [ordT, dif_pos hex, ratio_eq hT hu hex.choose_spec.1 hn hex.choose_spec.2.choose_spec h]

lemma rel_mul (hT : T ∉ V) {u w : L} (hu : u ≠ 0) (hw : w ≠ 0) {n n' : ℕ} {m m' : ℤ}
    (h : Rel V T u n m) (h' : Rel V T w n' m') : Rel V T (u * w) (n * n') (m * n' + m' * n) := by
  have hT0 : T ≠ 0 := fun e => hT (e ▸ V.zero_mem)
  rw [rel_iff hT0 hu] at h
  rw [rel_iff hT0 hw] at h'
  rw [rel_iff hT0 (mul_ne_zero hu hw), map_mul, mul_pow,
    zpow_add₀ ((Valuation.ne_zero_iff _).2 hT0), zpow_mul, zpow_mul, ← h, ← h', zpow_natCast,
    zpow_natCast, ← pow_mul, ← pow_mul, mul_comm n n']

/-- **The rational order is additive**, given that both orders exist. -/
lemma ordT_mul (hT : T ∉ V) {u w : L} (hu : u ≠ 0) (hw : w ≠ 0)
    (hu' : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, Rel V T u n m)
    (hw' : ∃ n : ℕ, 0 < n ∧ ∃ m : ℤ, Rel V T w n m) :
    ordT V T (u * w) = ordT V T u + ordT V T w := by
  obtain ⟨n, hn, m, h⟩ := hu'
  obtain ⟨n', hn', m', h'⟩ := hw'
  rw [ordT_eq hT hu hn h, ordT_eq hT hw hn' h',
    ordT_eq hT (mul_ne_zero hu hw) (Nat.mul_pos hn hn') (rel_mul hT hu hw h h')]
  have h1 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (n' : ℚ) ≠ 0 := by exact_mod_cast hn'.ne'
  push_cast
  field_simp
  ring

/-- `ordT` is invariant under ring isomorphisms fixing `T`. -/
lemma rel_comap (σ : L ≃+* L) (hσ : σ T = T) (u : L) (n : ℕ) (m : ℤ) :
    Rel (V.comap (σ.symm : L →+* L)) T (σ u) n m ↔ Rel V T u n m := by
  have e : (σ.symm : L →+* L) (σ u ^ n * T ^ (-m)) = u ^ n * T ^ (-m) := by
    rw [map_mul, map_pow, map_zpow₀]
    simp only [RingHom.coe_coe, RingEquiv.symm_apply_apply]
    rw [show σ.symm T = T from σ.symm_apply_eq.mpr hσ.symm]
  simp only [Rel, ValuationSubring.mem_comap, map_inv₀, e]

end Iut.Frobenioid.PoleOrder
