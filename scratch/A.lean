import Iut.EtaleTheta.ThetaLevelQuot

open Polynomial

noncomputable section

namespace Iut.EtaleTheta

open CurvesJacobian.Cusp TateCurvesTheta TateParameter WeierstrassCurve.Affine

section Analytic

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]

/-- Two Tate points with the same `X`-coordinate: `U ≡ W^{±1}` modulo `q^ℤ`. -/
theorem exists_zpow_of_X_eq (h12 : (12 : K) ≠ 0) (h2 : ‖(2 : K)‖ = 1) (T : TateParameter K)
    [T.tateCurve.IsElliptic] {u w : Kˣ} (hu : OffOrbit T u) (hw : OffOrbit T w)
    (hX : T.X u = T.X w) :
    ∃ m : ℤ, (u : K) = (T.q : K) ^ m * (w : K) ∨ (u : K) = (T.q : K) ^ m * ((w⁻¹ : Kˣ) : K) := by
  have E1 := (WeierstrassCurve.Affine.equation_iff _ _).mp (tateEquation h12 hu)
  have E2 := (WeierstrassCurve.Affine.equation_iff _ _).mp (tateEquation h12 hw)
  simp only [tateCurve_a₁, tateCurve_a₂, tateCurve_a₃] at E1 E2
  rw [hX] at E1
  have hfac : (T.Y u - T.Y w) * (T.Y u + T.Y w + T.X w) = 0 := by
    linear_combination E1 - E2
  rcases mul_eq_zero.mp hfac with h | h
  · obtain ⟨m, hm⟩ := exists_zpow_of_coords_eq h12 h2 hu hw hX (sub_eq_zero.mp h)
    exact ⟨m, Or.inl hm⟩
  · obtain ⟨m, hm⟩ := exists_zpow_of_coords_eq h12 h2 hu (offOrbit_inv T hw)
      (by rw [T.X_inv hw, hX]) (by rw [T.Y_inv hw]; linear_combination h)
    exact ⟨m, Or.inr hm⟩

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem two_pow_ne_one {b : ℕ} (hb : 0 < b) : (2 : K) ^ b ≠ 1 := by
  intro h
  have h' : ((2 ^ b : ℕ) : K) = ((1 : ℕ) : K) := by push_cast; exact h
  have := Nat.cast_injective h'
  have h2 : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right two_pos hb
  omega

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] in
theorem eq_of_norm_one_of_eq_zpow' (T : TateParameter K) {u v : K} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) {m : ℤ} (h : u = (T.q : K) ^ m * v) : m = 0 := by
  have hq0 : (0 : ℝ) < ‖(T.q : K)‖ := norm_pos_iff.2 T.q.ne_zero
  have hnorm : ‖(T.q : K)‖ ^ m = 1 := by
    have := congrArg norm h
    rwa [norm_mul, norm_zpow, hu, hv, mul_one, eq_comm] at this
  exact (zpow_eq_one_iff_right₀ hq0.le T.norm_lt_one.ne).1 hnorm

/-- The units `2, 4, 8` (norm `1` when `‖2‖ = 1`). -/
def twoPow (h2 : ‖(2 : K)‖ = 1) (a : ℕ) : Kˣ :=
  Units.mk0 ((2 : K) ^ a) (pow_ne_zero _ (by
    intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2))

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] in
theorem norm_twoPow (h2 : ‖(2 : K)‖ = 1) (a : ℕ) : ‖((twoPow h2 a : Kˣ) : K)‖ = 1 := by
  simp [twoPow, norm_pow, h2]

/-- **A unit of norm one avoiding the two classes `w^{±1} q^ℤ`**: one of `2, 4, 8`. -/
theorem exists_twoPow_avoid (h2 : ‖(2 : K)‖ = 1) (T : TateParameter K) (w : Kˣ) :
    ∃ a ∈ ({1, 2, 3} : Finset ℕ), ∀ m : ℤ,
      ((twoPow h2 a : Kˣ) : K) ≠ (T.q : K) ^ m * (w : K) ∧
      ((twoPow h2 a : Kˣ) : K) ≠ (T.q : K) ^ m * ((w⁻¹ : Kˣ) : K) := by
  by_contra hcon
  push_neg at hcon
  -- each of `2, 4, 8` is congruent to `w` or `w⁻¹`
  have key : ∀ a ∈ ({1, 2, 3} : Finset ℕ), ∃ m : ℤ, ∃ e : Bool,
      ((twoPow h2 a : Kˣ) : K) = (T.q : K) ^ m * (((if e then w else w⁻¹) : Kˣ) : K) := by
    intro a ha
    obtain ⟨m, hm⟩ := hcon a ha
    by_cases h : ((twoPow h2 a : Kˣ) : K) = (T.q : K) ^ m * (w : K)
    · exact ⟨m, true, by simpa using h⟩
    · exact ⟨m, false, by simpa using hm h⟩
  have hdist : ∀ a ∈ ({1, 2, 3} : Finset ℕ), ∀ b ∈ ({1, 2, 3} : Finset ℕ), a ≠ b →
      ∀ (m n : ℤ) (e : Bool),
        ((twoPow h2 a : Kˣ) : K) = (T.q : K) ^ m * (((if e then w else w⁻¹) : Kˣ) : K) →
        ((twoPow h2 b : Kˣ) : K) ≠ (T.q : K) ^ n * (((if e then w else w⁻¹) : Kˣ) : K) := by
    intro a ha b hb hab m n e hm hn
    set z : K := (((if e then w else w⁻¹) : Kˣ) : K)
    have hz : z ≠ 0 := Units.ne_zero _
    have hq : (T.q : K) ≠ 0 := T.q.ne_zero
    have e1 : ((twoPow h2 a : Kˣ) : K) = (T.q : K) ^ (m - n) * ((twoPow h2 b : Kˣ) : K) := by
      rw [hm, hn, ← mul_assoc, ← zpow_add₀ hq, sub_add_cancel]
    have h0 := eq_of_norm_one_of_eq_zpow' T (norm_twoPow h2 a) (norm_twoPow h2 b) e1
    rw [h0, zpow_zero, one_mul] at e1
    simp only [twoPow, Units.val_mk0] at e1
    have hab' : a < b ∨ b < a := lt_or_gt_of_ne hab
    rcases hab' with h | h
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [pow_add, pow_add, eq_comm, mul_assoc] at e1
      have := mul_left_cancel₀ (pow_ne_zero a (two_ne_zero : (2 : K) ≠ 0)) (e1.trans (mul_one _).symm)
      exact two_pow_ne_one (b := c + 1) c.succ_pos (by simpa [pow_succ] using this)
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [pow_add, pow_add, mul_assoc] at e1
      have := mul_left_cancel₀ (pow_ne_zero b (two_ne_zero : (2 : K) ≠ 0)) (e1.trans (mul_one _).symm)
      exact two_pow_ne_one (b := c + 1) c.succ_pos (by simpa [pow_succ] using this)
  obtain ⟨m₁, e₁, h₁⟩ := key 1 (by simp)
  obtain ⟨m₂, e₂, h₂⟩ := key 2 (by simp)
  obtain ⟨m₃, e₃, h₃⟩ := key 3 (by simp)
  cases e₁ <;> cases e₂ <;> cases e₃ <;> first
    | exact hdist 1 (by simp) 2 (by simp) (by decide) _ _ _ h₁ h₂
    | exact hdist 1 (by simp) 3 (by simp) (by decide) _ _ _ h₁ h₃
    | exact hdist 2 (by simp) 3 (by simp) (by decide) _ _ _ h₂ h₃

end Analytic

end Iut.EtaleTheta
