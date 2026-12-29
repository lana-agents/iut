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

end Analytic

end Iut.EtaleTheta
