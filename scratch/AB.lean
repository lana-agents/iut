import Iut.EtaleTheta.ThetaLevelQuot
import Iut.EtaleTheta.ThetaEvalPoints

open Polynomial

noncomputable section

universe u

namespace Iut.EtaleTheta

open CurvesJacobian.Cusp TateCurvesTheta TateParameter WeierstrassCurve.Affine

section Analytic

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]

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

section Field

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K}

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] in
theorem offOrbit_of_pow_mul {u : Kˣ} {a b : ℕ} (h : OffOrbit t (u ^ (a * b))) :
    OffOrbit t (u ^ a) := by
  intro n hn
  apply h (n * b)
  have hu : ((u ^ a : Kˣ) : K) = ((t.q : K) ^ n)⁻¹ := eq_inv_of_mul_eq_one_right hn
  rw [pow_mul, Units.val_pow_eq_pow_val, hu, inv_pow, ← zpow_natCast, ← zpow_mul,
    mul_inv_cancel₀ (zpow_ne_zero _ t.q.ne_zero)]

variable [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)

include h2 in
/-- **`t_{-1}` fixes `[2]^* f`** on `K(E_T)` (`-1` is a `2`-torsion point; elliptic-curves'
`translateAut_mulByTwoEndo`). -/
theorem transT_negOne_pb_two (T : TateParameter K) [T.tateCurve.IsElliptic] (f : TateField T) :
    transT h12 (offOrbit_neg_one T h2) (pb T.tateCurve 2 f) = pb T.tateCurve 2 f := by
  classical
  have hmem : ∀ w : Kˣ, (∀ n : ℤ, (T.q : K) ^ n * (w : K) ≠ 1) →
      T.tateCurve.toAffine.Equation (T.X w) (T.Y w) := fun w hw => T.tatePoint_mem' h12 hw
  have tame : TameResidueChar K := ⟨h2, h12⟩
  have h2' : (2 : K) ≠ 0 := two_ne_zero
  have hPP : T.tatePoint hmem tame (-1) + T.tatePoint hmem tame (-1) = 0 := by
    rw [← T.tatePoint_mul, neg_one_mul, neg_neg, T.tatePoint_one]
  have hP : T.tatePoint hmem tame (-1) ∈ T.tateCurve.toAffine.torsion 2 :=
    WeierstrassCurve.Affine.mem_torsion_iff.mpr (by rw [two_nsmul, hPP])
  have hpb : pb T.tateCurve 2 f = WeierstrassCurve.Affine.CoordinateRing.mulByTwoEndo h2' f := by
    unfold pb
    rw [WeierstrassCurve.Affine.CoordinateRing.mulByNEndoAlgHom_apply,
      WeierstrassCurve.Affine.CoordinateRing.mulByNEndo_two h2']
  rw [← transT_eq_translateAut h12 T hmem tame (offOrbit_neg_one T h2), hpb]
  exact WeierstrassCurve.Affine.CoordinateRing.translateAut_mulByTwoEndo h2' hP f

variable {s : Kˣ} (hs : s ^ 2 = t.q)

include h2 in
/-- **`ψ^*([2]^* x_Q) = [2]^*(x_Q ∘ ψ)`** for the level coordinates (`Q = s^N`, `ψ(u) = u^N`):
both have the value `X_Q(u^{2N})` at the Tate points (identity principle). -/
theorem pullbackT_pb_two {N : ℕ} (hN : 0 < N) [NeZero (2 * N)]
    [(sqrtPow hs N hN).tateCurve.IsElliptic] {gX gY : TateField t}
    (hval : LevelVals h12 hs hN gX gY) (hpt : IsTPoint (sqrtPow hs N hN) gX gY)
    (htr : Transcendental K gX) :
    pullbackT gX gY hpt htr (pb (sqrtPow hs N hN).tateCurve 2
        (algebraMap (TateRing _) (TateField _) (mkT (sqrtPow hs N hN) (C X)))) =
      pb t.tateCurve 2 gX := by
  have hψ0 := psiN_ne_zero_of_neZero t.tateCurve (2 * (2 * N))
  refine eq_of_hasTateValue (h12 := h12) hψ0 (G := fun u => (sqrtPow hs N hN).X (u ^ (2 * N)))
    (fun u hu hψ => ?_) (fun u hu hψ => ?_)
  · obtain ⟨hu4, -⟩ := hasTateValue_mulByNHom (h12 := h12) (2 * (2 * N)) h2 hu hψ
    have hu2N : OffOrbit t (u ^ (2 * N)) :=
      offOrbit_of_pow_mul (a := 2 * N) (b := 2) (by rwa [mul_comm])
    have hT1 : OffOrbit (sqrtPow hs N hN) (u ^ N) := offOrbit_sqrt_pow hs _ rfl hu2N
    have hT2 : OffOrbit (sqrtPow hs N hN) ((u ^ N) ^ 2) := by
      have h := offOrbit_sqrt_pow hs (sqrtPow hs N hN) rfl (u := u ^ 2) (by rwa [← pow_mul])
      rwa [← pow_mul, mul_comm, pow_mul] at h
    have hψT := evalTate_psiN_ne_zero (t := sqrtPow hs N hN) h2 h12 even_two hT1 hT2
    obtain ⟨hT2', hvT⟩ := hasTateValue_mulByNHom (t := sqrtPow hs N hN) (h12 := h12) 2 h2 hT1 hψT
    have hz := hvT (mkT (sqrtPow hs N hN) (C X))
    rw [algebraMap_mulByNHom_eq_pb] at hz
    exact (hasTateValue_pullbackT hpt htr hT1 (hval u hu hu2N).1 (hval u hu hu2N).2 hz).congr
      (by rw [evalTate_mk_C, eval_X, ← pow_mul, mul_comm])
  · obtain ⟨hu4, -⟩ := hasTateValue_mulByNHom (h12 := h12) (2 * (2 * N)) h2 hu hψ
    have hu2 : OffOrbit t (u ^ 2) := offOrbit_of_pow_mul (a := 2) (b := 2 * N) hu4
    have hψ2 := evalTate_psiN_ne_zero (t := t) h2 h12 even_two hu hu2
    obtain ⟨hum, hpb⟩ := hasTateValue_pb (h12 := h12) h2 2 hu hψ2
    have h4 : OffOrbit t ((u ^ 2) ^ (2 * N)) := by rw [← pow_mul]; exact hu4
    exact (hpb gX _ (hval (u ^ 2) hum h4).1).congr (by rw [← pow_mul])

include h2 in
/-- **`φ_N(x_Q ∘ ψ)` lies in the level `K(E_{q^N})`** (`levelQuot`): it is
`φ_{2N}(ψ^*([2]^* x_Q))` and `[2]^* x_Q` is fixed by `t_{-1}`. -/
theorem mulByNEmb_mem_levelQuot {N : ℕ} (hN : 0 < N) [NeZero N] [NeZero (2 * N)]
    [(sqrtPow hs N hN).tateCurve.IsElliptic] {gX gY : TateField t}
    (hval : LevelVals h12 hs hN gX gY) (hpt : IsTPoint (sqrtPow hs N hN) gX gY)
    (htr : Transcendental K gX) :
    mulByNEmb t.tateCurve N gX ∈ levelQuot h2 h12 hs hN gX gY hpt htr := by
  have e : mulByNEmb t.tateCurve N gX = mulByNEmb t.tateCurve (2 * N)
      (pullbackT gX gY hpt htr (pb (sqrtPow hs N hN).tateCurve 2
        (algebraMap (TateRing _) (TateField _) (mkT (sqrtPow hs N hN) (C X))))) := by
    rw [pullbackT_pb_two h2 h12 hs hN hval hpt htr]
    exact (congrArg (fun φ => φ gX) (mulByNEmb_comp_pb_mul t.tateCurve N 2)).symm
  rw [e]
  exact IntermediateField.subset_adjoin _ _ ⟨_, ⟨_, transT_negOne_pb_two h2 h12 _ _, rfl⟩, rfl⟩

end Field

section Main

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q)

include h2 hs in
/-- **The translation by `w` fixes the level coordinate `x_Q ∘ ψ` only if `w^N ∈ Q^ℤ`**
(`Q = s^N`, `ψ(u) = u^N`, `w^N ∈ q^ℤ`): at a Tate point `u` of norm `1` avoiding `w^{±1} q^ℤ`
(one of `2, 4, 8`), `X_Q((uw)^N) = X_Q(u^N)` forces `(uw)^N ≡ u^{±N}` modulo `Q^ℤ`, and the
sign `−` is excluded by norms. -/
theorem pow_mem_of_transT_eq {N : ℕ} (hN : 0 < N) [(sqrtPow hs N hN).tateCurve.IsElliptic]
    {gX gY : TateField t} (hval : LevelVals h12 hs hN gX gY) {w : Kˣ} (hw : OffOrbit t w)
    {n : ℤ} (hwn : (w : K) ^ N = (t.q : K) ^ n) (hfix : transT h12 hw gX = gX) :
    ∃ m : ℤ, (w : K) ^ N = ((s : K) ^ N) ^ m := by
  obtain ⟨a, haS, ha⟩ := exists_twoPow_avoid h2 t w
  have ha1 : 0 < a := by simp only [Finset.mem_insert, Finset.mem_singleton] at haS; omega
  set u := twoPow h2 a with hudef
  have hu1 : ‖(u : K)‖ = 1 := norm_twoPow h2 a
  have hupow : ∀ k : ℕ, 0 < k → ((u : K)) ^ k ≠ 1 := fun k hk => by
    rw [hudef, twoPow, Units.val_mk0, ← pow_mul]
    exact two_pow_ne_one (Nat.mul_pos ha1 hk)
  have hu : OffOrbit t u := offOrbit_of_norm hu1 (by simpa using hupow 1 one_pos)
  have hu2N : OffOrbit t (u ^ (2 * N)) :=
    offOrbit_of_norm (by rw [Units.val_pow_eq_pow_val, norm_pow, hu1, one_pow])
      (by rw [Units.val_pow_eq_pow_val]; exact hupow _ (by omega))
  have hq0 : (t.q : K) ≠ 0 := t.q.ne_zero
  have huw : OffOrbit t (u * w) := by
    intro k hk
    apply (ha (-k)).2
    rw [Units.val_mul] at hk
    rw [Units.val_inv_eq_inv_val, zpow_neg]
    field_simp
    linear_combination hk
  have hx : t.X u ≠ t.X w := by
    intro h
    obtain ⟨m, h | h⟩ := exists_zpow_of_X_eq h12 h2 t hu hw h
    · exact (ha m).1 h
    · exact (ha m).2 h
  have huwN : OffOrbit t ((u * w) ^ (2 * N)) := by
    intro k hk
    apply hu2N (k + 2 * n)
    rw [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow, pow_mul' (w : K), hwn] at hk
    rw [Units.val_pow_eq_pow_val, zpow_add₀ hq0, ← hk]
    rw [← zpow_natCast, ← zpow_natCast ((t.q : K) ^ n), ← zpow_mul]
    push_cast
    ring
  set Q := sqrtPow hs N hN with hQdef
  have v1 := (hval u hu hu2N).1
  have v2 := hasTateValue_trans (h12 := h12) h2 hu hw huw hx gX _ (hval (u * w) huw huwN).1
  rw [hfix] at v2
  have heq := v2.unique v1
  have hQ1 : OffOrbit Q ((u * w) ^ N) := offOrbit_sqrt_pow hs Q rfl huwN
  have hQ2 : OffOrbit Q (u ^ N) := offOrbit_sqrt_pow hs Q rfl hu2N
  have hQq : (Q.q : K) = (s : K) ^ N := by rw [hQdef, sqrtPow_q, Units.val_pow_eq_pow_val]
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  obtain ⟨m, h | h⟩ := exists_zpow_of_X_eq h12 h2 Q hQ1 hQ2 heq
  · refine ⟨m, ?_⟩
    rw [hQq, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mul, mul_pow] at h
    have hun : (u : K) ^ N ≠ 0 := pow_ne_zero _ hu0
    have e : (u : K) ^ N * (w : K) ^ N = (u : K) ^ N * (((s : K) ^ N) ^ m) := by
      rw [h]; ring
    exact mul_left_cancel₀ hun e
  · -- `u^{2N} w^N = Q^m`: norms give `N m = 2 n`
    rw [hQq, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mul, mul_pow] at h
    have hs0 : (s : K) ≠ 0 := s.ne_zero
    have hqs : (t.q : K) = (s : K) ^ 2 := by rw [← Units.val_pow_eq_pow_val, hs]
    have h' : (u : K) ^ N * (u : K) ^ N * (w : K) ^ N = ((s : K) ^ N) ^ m := by
      rw [mul_assoc, h]; field_simp
    rw [hwn, hqs] at h'
    have hn' := congrArg norm h'
    simp only [norm_mul, norm_pow, norm_zpow, hu1, one_pow, one_mul] at hn'
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (‖(s : K)‖) N, ← zpow_mul] at hn'
    have hs1 := norm_s_lt_one_of_sq hs
    have hspos : 0 < ‖(s : K)‖ := norm_pos_iff.mpr hs0
    have hk := zpow_right_injective₀ hspos hs1.ne hn'
    refine ⟨m, ?_⟩
    rw [hwn, hqs, ← zpow_natCast (s : K) 2, ← zpow_mul, ← zpow_natCast (s : K) N, ← zpow_mul]
    exact congrArg _ hk

end Main

end Iut.EtaleTheta
