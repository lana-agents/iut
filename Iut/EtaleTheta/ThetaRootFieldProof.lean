/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaRootTemp
import Iut.EtaleTheta.ThetaEvalPoints
import Iut.EtaleTheta.ThetaTranslate
import Iut.Cor312.ThetaData.VariableChangePoint
import EllipticCurves.Torsion.OmegaChordSum
import EllipticCurves.Torsion.TwoTorsion
import EllipticCurves.Torsion.Coprime
import TateCurvesTheta.TateCurve.TateUniformization
import Iut.Util.SkipPremiseIndex

/-!
# `ThetaRootField` for the graph line (WP-TRF)

WP-ITR's function-field statement `CoordChange.ThetaRootField` (`EtaleTheta/ThetaRootTemp.lean`)
is **proved** here for the graph line: `CoordChange.thetaRootField_of`. It is a theorem about the
constructed objects (Genuine's `divSys`, `Hgp`, `galoisData`, MR14's `mulByNEmb`, `levelQN`,
`omegaEquiv`), not true by definition, and it uses no named hypothesis and no published theorem
beyond what is in the imported libraries (elliptic-curves' `card_torsion_eq_sq_of_odd` and
`card_torsion_two_le`, tate-curves-theta's Tate uniformisation, MR14's level coordinates).

**Statement** (`thetaRootField_of`). Let `K` be a complete nonarchimedean field of characteristic
`0` with `‖2‖ = 1`, `E_q` a Tate curve over `K` with `s² = q`, `E / K` an elliptic curve with
`C • E = E_q`, `ℓ` odd, and `j = ℓ − 1` (`N_j = 2ℓ`). Assume

* `hcard`: `|E_q(K)[ℓ]| = ℓ²` (all `ℓ`-torsion is rational), and
* `hM`: `M` contains every point of `E(K)` whose image under `C` is the Tate point `P(ζ)` of an
  `ℓ`-th root of unity `ζ ∈ K^×` (i.e. `M ⊇ μ_ℓ`, the graph line).

Then every `σ ∈ Aut(Ω(E)/K(x))` fixing the generic point whose transport `φσφ⁻¹` along
`omegaEquiv` fixes MR14's level `levelQN j = K(E_{q^{2ℓ}})` satisfies `σ(Q_ℓ) − Q_ℓ ∈ M`
(`σ ∈ Hgp E ℓ M false`), where `Q_ℓ` is Genuine's division point. In fact `σ(Q_ℓ) − Q_ℓ` is the
point of an `ℓ`-th root of unity. Of `M` only `μ_ℓ ⊆ M` is used. As WP-ITR noted, the statement is
false for a line `M ≠ μ_ℓ`.

**Proof.**

1. *Rational torsion* (`exists_base_two`, `exists_base_odd`, `exists_base_two_odd`): every
   `2ℓ`-torsion point of `E_q(Ω')` (`Ω' = K(Ē_q)^alg`) is the image of a Tate point `P(w)`,
   `w ∈ K^×`. Two facts give this: `E_q(Ω')[2]` has at most `4` points and contains the four
   distinct points `P(±1), P(±s)`; and `E_q(Ω')[ℓ]` has `ℓ²` points, as many as `E_q(K)[ℓ]`.
2. *Translation* (`comp_mulByNEmb_eq`): if `φσφ⁻¹` moves MR14's division point `P_{2ℓ} = ptM (2ℓ)`
   by the rational point `P(w)`, then `φσφ⁻¹ ∘ φ_{2ℓ} = φ_{2ℓ} ∘ t_w` (`φ_{2ℓ} = mulByNEmb (2ℓ)`,
   `t_w = transT`).
3. *An element of the level* (`mulByNEmb_mem_levelQuot`): for the level coordinate
   `g = x_Q ∘ ψ` (values `X_Q(u^{2ℓ})`, `Q = s^{2ℓ} = q^ℓ`), `φ_{2ℓ}(g) = φ_{4ℓ}(ψ^*([2]^* x_Q))`
   lies in `levelQN j`, since `t_{-1}` fixes `[2]^* x_Q`. This uses `pullbackT_pb_two` (identity
   principle on Tate values) and `transT_negOne_pb_two`.
4. *The analytic step* (`pow_mem_of_transT_eq`): `t_w g = g` forces `w^{2ℓ} ∈ Q^ℤ`. Take a Tate
   point `u ∈ {2, 4, 8}` of norm `1` outside `w^{±1} q^ℤ` (`exists_twoPow_avoid`). Then
   `X_Q((uw)^{2ℓ}) = X_Q(u^{2ℓ})` gives `(uw)^{2ℓ} ≡ u^{±2ℓ}` modulo `Q^ℤ` (`exists_zpow_of_X_eq`),
   and norms exclude the sign `−`.
5. *Core* (`act_ptM_sub_eq_tP`): hence `φσφ⁻¹(P_ℓ) − P_ℓ = 2 P(w) = P(w² q^{−m})`, and
   `(w² q^{−m})^ℓ = 1`.
6. *Transport* (`transPt`, `act_Qpt_sub_of`): the change of variables `C` followed by `omegaEquiv`
   maps `E(Ω(E))` additively and equivariantly to `E_q(Ω')`. It sends the generic point to `P_X`
   and rational points to rational points. `Q_ℓ` and `ptM ℓ` are both `ℓ`-division points of the
   generic point, so they differ by a rational `ℓ`-torsion point, which `φσφ⁻¹` fixes. So the
   choice of division points in `divSys` (the reason WP-ITR marked the statement "possibly false
   as formalised") does not matter.

The instance at `v ∈ V^bad` (`MonoTheta.thetaRootFieldV`, `MonoTheta/ThetaRootV.lean`) takes
`hcard` and `hM` from the record-model condition `isThetaRootModel_Xv` (`E_v[ℓ]` rational,
`M = μ_ℓ`). With WP-ITR's reduction and WP-CEV, this makes `ThetaRootTempV` a theorem
(`MonoTheta.thetaRootTempV`).
-/

open CategoryTheory AlgebraicGeometry Polynomial Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open IntermediateField AffOrbicurve

noncomputable section

universe u

namespace Iut.EtaleTheta

open CurvesJacobian.Cusp TateCurvesTheta TateParameter WeierstrassCurve.Affine

section Analytic

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]

omit [CharZero K] in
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

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **A unit of norm one avoiding the two classes `w^{±1} q^ℤ`**: one of `2, 4, 8`. -/
theorem exists_twoPow_avoid (h2 : ‖(2 : K)‖ = 1) (T : TateParameter K) (w : Kˣ) :
    ∃ a ∈ ({1, 2, 3} : Finset ℕ), ∀ m : ℤ,
      ((twoPow h2 a : Kˣ) : K) ≠ (T.q : K) ^ m * (w : K) ∧
      ((twoPow h2 a : Kˣ) : K) ≠ (T.q : K) ^ m * ((w⁻¹ : Kˣ) : K) := by
  by_contra hcon
  push Not at hcon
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
      have := mul_left_cancel₀ (pow_ne_zero a (two_ne_zero : (2 : K) ≠ 0))
        (e1.trans (mul_one _).symm)
      exact two_pow_ne_one (b := c + 1) c.succ_pos (by simpa [pow_succ] using this)
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [pow_add, pow_add, mul_assoc] at e1
      have := mul_left_cancel₀ (pow_ne_zero b (two_ne_zero : (2 : K) ≠ 0))
        (e1.trans (mul_one _).symm)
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

section Points

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  (t : TateParameter K) (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)

local notation "Ω" => FFClosure (curveE t.tateCurve)
local notation "Pt" => WeierstrassCurve.Affine.Point (t.tateCurve.toAffine.baseChange Ω)

attribute [local instance] Classical.propDecidable

/-- The Tate point `P(u) ∈ E_q(K)`. -/
abbrev tP (u : Kˣ) : t.tateCurve.toAffine.Point :=
  t.tatePoint (fun _ hw => t.tatePoint_mem' h12 hw) ⟨h2, h12⟩ u

/-- `E_q(K) → E_q(Ω)`. -/
abbrev baseK : t.tateCurve.toAffine.Point →+ Pt :=
  Iut.Anabelian.pointMap t.tateCurve (algebraMap K Ω)

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem baseK_injective : Function.Injective (baseK t) :=
  Iut.Anabelian.pointMap_injective _ _

omit [CharZero K] in
theorem tP_mul (u v : Kˣ) : tP t h2 h12 (u * v) = tP t h2 h12 u + tP t h2 h12 v :=
  t.tatePoint_mul _ _ u v

omit [CharZero K] in
theorem tP_one : tP t h2 h12 (1 : Kˣ) = 0 := t.tatePoint_one _ _

omit [CharZero K] in
theorem tP_pow (u : Kˣ) (n : ℕ) : tP t h2 h12 (u ^ n) = n • tP t h2 h12 u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, tP_mul, ih, succ_nsmul]

omit [CharZero K] in
theorem tP_inv (u : Kˣ) : tP t h2 h12 u⁻¹ = -tP t h2 h12 u := by
  rw [eq_neg_iff_add_eq_zero, ← tP_mul, inv_mul_cancel, tP_one]

omit [CharZero K] in
theorem tP_eq_zero_iff (u : Kˣ) : tP t h2 h12 u = 0 ↔ ∃ n : ℤ, (u : K) = (t.q : K) ^ n := by
  rw [tP, t.tatePoint_eq_zero_iff, t.mem_qpowers_iff_val_eq]

omit [CharZero K] in
theorem tP_surjective : Function.Surjective (tP t h2 h12) :=
  t.tatePoint_surjective _ _

omit [CharZero K] in
theorem tP_zpow_q_mul (n : ℤ) (u : Kˣ) : tP t h2 h12 (t.q ^ n * u) = tP t h2 h12 u :=
  t.tatePoint_zpow_q_mul _ _ n u

/-! ### Rationality of the torsion -/

/-- **A finite torsion subgroup of `E_q(Ω)` with at most as many elements as that of `E_q(K)`
consists of base-changed points.** -/
theorem exists_base_of_card {n : ℕ} [Finite ((t.tateCurve.toAffine.baseChange Ω).torsion n)]
    (hcard : Nat.card ((t.tateCurve.toAffine.baseChange Ω).torsion n) ≤
      Nat.card (t.tateCurve.toAffine.torsion n))
    {T : Pt} (hT : n • T = 0) : ∃ c : Kˣ, T = baseK t (tP t h2 h12 c) := by
  set A := (t.tateCurve.toAffine.baseChange Ω).torsion n
  set B := (t.tateCurve.toAffine.torsion n).map (baseK t)
  have hBA : B ≤ A := by
    rintro _ ⟨P, hP, rfl⟩
    have hP' := WeierstrassCurve.Affine.mem_torsion_iff.mp
      (show P ∈ t.tateCurve.toAffine.torsion n from hP)
    exact WeierstrassCurve.Affine.mem_torsion_iff.mpr (by rw [← map_nsmul, hP', map_zero])
  have hB : Nat.card B = Nat.card (t.tateCurve.toAffine.torsion n) :=
    Nat.card_congr ((t.tateCurve.toAffine.torsion n).equivMapOfInjective _
      (baseK_injective t)).toEquiv.symm
  have hEq : B = A := AddSubgroup.eq_of_le_of_card_ge hBA (by rw [hB]; exact hcard)
  have hTA : T ∈ A := WeierstrassCurve.Affine.mem_torsion_iff.mpr hT
  rw [← hEq] at hTA
  obtain ⟨P, -, rfl⟩ := hTA
  obtain ⟨c, rfl⟩ := tP_surjective t h2 h12 P
  exact ⟨c, rfl⟩

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] in
theorem zpow_q_eq_one_iff {n : ℤ} : (t.q : K) ^ n = 1 ↔ n = 0 := by
  have hq0 : (0 : ℝ) < ‖(t.q : K)‖ := norm_pos_iff.2 t.q.ne_zero
  refine ⟨fun h => ?_, fun h => by rw [h, zpow_zero]⟩
  have := congrArg norm h
  rw [norm_zpow, norm_one] at this
  exact (zpow_eq_one_iff_right₀ hq0.le t.norm_lt_one.ne).1 this

include h2 h12 in
/-- **The four `2`-torsion points `P(±1)`, `P(±s)` are distinct** (`s² = q`). -/
theorem card_torsion_two_ge {s : Kˣ} (hs : s ^ 2 = t.q) :
    4 ≤ Nat.card (t.tateCurve.toAffine.torsion 2) := by
  haveI := t.tateCurve_isElliptic h12
  have h2' : (2 : K) ≠ 0 := two_ne_zero
  haveI : Finite (t.tateCurve.toAffine.torsion 2) :=
    t.tateCurve.toAffine.finite_torsion_two h2'
  -- `P(a) = P(b)` forces `a b⁻¹ ∈ q^ℤ`
  have hne : ∀ a b : Kˣ, (a * b⁻¹) ^ 2 = 1 ∨ (a * b⁻¹) ^ 2 = t.q⁻¹ → a ≠ b →
      tP t h2 h12 a ≠ tP t h2 h12 b := by
    intro a b hab hne' h
    have h0 : tP t h2 h12 (a * b⁻¹) = 0 := by rw [tP_mul, tP_inv, h, add_neg_cancel]
    obtain ⟨n, hn⟩ := (tP_eq_zero_iff t h2 h12 _).mp h0
    have hsq : ((a * b⁻¹ : Kˣ) : K) ^ 2 = (t.q : K) ^ (2 * n) := by
      rw [hn, ← zpow_natCast, ← zpow_mul, mul_comm]; rfl
    rcases hab with h1 | h1
    · have e1 : ((t.q : K)) ^ (2 * n) = 1 := by
        rw [← hsq, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
      have hn0 : n = 0 := by
        have := (zpow_q_eq_one_iff t).mp e1; omega
      rw [hn0, zpow_zero] at hn
      exact hne' (by
        have : a * b⁻¹ = 1 := Units.ext hn
        exact mul_inv_eq_one.mp this)
    · have e1 : ((t.q : K)) ^ (2 * n + 1) = 1 := by
        rw [zpow_add_one₀ t.q.ne_zero, ← hsq, ← Units.val_pow_eq_pow_val, h1,
          Units.val_inv_eq_inv_val, inv_mul_cancel₀ t.q.ne_zero]
      have := (zpow_q_eq_one_iff t).mp e1; omega
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have hsq : ((s : K)) ^ 2 = t.q := by rw [← Units.val_pow_eq_pow_val, hs]
  have hs1 : (s : K) ≠ 1 ∧ (s : K) ≠ -1 := by
    have hq1 : (t.q : K) ≠ 1 := fun h => by
      have := (zpow_q_eq_one_iff t (n := 1)).mp (by rw [zpow_one]; exact h); omega
    refine ⟨fun h => hq1 ?_, fun h => hq1 ?_⟩ <;> rw [← hsq, h] <;> norm_num
  have hm1 : (-1 : K) ≠ 1 := by norm_num
  have hss : (s : K) ≠ -(s : K) := fun h => hs0 (by linear_combination h / 2)
  -- the six pairs
  have sq_neg_one : ((-1 : Kˣ) * (1 : Kˣ)⁻¹) ^ 2 = 1 := by simp
  set F : Finset t.tateCurve.toAffine.Point :=
    {tP t h2 h12 1, tP t h2 h12 (-1), tP t h2 h12 s, tP t h2 h12 (-s)} with hF
  have hval : ∀ a b : Kˣ, ((a : K) ≠ b) → a ≠ b := fun a b h e => h (by rw [e])
  have hq_inv : ∀ c : Kˣ, (c : K) ^ 2 = t.q → (c⁻¹) ^ 2 = t.q⁻¹ := fun c hc => by
    rw [inv_pow]; congr 1; exact Units.ext (by rw [Units.val_pow_eq_pow_val, hc])
  have hFcard : F.card = 4 := by
    have h1 : tP t h2 h12 1 ∉ ({tP t h2 h12 (-1), tP t h2 h12 s, tP t h2 h12 (-s)} :
        Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne 1 (-1) (Or.inl (by simp)) (hval _ _ (by simpa using hm1.symm)),
        hne 1 s (Or.inr (by rw [one_mul]; exact hq_inv s hsq))
          (hval _ _ (by simpa using hs1.1.symm)),
        hne 1 (-s) (Or.inr (by rw [one_mul]; exact hq_inv (-s) (by simp [hsq])))
          (hval _ _ (by simpa [neg_eq_iff_eq_neg] using hs1.2.symm))⟩
    have h2'' : tP t h2 h12 (-1) ∉ ({tP t h2 h12 s, tP t h2 h12 (-s)} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne (-1) s (Or.inr ?_) (hval _ _ (by simpa using fun h => hs1.2 h.symm)),
        hne (-1) (-s) (Or.inr ?_) (hval _ _ (by simpa using fun h => hs1.1 h.symm))⟩
      · rw [neg_one_mul, neg_sq]; exact hq_inv s hsq
      · rw [neg_one_mul, neg_sq]; exact hq_inv (-s) (by simp [hsq])
    have h3 : tP t h2 h12 s ∉ ({tP t h2 h12 (-s)} : Finset _) := by
      rw [Finset.mem_singleton]
      refine hne s (-s) (Or.inl ?_) (hval _ _ (by simpa using hss))
      rw [inv_neg, mul_neg, mul_inv_cancel, neg_sq, one_pow]
    rw [hF, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2'',
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hsub : (F : Set t.tateCurve.toAffine.Point) ⊆ (t.tateCurve.toAffine.torsion 2 : Set _) := by
    have h2tors : ∀ c : Kˣ, c ^ 2 = 1 ∨ c ^ 2 = t.q → tP t h2 h12 c ∈
        t.tateCurve.toAffine.torsion 2 := by
      intro c hc
      rw [WeierstrassCurve.Affine.mem_torsion_iff, ← tP_pow]
      rcases hc with hc | hc
      · rw [hc, tP_one]
      · rw [hc, tP_eq_zero_iff]; exact ⟨1, by rw [zpow_one]⟩
    intro P hP
    simp only [hF, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact h2tors 1 (Or.inl (one_pow 2))
    · exact h2tors (-1) (Or.inl (by simp))
    · exact h2tors s (Or.inr hs)
    · exact h2tors (-s) (Or.inr (by rw [neg_sq, hs]))
  calc 4 = (F : Set t.tateCurve.toAffine.Point).ncard := by rw [Set.ncard_coe_finset, hFcard]
    _ ≤ (t.tateCurve.toAffine.torsion 2 : Set _).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = Nat.card (t.tateCurve.toAffine.torsion 2) := Nat.card_coe_set_eq _ |>.symm


omit [CharZero K] in
/-- **A point of `E_q(K)` with the coordinates of `P(ζ)` is `P(ζ)`** (and `0` if `ζ ∈ q^ℤ`). -/
theorem eq_tP_of {P : t.tateCurve.toAffine.Point} {ζ : Kˣ}
    (h0 : (∃ n : ℤ, (ζ : K) = (t.q : K) ^ n) → P = 0)
    (h1 : OffOrbit t ζ → Iut.Anabelian.ptX P = t.X ζ ∧ Iut.Anabelian.ptY P = t.Y ζ ∧ P ≠ 0) :
    P = tP t h2 h12 ζ := by
  by_cases hζ : OffOrbit t ζ
  · obtain ⟨hx, hy, hP⟩ := h1 hζ
    have hnot : ζ ∉ t.qpowers := fun hq =>
      (t.mem_qpowers_iff _).mp hq |>.elim fun n hn => hζ n hn
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP
    · rw [tP, t.tatePoint_of_notMem _ _ hnot]
      exact Iut.Anabelian.some_ext hx hy
  · simp only [OffOrbit, not_forall, not_not] at hζ
    obtain ⟨n, hn⟩ := hζ
    have hq : ∃ m : ℤ, (ζ : K) = (t.q : K) ^ m :=
      ⟨-n, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right hn⟩
    rw [h0 hq, eq_comm, tP_eq_zero_iff]
    exact hq

variable [t.tateCurve.IsElliptic]

/-- **`E_q[2] ⊆ E_q(K)`**: the `2`-torsion of `E_q(Ω)` is `{P(±1), P(±s)}` (at most `4` points,
`card_torsion_two_le`; these four are distinct). -/
theorem exists_base_two {s : Kˣ} (hs : s ^ 2 = t.q) {T : Pt} (hT : 2 • T = 0) :
    ∃ c : Kˣ, T = baseK t (tP t h2 h12 c) := by
  have h2' : (2 : Ω) ≠ 0 := by
    have := (map_ne_zero (algebraMap K Ω)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  haveI : Finite ((t.tateCurve.toAffine.baseChange Ω).torsion 2) :=
    (t.tateCurve.toAffine.baseChange Ω).finite_torsion_two h2'
  exact exists_base_of_card t h2 h12
    (((t.tateCurve.toAffine.baseChange Ω).card_torsion_two_le h2').trans
      (card_torsion_two_ge t h2 h12 hs)) hT

/-- **`E_q[ℓ] ⊆ E_q(K)`** (`ℓ` odd) when `E_q(K)[ℓ]` has `ℓ²` elements: `E_q(Ω)[ℓ]` has `ℓ²`
elements (`Ω` algebraically closed, `card_torsion_eq_sq_of_odd`). -/
theorem exists_base_odd {ℓ : ℕ} (hℓ : Odd ℓ)
    (hcard : Nat.card (t.tateCurve.toAffine.torsion ℓ) = ℓ ^ 2) {T : Pt} (hT : ℓ • T = 0) :
    ∃ c : Kˣ, T = baseK t (tP t h2 h12 c) := by
  have h2' : (2 : Ω) ≠ 0 := by
    have := (map_ne_zero (algebraMap K Ω)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hℓ0 : (ℓ : Ω) ≠ 0 := by
    have := (map_ne_zero (algebraMap K Ω)).mpr
      (Nat.cast_ne_zero.mpr (by rintro rfl; simp at hℓ) : (ℓ : K) ≠ 0)
    rwa [map_natCast] at this
  have hc := WeierstrassCurve.Affine.card_torsion_eq_sq_of_odd
    (W := t.tateCurve.toAffine.baseChange Ω) h2' hℓ hℓ0
  haveI : Finite ((t.tateCurve.toAffine.baseChange Ω).torsion ℓ) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero 2 (by rintro rfl; simp at hℓ))
  exact exists_base_of_card t h2 h12 (by rw [hc, hcard]) hT

/-- **`E_q[2ℓ] ⊆ E_q(K)`** (`ℓ` odd, `E_q(K)[ℓ]` of order `ℓ²`): `T = ℓT − k(2T)` for
`ℓ = 2k + 1`. -/
theorem exists_base_two_odd {s : Kˣ} (hs : s ^ 2 = t.q) {ℓ : ℕ} (hℓ : Odd ℓ)
    (hcard : Nat.card (t.tateCurve.toAffine.torsion ℓ) = ℓ ^ 2) {T : Pt}
    (hT : (2 * ℓ) • T = 0) : ∃ c : Kˣ, T = baseK t (tP t h2 h12 c) := by
  obtain ⟨k, hk⟩ := hℓ
  obtain ⟨a, ha⟩ := exists_base_two t h2 h12 hs (T := ℓ • T) (by rw [smul_smul, hT])
  obtain ⟨b, hb⟩ := exists_base_odd t h2 h12 ⟨k, hk⟩ hcard (T := 2 • T)
    (by rw [smul_smul, mul_comm, hT])
  refine ⟨a * (b ^ k)⁻¹, ?_⟩
  have e : T = ℓ • T - k • (2 • T) := by
    rw [smul_smul, hk, add_nsmul, one_nsmul, mul_comm k 2]
    abel
  rw [e, ha, hb, tP_mul, tP_inv, tP_pow, map_add, map_neg, map_nsmul, sub_eq_add_neg]

/-- **The translation by a rational point on the source of `[m]`**: if `σ` moves the generic
point `P_m = ptM m` of the source of `[m]` by the rational point `P(w)`, then
`σ ∘ φ_m = φ_m ∘ t_w` (`φ_m = mulByNEmb m`, `t_w = transT`). -/
theorem comp_mulByNEmb_eq (m : ℕ) [NeZero m]
    (σ : Ω ≃ₐ[K₀ K (coordT (xN t.tateCurve))] Ω) {w : Kˣ} (hw : OffOrbit t w)
    (h : act t.tateCurve σ (ptM t.tateCurve m) =
      ptM t.tateCurve m + baseK t (tP t h2 h12 w)) :
    (resK t.tateCurve σ).comp (mulByNEmb t.tateCurve m) =
      (mulByNEmb t.tateCurve m).comp (transT h12 hw : TateField t →ₐ[K] TateField t) := by
  set f := mulByNEmb t.tateCurve m with hf
  have hnot : w ∉ t.qpowers := fun hq =>
    (t.mem_qpowers_iff _).mp hq |>.elim fun n hn => hw n hn
  have hg : WeierstrassCurve.Affine.Point.map (W' := t.tateCurve.toAffine)
      (transT h12 hw : TateField t →ₐ[K] TateField t) (genPt t.tateCurve) =
      genPt t.tateCurve + (show (t.tateCurve.toAffine.baseChange (TateField t)).Point from
        WeierstrassCurve.Affine.CoordinateRing.translatePoint (tateEquation h12 hw)) :=
    (WeierstrassCurve.Affine.CoordinateRing.genericPoint_add_translatePoint
      (tateEquation h12 hw)).symm
  have hb : WeierstrassCurve.Affine.Point.map (W' := t.tateCurve.toAffine) f
      (show (t.tateCurve.toAffine.baseChange (TateField t)).Point from
        WeierstrassCurve.Affine.CoordinateRing.translatePoint (tateEquation h12 hw)) =
      baseK t (tP t h2 h12 w) := by
    rw [tP, t.tatePoint_of_notMem _ _ hnot]
    change WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨f.commutes _, f.commutes _⟩
  have hpt : WeierstrassCurve.Affine.Point.map (W' := t.tateCurve.toAffine)
      (f.comp (transT h12 hw : TateField t →ₐ[K] TateField t)) (genPt t.tateCurve) =
      act t.tateCurve σ (ptM t.tateCurve m) := by
    rw [← WeierstrassCurve.Affine.Point.map_map, hg, map_add, hb, h]
    rfl
  rw [ptM, act_map] at hpt
  obtain ⟨h₁, e₁⟩ := map_genPt t.tateCurve ((resK t.tateCurve σ).comp f)
  obtain ⟨h₂, e₂⟩ := map_genPt t.tateCurve
    (f.comp (transT h12 hw : TateField t →ₐ[K] TateField t))
  rw [e₁, e₂, WeierstrassCurve.Affine.Point.some.injEq] at hpt
  exact CurvesJacobian.Cusp.algHom_ext_genXY t.tateCurve hpt.1.symm hpt.2.symm

end Points

/-! ### The core: `φσφ⁻¹` moves `ptM ℓ` by a point of `μ_ℓ` -/

section Core

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q)

local notation "Ω" => FFClosure (curveE t.tateCurve)
local notation "τ" => coordT (xN t.tateCurve)

attribute [local instance] Classical.propDecidable

include hs in
/-- **The core of `ThetaRootField` (MR14's side)**: let `ℓ` be odd with `|E_q(K)[ℓ]| = ℓ²` and
`ℓ = j + 1`. If `σ ∈ Aut(Ω/K(τ))` fixes `L_X = K(E_q)` and MR14's level
`K(E_{q^{2ℓ}}) = levelQN j`, then `σ(P_ℓ) − P_ℓ` is the point of an `ℓ`-th root of unity, where
`P_ℓ = ptM ℓ` is MR14's division point (`ℓ P_ℓ = P_X`).

Proof: `T = σ(P_{2ℓ}) − P_{2ℓ}` is `2ℓ`-torsion, hence the rational point `P(w)`
(`exists_base_two_odd`); `σ ∘ φ_{2ℓ} = φ_{2ℓ} ∘ t_w` (`comp_mulByNEmb_eq`); `σ` fixes
`φ_{2ℓ}(x_Q ∘ ψ) ∈ levelQN j` (`mulByNEmb_mem_levelQuot`), so `t_w (x_Q ∘ ψ) = x_Q ∘ ψ` and
`w^{2ℓ} ∈ Q^ℤ = q^{ℓℤ}` (`pow_mem_of_transT_eq`); finally `σ(P_ℓ) − P_ℓ = 2T = P(w²)` with
`(w² q^{-m})^ℓ = 1`. -/
theorem act_ptM_sub_eq_tP {j : ℕ} (hℓ : Odd (j + 1))
    (hcard : Nat.card (t.tateCurve.toAffine.torsion (j + 1)) = (j + 1) ^ 2) (σ : Ω ≃ₐ[K₀ K τ] Ω)
    (hσL : ∀ z ∈ (hemiData t.tateCurve).L, σ z = z)
    (hσQ : σ ∈ (levelQN h2 h12 hs j).fixingSubgroup) :
    ∃ ζ : Kˣ, ζ ^ (j + 1) = 1 ∧ act t.tateCurve σ (ptM t.tateCurve (j + 1)) -
      ptM t.tateCurve (j + 1) = baseK t (tP t h2 h12 ζ) := by
  haveI := isElliptic_sqrtPow h12 hs j
  have hN0 : 0 < 2 * (j + 1) := by omega
  -- the cocycle at level `N = 2(j+1)` is `2ℓ`-torsion and rational
  have hT : (2 * (j + 1)) • (act t.tateCurve σ (ptM t.tateCurve (2 * (j + 1))) -
      ptM t.tateCurve (2 * (j + 1))) = 0 := by
    rw [smul_sub, ← map_nsmul, nsmul_ptM, act_ptX t.tateCurve hσL, sub_self]
  obtain ⟨w, hw⟩ := exists_base_two_odd t h2 h12 hs hℓ hcard hT
  have hwN : ∃ n : ℤ, (w : K) ^ (2 * (j + 1)) = (t.q : K) ^ n := by
    have h0 : baseK t (tP t h2 h12 (w ^ (2 * (j + 1)))) = 0 := by
      rw [tP_pow, map_nsmul, ← hw, hT]
    have h1 : tP t h2 h12 (w ^ (2 * (j + 1))) = 0 :=
      baseK_injective t (h0.trans (map_zero _).symm)
    obtain ⟨n, hn⟩ := (tP_eq_zero_iff t h2 h12 _).mp h1
    exact ⟨n, by rw [← Units.val_pow_eq_pow_val]; exact hn⟩
  -- `P_ℓ = 2 P_N`
  have hptM : ptM t.tateCurve (j + 1) = 2 • ptM t.tateCurve (2 * (j + 1)) := by
    rw [ptM, ptM, ← map_nsmul, nsmul_genPt, WeierstrassCurve.Affine.Point.map_map,
      mulByNEmb_comp_pb_mul]
  have hsub : act t.tateCurve σ (ptM t.tateCurve (j + 1)) - ptM t.tateCurve (j + 1) =
      2 • baseK t (tP t h2 h12 w) := by
    rw [hptM, map_nsmul, ← smul_sub, hw]
  by_cases hwq : OffOrbit t w
  · have hact : act t.tateCurve σ (ptM t.tateCurve (2 * (j + 1))) =
        ptM t.tateCurve (2 * (j + 1)) + baseK t (tP t h2 h12 w) := by
      rw [← hw]; abel
    have hcomp := comp_mulByNEmb_eq t h2 h12 (2 * (j + 1)) σ hwq hact
    set gX := (levelCoords h2 h12 hs j).1 with hgX
    have hmem : mulByNEmb t.tateCurve (2 * (j + 1)) gX ∈ levelQN h2 h12 hs j :=
      mulByNEmb_mem_levelQuot h2 h12 hs hN0 (levelCoords_spec h2 h12 hs j).2
        (isTPoint_levelCoords h2 h12 hs j) (transcendental_levelCoords h2 h12 hs j)
    have hfix : σ (mulByNEmb t.tateCurve (2 * (j + 1)) gX) =
        mulByNEmb t.tateCurve (2 * (j + 1)) gX :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσQ _ hmem
    have h1 : mulByNEmb t.tateCurve (2 * (j + 1)) (transT h12 hwq gX) =
        mulByNEmb t.tateCurve (2 * (j + 1)) gX :=
      (congrArg (fun φ => φ gX) hcomp).symm.trans hfix
    have htr : transT h12 hwq gX = gX := (mulByNEmb t.tateCurve (2 * (j + 1))).injective h1
    obtain ⟨n, hn⟩ := hwN
    obtain ⟨m, hm⟩ := pow_mem_of_transT_eq h2 h12 hs hN0 (levelCoords_spec h2 h12 hs j).2 hwq hn htr
    have hq : ((t.q : K)) = (s : K) ^ 2 := by rw [← Units.val_pow_eq_pow_val, hs]
    refine ⟨t.q ^ (-m) * w ^ 2, ?_, ?_⟩
    · apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_one, mul_pow,
        Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm 2 (j + 1),
        pow_mul, ← pow_mul, mul_comm (j + 1) 2, hm,
        hq, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ s.ne_zero]
      convert zpow_zero (s : K) using 2
      push_cast
      ring
    · rw [hsub, tP_zpow_q_mul, tP_pow, map_nsmul]
  · -- `w ∈ q^ℤ`: the cocycle vanishes
    have hw0 : tP t h2 h12 w = 0 := by
      rw [tP_eq_zero_iff]
      simp only [OffOrbit, not_forall, not_not] at hwq
      obtain ⟨n, hn⟩ := hwq
      exact ⟨-n, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right hn⟩
    exact ⟨1, one_pow _, by rw [hsub, hw0, map_zero, smul_zero, tP_one, map_zero]⟩

end Core
end Iut.EtaleTheta

namespace Iut.EtaleTheta.CoordChange

open WeierstrassCurve Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp
  Iut.Reconstruction.HemiGenuine TateCurvesTheta

attribute [local instance low] Classical.propDecidable

lemma pointCongr_some' {L : Type*} [Field L] {W W' : WeierstrassCurve L} (h : W = W') {x y : L}
    (hn : W.toAffine.Nonsingular x y) :
    ∃ hn', pointCongr h (Affine.Point.some x y hn) = Affine.Point.some x y hn' := by
  subst h; exact ⟨hn, rfl⟩

section Transport

variable {K : Type u} [Field K] [CharZero K] {E E' : WeierstrassCurve K} [E.IsElliptic]
  [E'.IsElliptic] {C : VariableChange K} (hC : C • E = E')

local notation "Ω'" => FFClosure (curveE E')
local notation "Pt'" => Affine.Point (E'.toAffine.baseChange Ω')

include hC in
omit [CharZero K] [E.IsElliptic] [E'.IsElliptic] in
lemma vc_map_eq : (C.map (algebraMap K (Ω E))) • (E⁄(Ω E)) = E'.map (algebraMap K (Ω E)) := by
  rw [← hC]
  exact WeierstrassCurve.map_variableChange _ _ _

/-- **The transport `E(Ω(E)) → E'(Ω')`**: the change of variables `C` (`vcEquiv`) followed by
`omegaEquiv`. -/
def transPt : (E⁄(Ω E)).toAffine.Point →+ Pt' :=
  (Affine.Point.map (W' := E'.toAffine) (omegaEquiv hC).toAlgHom).comp
    ((pointCongr (vc_map_eq hC)).toAddMonoidHom.comp
      (vcEquiv (C.map (algebraMap K (Ω E))) (E⁄(Ω E))).toAddMonoidHom)

lemma transPt_injective : Function.Injective (transPt hC) := by
  intro P Q h
  have h1 := Affine.Point.map_injective (W' := E'.toAffine) (omegaEquiv hC).toAlgHom h
  exact (vcEquiv _ _).injective ((pointCongr (vc_map_eq hC)).injective h1)

lemma transPt_some {x y : Ω E} (h : (E⁄(Ω E)).toAffine.Nonsingular x y) :
    ∃ h', transPt hC (Affine.Point.some x y h) = Affine.Point.some
      (omegaEquiv hC ((x - algebraMap K (Ω E) C.r) / algebraMap K (Ω E) (C.u : K) ^ 2))
      (omegaEquiv hC ((y - algebraMap K (Ω E) C.t - algebraMap K (Ω E) C.s *
        (x - algebraMap K (Ω E) C.r)) / algebraMap K (Ω E) (C.u : K) ^ 3)) h' := by
  obtain ⟨h₁, e₁⟩ := pointCongr_some' (vc_map_eq hC) ((nonsingular_vc _ _ x y).mp h)
  have e : transPt hC (Affine.Point.some x y h) =
      Affine.Point.map (W' := E'.toAffine) (omegaEquiv hC).toAlgHom
        (Affine.Point.some _ _ h₁) := by
    change Affine.Point.map (W' := E'.toAffine) (omegaEquiv hC).toAlgHom
      (pointCongr (vc_map_eq hC) (vcPoint _ _ (Affine.Point.some x y h))) = _
    rw [vcPoint_some, e₁]
    rfl
  rw [e]
  exact ⟨_, rfl⟩

/-- **Equivariance of the transport**: `σ` on `E(Ω(E))` corresponds to `φσφ⁻¹` on `E'(Ω')`. -/
lemma transPt_act (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) (P : (E⁄(Ω E)).toAffine.Point) :
    transPt hC (Genuine.act E (galHom E σ) P) =
      CurvesJacobian.Cusp.act E' (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ)
        (transPt hC P) := by
  rcases P with _ | ⟨x, y, h⟩
  · change transPt hC (Genuine.act E _ 0) = CurvesJacobian.Cusp.act E' _ (transPt hC 0)
    simp only [map_zero]
  · have hg : ∀ z : Ω E, galHom E σ z = σ z := fun z => galEquiv_symm_apply E σ z
    obtain ⟨h₃, e₃⟩ : ∃ h', Genuine.act E (galHom E σ) (Affine.Point.some x y h) =
        Affine.Point.some (galHom E σ x) (galHom E σ y) h' := ⟨_, rfl⟩
    obtain ⟨h₁, e₁⟩ := transPt_some hC h
    obtain ⟨h₂, e₂⟩ := transPt_some hC h₃
    rw [e₃, e₂, e₁]
    obtain ⟨h₄, e₄⟩ : ∃ h', CurvesJacobian.Cusp.act E'
        (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ) (Affine.Point.some _ _ h₁) =
        Affine.Point.some (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ
          (omegaEquiv hC ((x - algebraMap K (Ω E) C.r) / algebraMap K (Ω E) (C.u : K) ^ 2)))
          (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ
          (omegaEquiv hC ((y - algebraMap K (Ω E) C.t - algebraMap K (Ω E) C.s *
            (x - algebraMap K (Ω E) C.r)) / algebraMap K (Ω E) (C.u : K) ^ 3))) h' := ⟨_, rfl⟩
    rw [e₄]
    refine some_ext ?_ ?_
    · rw [galConjMul_apply]
      try simp only [hg]
      change _ = omegaEquiv hC (σ ((omegaEquiv hC).symm (omegaEquiv hC _)))
      have hx : σ ((x - algebraMap K (Ω E) C.r) / algebraMap K (Ω E) (C.u : K) ^ 2) =
          (σ x - algebraMap K (Ω E) C.r) / algebraMap K (Ω E) (C.u : K) ^ 2 := by
        rw [map_div₀, map_sub, map_pow, fix_algebraMap, fix_algebraMap]
      rw [AlgEquiv.symm_apply_apply, hx]
    · rw [galConjMul_apply]
      try simp only [hg]
      change _ = omegaEquiv hC (σ ((omegaEquiv hC).symm (omegaEquiv hC _)))
      have hy : σ ((y - algebraMap K (Ω E) C.t - algebraMap K (Ω E) C.s *
          (x - algebraMap K (Ω E) C.r)) / algebraMap K (Ω E) (C.u : K) ^ 3) =
          (σ y - algebraMap K (Ω E) C.t - algebraMap K (Ω E) C.s *
          (σ x - algebraMap K (Ω E) C.r)) / algebraMap K (Ω E) (C.u : K) ^ 3 := by
        rw [map_div₀, map_sub, map_sub, map_mul, map_sub, map_pow, fix_algebraMap, fix_algebraMap,
          fix_algebraMap, fix_algebraMap]
      rw [AlgEquiv.symm_apply_apply, hy]

/-- **The transport of the generic point** is MR14's generic point `P_X` of `E'`. -/
lemma transPt_genericPoint :
    transPt hC (Genuine.genericPoint E) = CurvesJacobian.Cusp.ptX E' := by
  obtain ⟨h₁, e₁⟩ := transPt_some hC (nonsingular_generic E)
  obtain ⟨h₂, e₂⟩ : ∃ h', CurvesJacobian.Cusp.ptX E' = Affine.Point.some
      (embE E' (WeierstrassCurve.Affine.CoordinateRing.genX E'.toAffine))
      (embE E' (WeierstrassCurve.Affine.CoordinateRing.genY E'.toAffine)) h' := ⟨_, rfl⟩
  rw [Genuine.genericPoint, e₁, e₂]
  refine some_ext ?_ ?_
  · change omegaEquiv hC (xMod E C) = _
    rw [omegaEquiv_xMod]
    exact (embE_genX E').symm
  · change omegaEquiv hC (yMod E C) = _
    rw [omegaEquiv_yMod, yG, hemiOmegaEquiv_algebraMap]
    rfl

/-- **The transport of a rational point** is the rational point of `C • E = E'`. -/
lemma transPt_base (P : E.toAffine.Point) :
    transPt hC (Genuine.base E P) =
      Iut.Anabelian.pointMap E' (algebraMap K Ω') (pointCongr hC (vcEquiv C E P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · change transPt hC (Genuine.base E 0) =
      Iut.Anabelian.pointMap E' (algebraMap K Ω') (pointCongr hC (vcEquiv C E 0))
    simp only [map_zero]
    rfl
  · obtain ⟨h₅, e₅⟩ : ∃ h', Genuine.base E (Affine.Point.some x y h) =
        Affine.Point.some (algebraMap K (Ω E) x) (algebraMap K (Ω E) y) h' := ⟨_, rfl⟩
    obtain ⟨h₁, e₁⟩ := transPt_some hC h₅
    obtain ⟨h₂, e₂⟩ := pointCongr_some' hC ((nonsingular_vc C E x y).mp h)
    obtain ⟨h₆, e₆⟩ : ∃ h', Iut.Anabelian.pointMap E' (algebraMap K Ω')
        (Affine.Point.some (vcX C x) (vcY C x y) h₂) =
        Affine.Point.some (algebraMap K Ω' (vcX C x)) (algebraMap K Ω' (vcY C x y)) h' :=
      ⟨_, rfl⟩
    rw [e₅, e₁, vcEquiv_apply, vcPoint_some, e₂, e₆]
    refine some_ext ?_ ?_
    · rw [vcX, map_div₀, map_sub, map_pow, AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
      simp [map_div₀, map_sub, map_pow]
    · rw [vcY, map_div₀, map_sub, map_sub, map_mul, map_sub, map_pow, AlgEquiv.commutes,
        AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes,
        AlgEquiv.commutes]
      simp [map_div₀, map_sub, map_pow, map_mul]

/-- `φσφ⁻¹` fixes the rational points of `E'(Ω')`. -/
lemma act_pointMap (τ : Ω' ≃ₐ[K₀ K (coordT (xN E'))] Ω') (P : E'.toAffine.Point) :
    CurvesJacobian.Cusp.act E' τ (Iut.Anabelian.pointMap E' (algebraMap K Ω') P) =
      Iut.Anabelian.pointMap E' (algebraMap K Ω') P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · obtain ⟨h₆, e₆⟩ : ∃ h', Iut.Anabelian.pointMap E' (algebraMap K Ω')
        (Affine.Point.some x y h) =
        Affine.Point.some (algebraMap K Ω' x) (algebraMap K Ω' y) h' := ⟨_, rfl⟩
    obtain ⟨h₇, e₇⟩ : ∃ h', CurvesJacobian.Cusp.act E' τ (Affine.Point.some _ _ h₆) =
        Affine.Point.some (τ (algebraMap K Ω' x)) (τ (algebraMap K Ω' y)) h' := ⟨_, rfl⟩
    rw [e₆]
    exact e₇.trans (some_ext ((resK E' τ).commutes x) ((resK E' τ).commutes y))

/-- **The transport step**: if `φσφ⁻¹` moves MR14's division point `ptM ℓ` by the rational point
of `P₀ ∈ E(K)` and the `ℓ`-torsion of `E'(Ω')` is rational, then `σ` moves `Q_ℓ` (`divSys`) by
`P₀`. (Another `ℓ`-division point of the generic point differs from `ptM ℓ` by a rational
`ℓ`-torsion point, which `φσφ⁻¹` fixes.) -/
theorem act_Qpt_sub_of {σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E} (hσ : σ ∈ (dataXG E).HL) {ℓ : ℕ}
    [NeZero ℓ]
    (hrat : ∀ T : Pt', ℓ • T = 0 → ∃ P : E'.toAffine.Point,
      T = Iut.Anabelian.pointMap E' (algebraMap K Ω') P) {P₀ : E.toAffine.Point}
    (hcore : CurvesJacobian.Cusp.act E' (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ)
        (ptM E' ℓ) - ptM E' ℓ = transPt hC (Genuine.base E P₀)) :
    Genuine.act E (galHom E σ) (Qpt E ℓ) - Qpt E ℓ = Genuine.base E P₀ := by
  set σ' := galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ with hσ'
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have heff : effLevel ℓ = ℓ := by unfold effLevel; rw [if_neg (NeZero.ne ℓ)]
  have hQ : ℓ • Qpt E ℓ = Genuine.genericPoint E := by
    have h := (compatible_divSys_of_charZero E).2 ℓ 1 hℓ one_pos
    rw [mul_one, (compatible_divSys_of_charZero E).1] at h
    rw [Qpt, heff]; exact h
  have hσL : ∀ z ∈ (hemiData E').L, σ' z = z := fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp ((mem_HL_iff hC σ).mp hσ) z hz
  -- `T = φ(Q_ℓ) - ptM ℓ` is rational `ℓ`-torsion
  set T := transPt hC (Qpt E ℓ) - ptM E' ℓ with hT
  have hTt : ℓ • T = 0 := by
    rw [hT, smul_sub, ← map_nsmul, hQ, transPt_genericPoint, nsmul_ptM, sub_self]
  obtain ⟨P, hP⟩ := hrat T hTt
  have hfixT : CurvesJacobian.Cusp.act E' σ' T = T := by rw [hP, act_pointMap]
  apply transPt_injective hC
  rw [map_sub, transPt_act, ← hcore]
  have e : transPt hC (Qpt E ℓ) = ptM E' ℓ + T := by rw [hT]; abel
  rw [e, map_add, hfixT]
  abel

end Transport

/-! ### `ThetaRootField` for a model curve whose `M` contains the graph line -/

section Main

open WeierstrassCurve TateCurvesTheta Anabelian Anabelian.Genuine TemperedFundamentalGroups.Kummer
open Iut.Reconstruction.HemiGenuine

attribute [local instance] Classical.propDecidable

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point}
  {C : VariableChange K} (hC : C • E = t.tateCurve)

include hC in
omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] [t.tateCurve.IsElliptic]
  [E.IsElliptic] in
/-- The change of variables `C` identifies the `n`-torsion of `E(K)` with that of `E_q(K)`. -/
theorem card_torsionBy_vc (n : ℕ) :
    Nat.card (AddSubgroup.torsionBy E.toAffine.Point n) =
      Nat.card (t.tateCurve.toAffine.torsion n) := by
  refine Nat.card_congr (((vcEquiv C E).trans (pointCongr hC)).toEquiv.subtypeEquiv fun P => ?_)
  rw [AddSubgroup.torsionBy.nsmul_iff, WeierstrassCurve.Affine.mem_torsion_iff]
  change _ ↔ n • (pointCongr hC (vcEquiv C E P)) = 0
  rw [← map_nsmul, ← map_nsmul]
  exact ⟨fun h => by rw [h, map_zero, map_zero], fun h =>
    (vcEquiv C E).injective ((pointCongr hC).injective (h.trans (map_zero _).symm) |>.trans
      (map_zero _).symm)⟩

include hs in
/-- **`ThetaRootField` holds when `M` contains the graph line and `E[ℓ]` is rational**
(`ℓ` odd, level `j = ℓ − 1`, i.e. `N_j = 2ℓ`): every `σ` fixing the generic point whose
transport fixes MR14's level `K(E_{q^{2ℓ}})` satisfies `σ(Q_ℓ) − Q_ℓ ∈ M`.

Hypotheses: `hcard` (`|E_q(K)[ℓ]| = ℓ²`, i.e. `E[ℓ] ⊆ E(K)`) and `hM` (`M` contains every point
of `E(K)` whose Tate parameter in the coordinates of `C` is an `ℓ`-th root of unity: the graph
line `μ_ℓ`). Proof: `act_ptM_sub_eq_tP` on MR14's side and the transport `act_Qpt_sub_of`
(the choice of `Q_ℓ` in `divSys` changes the cocycle by nothing, since the rational `ℓ`-torsion
is fixed). -/
theorem thetaRootField_of (hℓ : Odd ℓ) {j : ℕ} (hj : j + 1 = ℓ)
    (hcard : Nat.card (t.tateCurve.toAffine.torsion ℓ) = ℓ ^ 2)
    (hM : ∀ P : E.toAffine.Point, (∃ ζ : Kˣ, ζ ^ ℓ = 1 ∧
      pointCongr hC (vcEquiv C E P) = tP t h2 h12 ζ) → P ∈ M) :
    ThetaRootField h2 h12 hs ℓ M hC j := by
  subst hj
  intro σ hσ hσQ
  set σ' := galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ with hσ'
  have hσL : ∀ z ∈ (hemiData t.tateCurve).L, σ' z = z := fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp ((mem_HL_iff hC σ).mp hσ) z hz
  obtain ⟨ζ, hζ, hcore⟩ := act_ptM_sub_eq_tP h2 h12 hs hℓ hcard σ' hσL hσQ
  set P₀ : E.toAffine.Point := (vcEquiv C E).symm ((pointCongr hC).symm (tP t h2 h12 ζ))
    with hP₀def
  have hP₀ : pointCongr hC (vcEquiv C E P₀) = tP t h2 h12 ζ := by simp [hP₀def]
  have hcore' : CurvesJacobian.Cusp.act t.tateCurve σ' (ptM t.tateCurve (j + 1)) -
      ptM t.tateCurve (j + 1) = transPt hC (Genuine.base E P₀) := by
    rw [transPt_base, hP₀, hcore]
    rfl
  have hrat : ∀ T : WeierstrassCurve.Affine.Point
      (t.tateCurve.toAffine.baseChange (FFClosure (curveE t.tateCurve))), (j + 1) • T = 0 →
      ∃ P : t.tateCurve.toAffine.Point, T = Iut.Anabelian.pointMap t.tateCurve
        (algebraMap K (FFClosure (curveE t.tateCurve))) P := fun T hT => by
    obtain ⟨c, hc⟩ := exists_base_odd t h2 h12 hℓ hcard hT
    exact ⟨_, hc⟩
  have key := act_Qpt_sub_of hC hσ hrat hcore'
  change galHom E σ ∈ Hgp E (j + 1) M false
  rw [mem_Hgp_false, key]
  have heff : effLevel (j + 1) = j + 1 := by unfold effLevel; rw [if_neg (by omega)]
  refine ⟨P₀, ⟨hM P₀ ⟨ζ, hζ, hP₀⟩, ?_⟩, rfl⟩
  rw [heff]
  change (j + 1) • P₀ = 0
  apply (vcEquiv C E).injective
  apply (pointCongr hC).injective
  rw [map_nsmul, map_nsmul, hP₀, ← tP_pow, hζ, tP_one, map_zero, map_zero]

end Main
end Iut.EtaleTheta.CoordChange

end

skip_premise_index
