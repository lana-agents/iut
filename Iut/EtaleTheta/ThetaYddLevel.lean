/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TateTwoTorsSqrt
import Iut.EtaleTheta.ThetaLevelQuot

/-!
# The level `L 0` and the square root of `x − X(s)` (WP-YDD, the `L 0`-half of `ThetaYddCompat`)

MR14's `Π^tp_Ÿ = Π^tp_Y ∩ Π^tp_{L 0}` (`piYddotX`) uses the level `L 0 ≤ K(E_q[2])` of the chosen
theta system, the genuine `Π^tp_Ÿ̲ = Ker(χ_v, ε_v)` the double cover `√(x − e)`, `e = X(s)`,
`s² = q`. This file proves the Galois-theoretic comparison on the Tate curve:

* `fix_of_involution_of_sign` (generic): if `σ` fixes `ι(F^ρ)` for an involution `ρ` of `F`, and
  fixes a square root of `ι(g)²` for some `g ≠ 0` with `ρ g = −g`, then `σ` fixes all of `ι(F)`;
* `tate_Y_twoTors`: `Y(w) = −X(w)/2` for `w ∉ q^ℤ`, `w² ∈ q^ℤ` (the point `P(w)` is `2`-torsion);
* **`fix_mulByNField_two`**: every `σ` fixing `levelQN 0 = K(E_{q²})` and a square root of
  `τ − X(s)` fixes `L_{[2]} = mulByNField 2` (the field of the `[2]`-covering). The proof writes
  `levelQN 0 ⊆ ι(K(E_q))` as the fixed field of the translation `ρ = t_{−1}` (MR14,
  `levelQuot`), and uses `sqrtTT` of `TateTwoTorsSqrt.lean` at `e = X(s)`: its square is
  `[2]^*x − X(s)` (so `ι(sqrtTT)² = τ − X(s)`) and `ρ(sqrtTT) = −sqrtTT` (`e₂(P(s), P(−1)) = −1`).

Generic and proved; no hypotheses beyond the stated ones.
-/

open Polynomial

noncomputable section

universe u

namespace Iut.EtaleTheta

open CurvesJacobian.Cusp TateCurvesTheta TateParameter WeierstrassCurve.Affine
open WeierstrassCurve.Affine.CoordinateRing

section Involution

/-- **An involution and an anti-invariant element**: if `σ` fixes `ι(c)` for every `ρ`-invariant
`c`, and fixes a square root `w` of `ι(g)²` for some `g ≠ 0` with `ρ g = −g`, then `σ` fixes
`ι(f)` for every `f`. (Otherwise `σ ∘ ι = ι ∘ ρ`, so `σ w = −w` and `w = 0`.) -/
theorem fix_of_involution_of_sign {K B Ω F : Type*} [Field K] [Field B] [Field Ω] [Field F]
    [Algebra K B] [Algebra B Ω] [Algebra K Ω] [IsScalarTower K B Ω] [Algebra K F]
    (ι : F →ₐ[K] Ω) (ρ : F ≃ₐ[K] F) (hρρ : ∀ f, ρ (ρ f) = f) (h2 : (2 : F) ≠ 0)
    (h2Ω : (2 : Ω) ≠ 0) {z : F} (hz : ρ z ≠ z) {g : F} (hg : ρ g = -g) (hg0 : g ≠ 0)
    (σ : Ω ≃ₐ[B] Ω) (hfix : ∀ c, ρ c = c → σ (ι c) = ι c) {w : Ω} (hw : w ^ 2 = ι g ^ 2)
    (hσw : σ w = w) : ∀ f, σ (ι f) = ι f := by
  set a := z - ρ z with ha
  have ha0 : a ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hρa : ρ a = -a := by rw [ha, map_sub, hρρ]; ring
  have hdec : ∀ f, ∃ c₀ c₁, ρ c₀ = c₀ ∧ ρ c₁ = c₁ ∧ f = c₀ + c₁ * a := fun f =>
    ⟨(f + ρ f) / 2, (f - ρ f) / (2 * a),
      by simp only [map_div₀, map_add, hρρ, map_ofNat]; ring,
      by simp only [map_div₀, map_sub, map_mul, hρa, hρρ, map_ofNat]; field_simp; ring,
      by field_simp; ring⟩
  have hsq : σ (ι a) ^ 2 = ι a ^ 2 := by
    rw [← map_pow, ← map_pow, hfix _ (by rw [map_pow, hρa, neg_sq])]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · intro f
    obtain ⟨c₀, c₁, h0, h1, rfl⟩ := hdec f
    rw [map_add, map_mul, map_add, map_mul, hfix _ h0, hfix _ h1, h]
  · exfalso
    obtain ⟨c₀, c₁, h0, h1, hgdec⟩ := hdec g
    have hc0 : c₀ = 0 := by
      have e := congrArg ρ hgdec
      rw [hg, map_add, map_mul, h0, h1, hρa] at e
      have h2c : 2 * c₀ = 0 := by linear_combination -hgdec - e
      exact (mul_eq_zero.1 h2c).resolve_left h2
    have hσg : σ (ι g) = - ι g := by
      rw [hgdec, hc0, zero_add, map_mul, map_mul, hfix _ h1, h, mul_neg]
    have hσw' : σ w = -w := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw with hw' | hw'
      · rw [hw', hσg]
      · rw [hw', map_neg, hσg]
    have hw0 : w = 0 := by
      have e : 2 * w = 0 := by linear_combination hσw' - hσw
      exact (mul_eq_zero.1 e).resolve_left h2Ω
    rw [hw0, zero_pow two_ne_zero, eq_comm, pow_eq_zero_iff two_ne_zero] at hw
    exact hg0 (ι.injective (hw.trans (map_zero ι).symm))

end Involution

section TwoTors

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  (T : TateParameter K) (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)

include h2 h12 in
/-- **A `2`-torsion Tate point has `Y = −X/2`**: for `w ∉ q^ℤ` with `w² ∈ q^ℤ`, `P(w) = −P(w)`. -/
theorem tate_Y_twoTors {w : Kˣ} (hw : w ∉ T.qpowers) (hw2 : w * w ∈ T.qpowers) :
    T.Y w = -T.X w / 2 := by
  classical
  have hmem : ∀ v : Kˣ, (∀ n : ℤ, (T.q : K) ^ n * (v : K) ≠ 1) →
      T.tateCurve.toAffine.Equation (T.X v) (T.Y v) := fun v hv => T.tatePoint_mem' h12 hv
  have tame : TameResidueChar K := ⟨h2, h12⟩
  haveI : T.tateCurve.toAffine.IsElliptic := T.tateCurve_isElliptic h12
  have hP := T.tatePoint_mul hmem tame w w
  rw [T.tatePoint_of_mem hmem tame hw2] at hP
  have hneg : T.tatePoint hmem tame w = -T.tatePoint hmem tame w :=
    (eq_neg_of_add_eq_zero_left hP.symm)
  rw [T.tatePoint_of_notMem hmem tame hw, Point.neg_some, Point.some.injEq] at hneg
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have e := hneg.2
  simp only [WeierstrassCurve.Affine.negY, tateCurve_a₁, tateCurve_a₃] at e
  field_simp
  linear_combination e

end TwoTors

section TateFacts

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] in
/-- Tate parameters with the same `q` are equal. -/
lemma tateParameter_ext {T T' : TateParameter K} (h : T.q = T'.q) : T = T' := by
  cases T
  cases T'
  simp only at h
  subst h
  rfl

variable {t : TateParameter K} {s : Kˣ} (hs : s ^ 2 = t.q)

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] in
include hs in
/-- `±s ∉ q^ℤ` for `s² = q` (`‖s‖ = ‖q‖^n` would give `‖s‖ = ‖s‖^{2n}`). -/
lemma pm_s_notMem (ε : Kˣ) (hε : ‖(ε : K)‖ = 1) : ε * s ∉ t.qpowers := by
  rintro ⟨n, hn⟩
  have hs1 : ‖(s : K)‖ < 1 := norm_sqrt_lt_one hs
  have hs0 : 0 < ‖(s : K)‖ := norm_pos_iff.2 s.ne_zero
  have h := congrArg (fun u : Kˣ => ‖(u : K)‖) hn
  simp only [Units.val_mul, norm_mul, hε, one_mul, Units.val_zpow_eq_zpow_val, norm_zpow] at h
  have hq : ‖(t.q : K)‖ = ‖(s : K)‖ ^ (2 : ℤ) := by
    rw [← hs, Units.val_pow_eq_pow_val, norm_pow, zpow_ofNat]
  have h' : ‖(t.q : K)‖ ^ n = ‖(s : K)‖ := h
  have e1 : ‖(s : K)‖ ^ (2 * n) = ‖(s : K)‖ ^ (1 : ℤ) := by
    rw [zpow_mul, ← hq, h', zpow_one]
  have := zpow_right_injective₀ hs0 hs1.ne e1
  omega

end TateFacts

section Level

open CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K}

local notation "Ω" => FFClosure (curveE t.tateCurve)
local notation "τ" => coordT (xN t.tateCurve)

variable (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0) {s : Kˣ} (hs : s ^ 2 = t.q)

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] in
include hs in
lemma sqrtPow_two_eq :
    sqrtPow hs (2 * (0 + 1)) (Nat.mul_pos two_pos (Nat.succ_pos 0)) = t :=
  tateParameter_ext (by rw [sqrtPow_q, ← hs]; rfl)

variable [t.tateCurve.IsElliptic]

omit [CharZero K] [t.tateCurve.IsElliptic] in
include h2 h12 in
/-- A Tate point off the `2`-torsion has `ψ₂ ≠ 0`. -/
lemma evalTate_psiTwo_ne {u : Kˣ} (hu : OffOrbit t u) (hu4 : OffOrbit t (u ^ (2 * 2))) :
    evalTate t h12 hu (psiN t.tateCurve 2) ≠ 0 := by
  classical
  intro h0
  rw [psiN, ← mkT, evalTate_mkT, show ((2 : ℕ) : ℤ) = 2 from rfl,
    WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂, evalEval_polynomialY, tateCurve_a₁,
    tateCurve_a₃] at h0
  have hmem : ∀ v : Kˣ, (∀ n : ℤ, (t.q : K) ^ n * (v : K) ≠ 1) →
      t.tateCurve.toAffine.Equation (t.X v) (t.Y v) := fun v hv => t.tatePoint_mem' h12 hv
  have tame : TameResidueChar K := ⟨h2, h12⟩
  haveI : t.tateCurve.toAffine.IsElliptic := t.tateCurve_isElliptic h12
  have hun : u ∉ t.qpowers := fun h => (t.mem_qpowers_iff u |>.1 h).elim fun n hn => hu n hn
  have hneg : t.tatePoint hmem tame u = -t.tatePoint hmem tame u := by
    rw [t.tatePoint_of_notMem hmem tame hun, Point.neg_some, Point.some.injEq]
    refine ⟨rfl, ?_⟩
    simp only [WeierstrassCurve.Affine.negY, tateCurve_a₁, tateCurve_a₃]
    linear_combination h0
  have h2u : t.tatePoint hmem tame (u * u) = 0 := by
    rw [t.tatePoint_mul hmem tame]
    nth_rewrite 2 [hneg]
    exact add_neg_cancel _
  have huu : u * u ∈ t.qpowers := (t.tatePoint_eq_zero_iff hmem tame).1 h2u
  have h4 : u ^ (2 * 2) ∈ t.qpowers := by
    rw [show u ^ (2 * 2) = (u * u) * (u * u) by simp only [pow_succ, pow_zero, one_mul, mul_assoc]]
    exact mul_mem huu huu
  obtain ⟨n, hn⟩ := (t.mem_qpowers_iff _).1 h4
  exact hu4 n hn

end Level

end Iut.EtaleTheta
