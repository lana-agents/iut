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

include h2 in
/-- **The level coordinates of `Ÿ'_2` are `[2]^*x`, `[2]^*y`** (identity principle on Tate values:
`(sqrtPow hs 2) = t`, and `[2]^*x` has the value `X(u²)` at `u`). -/
theorem levelCoords_zero :
    (levelCoords h2 h12 hs 0).1 =
        pb t.tateCurve 2 (algebraMap (TateRing t) (TateField t) (xE t.tateCurve)) ∧
      (levelCoords h2 h12 hs 0).2 =
        pb t.tateCurve 2 (algebraMap (TateRing t) (TateField t) (mkT t Polynomial.X)) := by
  have hval : LevelVals h12 hs (N := 2 * (0 + 1)) (Nat.mul_pos two_pos (Nat.succ_pos 0))
      (pb t.tateCurve 2 (algebraMap (TateRing t) (TateField t) (xE t.tateCurve)))
      (pb t.tateCurve 2 (algebraMap (TateRing t) (TateField t) (mkT t Polynomial.X))) := by
    intro u hu hu4
    have hψ := evalTate_psiTwo_ne h2 h12 hu hu4
    obtain ⟨hum, hv⟩ := hasTateValue_mulByNHom (m := 2) h2 hu hψ
    rw [sqrtPow_two_eq hs]
    refine ⟨?_, ?_⟩
    · have h1 := hv (xE t.tateCurve)
      rw [algebraMap_mulByNHom_eq_pb t.tateCurve 2,
        show xE t.tateCurve = mkT t (Polynomial.C Polynomial.X) from rfl, evalTate_mkT,
        Polynomial.evalEval_C, Polynomial.eval_X] at h1
      exact h1
    · have h1 := hv (mkT t Polynomial.X)
      rw [algebraMap_mulByNHom_eq_pb t.tateCurve 2, evalTate_mkT] at h1
      simpa using h1
  exact ⟨(eq_levelCoords h2 h12 hs 0 hval).1.symm, (eq_levelCoords h2 h12 hs 0 hval).2.symm⟩

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `[2]^*x` is the `x`-coordinate of the generic double (`mulByTwoEndo`). -/
lemma pb_two_genX (h2K : (2 : K) ≠ 0) :
    pb t.tateCurve 2 (genX t.tateCurve.toAffine) =
      mulByTwoEndo h2K (genX t.tateCurve.toAffine) := by
  classical
  simp only [pb, mulByNEndoAlgHom_apply]
  rw [mulByNEndo_genX, two_nsmul, genericPoint_add_self h2K]
  rfl

set_option maxHeartbeats 1000000 in
-- the Tate parameter `sqrtPow hs 2` is `t` only propositionally
include h2 in
/-- **`σ` fixing `K(E_{q²})` and `√(τ − X(s))` fixes `K(E_q[2])`** (the `L 0`-half of
`ThetaYddCompat`, on the Tate curve): for `σ ∈ Gal(Ω/K(τ))` fixing `levelQN 0` and a square root
`w` of `τ − X(s)` (`s² = q`), `σ` fixes the field `mulByNField 2` of the `[2]`-covering. -/
theorem fix_mulByNField_two (σ : Ω ≃ₐ[K₀ K τ] Ω) (hσ : σ ∈ (levelQN h2 h12 hs 0).fixingSubgroup)
    {w : Ω} (hw : w ^ 2 = τ - algebraMap K Ω (t.X s)) (hσw : σ w = w) :
    ∀ z ∈ mulByNField t.tateCurve 2, σ z = z := by
  classical
  haveI := isElliptic_sqrtPow h12 hs 0
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨zx, -, hρz, -, -⟩ := exists_iota_xy h2 h12 hs 0
  obtain ⟨hgX, hgY⟩ := levelCoords_zero h2 h12 hs
  set T := sqrtPow hs (2 * (0 + 1)) (Nat.mul_pos two_pos (Nat.succ_pos 0)) with hTdef
  have hTt : T = t := sqrtPow_two_eq hs
  have hsT : s ^ 2 = T.q := by rw [hTdef, sqrtPow_q]; norm_num
  set ι : TateField T →ₐ[K] Ω := (mulByNEmb t.tateCurve (2 * (2 * (0 + 1)))).comp
      (pullbackT (levelCoords h2 h12 hs 0).1 (levelCoords h2 h12 hs 0).2
        (isTPoint_levelCoords h2 h12 hs 0) (transcendental_levelCoords h2 h12 hs 0)) with hιdef
  set ρ := transT h12 (offOrbit_neg_one T h2) with hρdef
  have hfix : ∀ c, ρ c = c → σ (ι c) = ι c := fun c hc =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
      (IntermediateField.subset_adjoin _ _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩)
  -- `ι` on the generators: `ι(x) = φ₂(x)`, `ι(y) = φ₂(y)`
  have hm42 := mulByNEmb_comp_pb_mul (E := t.tateCurve) (m := 2) 2
  have hιX : ι (genX T.tateCurve.toAffine) =
      mulByNEmb t.tateCurve 2 (genX t.tateCurve.toAffine) := by
    rw [hιdef, AlgHom.comp_apply]
    erw [pullbackT_genX]
    rw [hgX]
    exact DFunLike.congr_fun hm42 _
  have hιY : ι (genY T.tateCurve.toAffine) =
      mulByNEmb t.tateCurve 2 (genY t.tateCurve.toAffine) := by
    rw [hιdef, AlgHom.comp_apply]
    erw [pullbackT_genY]
    rw [hgY]
    exact DFunLike.congr_fun hm42 _
  -- the `2`-torsion points `P(s)`, `P(−1)` of `E_T`
  have hmem : ∀ v : Kˣ, (∀ n : ℤ, (T.q : K) ^ n * (v : K) ≠ 1) →
      T.tateCurve.toAffine.Equation (T.X v) (T.Y v) := fun v hv => T.tatePoint_mem' h12 hv
  have tame : TameResidueChar K := ⟨h2, h12⟩
  have hsn : s ∉ T.qpowers := by simpa using pm_s_notMem hsT 1 (by simp)
  have hss : s * s ∈ T.qpowers := ⟨1, by
    change T.q ^ (1 : ℤ) = s * s
    rw [zpow_one, ← hsT, sq]⟩
  have hn1 : (-1 : Kˣ) ∉ T.qpowers := fun h =>
    ((T.mem_qpowers_iff _).1 h).elim fun n hn => offOrbit_neg_one T h2 n hn
  have hn11 : (-1 : Kˣ) * -1 ∈ T.qpowers := by rw [neg_one_mul, neg_neg]; exact one_mem _
  have hYs := tate_Y_twoTors T h2 h12 hsn hss
  have hY1 := tate_Y_twoTors T h2 h12 hn1 hn11
  have hoff : OffOrbit T s := fun n hn => hsn ((T.mem_qpowers_iff s).2 ⟨n, hn⟩)
  have hPs : T.tateCurve.toAffine.Equation (T.X s) (-T.X s / 2) := hYs ▸ tateEquation h12 hoff
  have het : T.X s ≠ T.X (-1) := by
    intro h
    have hpt : T.tatePoint hmem tame s = T.tatePoint hmem tame (-1) := by
      rw [T.tatePoint_of_notMem hmem tame hsn, T.tatePoint_of_notMem hmem tame hn1,
        Point.some.injEq]
      exact ⟨h, by rw [hYs, hY1, h]⟩
    have hm : (-1 : Kˣ) * s ∈ T.qpowers := by
      rw [← T.tatePoint_eq_zero_iff hmem tame, T.tatePoint_mul, hpt, ← T.tatePoint_mul,
        neg_one_mul, neg_neg, T.tatePoint_one]
    exact pm_s_notMem hsT (-1) (by simp) hm
  -- the anti-invariant element `g = √([2]^*x − X(s))`
  set g := TwoTors.sqrtTT T.tateCurve.toAffine (T.X s) with hgdef
  have hρg : ρ g = -g :=
    TwoTors.translateEndo_sqrtTT (tateCurve_a₁ T) (tateCurve_a₂ T) (tateCurve_a₃ T) h2K hPs
      (tateEquation h12 (offOrbit_neg_one T h2)) hY1 het
  have hg2 : ι g ^ 2 = τ - algebraMap K Ω (t.X s) := by
    rw [← map_pow, TwoTors.sqrtTT_sq (tateCurve_a₁ T) (tateCurve_a₂ T) (tateCurve_a₃ T) h2K hPs,
      map_sub, AlgHom.commutes,
      TwoTors.map_mulByTwoEndo_genX (tateCurve_a₁ T) (tateCurve_a₂ T) (tateCurve_a₃ T) h2K ι,
      hιX, hιY, hTt,
      ← TwoTors.map_mulByTwoEndo_genX (tateCurve_a₁ t) (tateCurve_a₂ t) (tateCurve_a₃ t) h2K
        (mulByNEmb t.tateCurve 2), ← pb_two_genX h2K, ← AlgHom.comp_apply,
      mulByNEmb_comp_pb, embE_genX]
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow two_ne_zero, eq_comm, sub_eq_zero] at hg2
    exact transcendental_tau t.tateCurve (hg2 ▸ isAlgebraic_algebraMap _)
  have h2F : (2 : TateField T) ≠ 0 := by
    have h := (algebraMap K (TateField T)).injective.ne h2K
    rwa [map_ofNat, map_zero] at h
  have h2Ω : (2 : Ω) ≠ 0 := by
    have h := (algebraMap K Ω).injective.ne h2K
    rwa [map_ofNat, map_zero] at h
  have hall := fix_of_involution_of_sign (B := K₀ K τ) ι ρ (transT_transT_negOne h2 h12 T) h2F
    h2Ω hρz hρg hg0 σ hfix (hw.trans hg2.symm) hσw
  have hext : ((σ : Ω ≃ₐ[K₀ K τ] Ω).toAlgHom.restrictScalars K).comp
      (mulByNEmb t.tateCurve 2) = mulByNEmb t.tateCurve 2 := by
    refine algHom_ext_genXY ?_ ?_
    · change σ (mulByNEmb t.tateCurve 2 (genX t.tateCurve.toAffine)) = _
      rw [← hιX]
      exact hall _
    · change σ (mulByNEmb t.tateCurve 2 (genY t.tateCurve.toAffine)) = _
      rw [← hιY]
      exact hall _
  rintro _ ⟨f, rfl⟩
  exact DFunLike.congr_fun hext f

end Level

end Iut.EtaleTheta
