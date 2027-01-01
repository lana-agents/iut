/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TateCurvesTheta.TateCurve.TateUniformization
import TateCurvesTheta.TateCurve.CoordinateBaseChange
import TateCurvesTheta.TateCurve.TatePointOnCurve
import Iut.Cor312.ThetaData.VariableChangePoint

/-!
# Tate points over complete extensions, and their Galois equivariance (WP-DOV)

Let `k` be a complete ultrametric normed field, `t` a Tate parameter over `k`, `E_q = t.tateCurve`
and `A` a complete ultrametric normed field which is a normed `k`-algebra with `‖2‖ = 1`,
`12 ≠ 0`. This file **defines** the Tate point map over `A`, in the coordinates of `E_q` base
changed to `A`,

  `tpA : Aˣ → E_q(A)`,  `u ↦ (X(u), Y(u))` (`0` on `q^ℤ`),

(tate-curves-theta's `tatePoint` for `t.baseChange A`, transported along
`E_q ×_k A = E_{q,A}`), and **proves** (no named hypothesis):

* `tpA_mul`: it is a homomorphism (tate-curves-theta's `tatePoint_mul`);
* `tpA_eq_zero_iff`: its kernel is `q^ℤ`;
* `tpA_map`: for an isometric `k`-algebra endomorphism `σ` of `A`,
  `σ(tpA u) = tpA(σ u)` (the Tate series commute with `σ`);
* `addOrderOf_tpA_root`: for a primitive `N`-th root of unity `ζ ∈ A`, `tpA ζ` has additive
  order `N`.
-/

open WeierstrassCurve TateCurvesTheta Iut.Anabelian

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance low] Classical.propDecidable

namespace Iut.EtaleTheta.GaussTate

variable {k : Type*} [NormedField k] [CompleteSpace k] [IsUltrametricDist k] (t : TateParameter k)
variable (A : Type*) [NormedField A] [CompleteSpace A] [IsUltrametricDist A] [NormedAlgebra k A]

lemma tateCurve_baseChange : t.tateCurve⁄A = (t.baseChange A).tateCurve :=
  t.map_tateCurve A

section Coords

variable {K : Type*} [Field K] {W : WeierstrassCurve K}

lemma eq_of_ptXY' {F : Type*} [Field F] {W : WeierstrassCurve F} {P Q : W.toAffine.Point}
    (h0 : P = 0 ↔ Q = 0) (hx : ptX P = ptX Q) (hy : ptY P = ptY Q) : P = Q := by
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (h0.mp rfl) (Affine.Point.some_ne_zero _)
  · exact absurd (h0.mpr rfl) (Affine.Point.some_ne_zero _)
  · exact some_ext hx hy

lemma ptX_map' {B B' : Type*} [Field B] [Field B'] [Algebra K B] [Algebra K B'] (f : B →ₐ[K] B')
    (P : (W⁄B).toAffine.Point) : ptX (Affine.Point.map (W' := W) f P) = f (ptX P) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_zero f).symm
  · rfl

lemma ptY_map' {B B' : Type*} [Field B] [Field B'] [Algebra K B] [Algebra K B'] (f : B →ₐ[K] B')
    (P : (W⁄B).toAffine.Point) : ptY (Affine.Point.map (W' := W) f P) = f (ptY P) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_zero f).symm
  · rfl

lemma map_eq_zero_iff' {B B' : Type*} [Field B] [Field B'] [Algebra K B] [Algebra K B']
    (f : B →ₐ[K] B') (P : (W⁄B).toAffine.Point) :
    Affine.Point.map (W' := W) f P = 0 ↔ P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨fun _ => rfl, fun _ => map_zero _⟩
  · exact ⟨fun h' => absurd h' (Affine.Point.some_ne_zero _),
      fun h' => absurd h' (Affine.Point.some_ne_zero _)⟩

end Coords

variable {A}

/-- **The Tate point map over `A`** in the coordinates of `E_q ×_k A`. -/
def tpA (h12 : TameResidueChar A) (u : Aˣ) : (t.tateCurve⁄A).toAffine.Point :=
  (pointCongr (tateCurve_baseChange t A)).symm
    ((t.baseChange A).tatePoint (fun _ hu => (t.baseChange A).tatePoint_mem' h12.2 hu) h12 u)

variable (h12 : TameResidueChar A)

lemma ptX_tpA {u : Aˣ} (hu : u ∉ (t.baseChange A).qpowers) :
    ptX (tpA t h12 u) = (t.baseChange A).X u := by
  rw [tpA, ptX_pointCongr_symm, TateParameter.tatePoint_of_notMem _ _ _ hu]
  rfl

lemma ptY_tpA {u : Aˣ} (hu : u ∉ (t.baseChange A).qpowers) :
    ptY (tpA t h12 u) = (t.baseChange A).Y u := by
  rw [tpA, ptY_pointCongr_symm, TateParameter.tatePoint_of_notMem _ _ _ hu]
  rfl

lemma tpA_mul (u v : Aˣ) : tpA t h12 (u * v) = tpA t h12 u + tpA t h12 v := by
  rw [tpA, tpA, tpA, TateParameter.tatePoint_mul, map_add]

lemma tpA_one : tpA t h12 1 = 0 := by
  rw [tpA, TateParameter.tatePoint_one, map_zero]

lemma tpA_eq_zero_iff (u : Aˣ) : tpA t h12 u = 0 ↔ u ∈ (t.baseChange A).qpowers := by
  rw [tpA, AddEquiv.map_eq_zero_iff, TateParameter.tatePoint_eq_zero_iff]

lemma tpA_pow (u : Aˣ) (n : ℕ) : tpA t h12 (u ^ n) = n • tpA t h12 u := by
  induction n with
  | zero => rw [pow_zero, tpA_one, zero_smul]
  | succ n ih => rw [pow_succ, tpA_mul, ih, succ_nsmul]

/-- A unit of norm `1` lies in `q^ℤ` only if it is `1`. -/
lemma mem_qpowers_of_norm_one {u : Aˣ} (hu : ‖(u : A)‖ = 1) :
    u ∈ (t.baseChange A).qpowers ↔ u = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ one_mem _⟩
  obtain ⟨n, hn⟩ := (TateParameter.mem_qpowers_iff _ u).1 h
  have hq := (t.baseChange A).norm_lt_one
  have hq0 := (t.baseChange A).norm_q_pos
  have hnorm : ‖((t.baseChange A).q : A)‖ ^ n = 1 := by
    have := congrArg norm hn
    rwa [norm_mul, norm_zpow, hu, mul_one, norm_one] at this
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · have : 1 < ‖((t.baseChange A).q : A)‖ ^ n := one_lt_zpow_of_neg₀ hq0 hq h
      linarith
    · exact h
    · have : ‖((t.baseChange A).q : A)‖ ^ n < 1 := zpow_lt_one₀ hq0 hq h
      linarith
  rw [hn0, zpow_zero, one_mul] at hn
  exact Units.ext hn

lemma norm_of_pow_eq_one {u : Aˣ} {N : ℕ} (hN : 0 < N) (h : u ^ N = 1) : ‖(u : A)‖ = 1 := by
  have h' : ‖(u : A)‖ ^ N = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 h'

/-- **The Tate point of a primitive `N`-th root of unity has order `N`** (proved). -/
theorem addOrderOf_tpA_root {ζ : Aˣ} {N : ℕ} (hN : 0 < N) (hζ : IsPrimitiveRoot ζ N) :
    addOrderOf (tpA t h12 ζ) = N := by
  have hz : ∀ n : ℕ, n • tpA t h12 ζ = 0 ↔ ζ ^ n = 1 := fun n => by
    rw [← tpA_pow, tpA_eq_zero_iff, mem_qpowers_of_norm_one t]
    refine norm_of_pow_eq_one (N := N) hN ?_
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [addOrderOf_eq_iff hN]
  refine ⟨(hz N).2 hζ.pow_eq_one, fun m hm hm0 h => ?_⟩
  exact hζ.pow_ne_one_of_pos_of_lt hm0.ne' hm ((hz m).1 h)

/-! ### Equivariance -/

section Equivariance

variable {σ : A →ₐ[k] A} (hσ : ∀ a, ‖σ a‖ = ‖a‖)

include hσ

lemma continuous_of_isometric : Continuous σ :=
  (AddMonoidHomClass.isometry_of_norm σ hσ).continuous

lemma map_tsum_of_isometric {ι : Type*} {f : ι → A} (hf : Summable f) :
    σ (∑' i, f i) = ∑' i, σ (f i) :=
  ((hf.hasSum.map σ (continuous_of_isometric hσ)).tsum_eq).symm

lemma σ_q : σ ((t.baseChange A).q : A) = ((t.baseChange A).q : A) := by
  rw [TateParameter.baseChange_q_coe, AlgHom.commutes]

lemma σ_eisenstein (n : ℕ) :
    σ ((t.baseChange A).eisenstein n) = (t.baseChange A).eisenstein n := by
  rw [← TateParameter.algebraMap_eisenstein, AlgHom.commutes]

lemma σ_X (u : Aˣ) : σ ((t.baseChange A).X u) = (t.baseChange A).X (Units.map σ.toMonoidHom u) := by
  rw [TateParameter.X_apply, TateParameter.X_apply, map_sub, map_mul, map_ofNat,
    σ_eisenstein t hσ, map_tsum_of_isometric hσ ((t.baseChange A).Xterm_summable u)]
  congr 1
  refine tsum_congr fun n => ?_
  rw [TateParameter.Xterm_apply, TateParameter.Xterm_apply, map_div₀, map_pow, map_sub, map_one,
    map_mul, map_zpow₀, σ_q t hσ]
  rfl

lemma σ_Y (u : Aˣ) : σ ((t.baseChange A).Y u) = (t.baseChange A).Y (Units.map σ.toMonoidHom u) := by
  rw [TateParameter.Y_apply, TateParameter.Y_apply, map_add,
    σ_eisenstein t hσ, map_tsum_of_isometric hσ ((t.baseChange A).Yterm_summable u)]
  congr 1
  refine tsum_congr fun n => ?_
  rw [TateParameter.Yterm_apply, TateParameter.Yterm_apply, map_div₀, map_pow, map_pow, map_sub,
    map_one, map_mul, map_zpow₀, σ_q t hσ]
  rfl

lemma mem_qpowers_map_iff (u : Aˣ) :
    Units.map σ.toMonoidHom u ∈ (t.baseChange A).qpowers ↔ u ∈ (t.baseChange A).qpowers := by
  rw [TateParameter.mem_qpowers_iff, TateParameter.mem_qpowers_iff]
  refine exists_congr fun n => ?_
  have h : ((t.baseChange A).q : A) ^ n * ((Units.map σ.toMonoidHom u : Aˣ) : A) =
      σ (((t.baseChange A).q : A) ^ n * (u : A)) := by
    rw [map_mul, map_zpow₀, σ_q t hσ]
    rfl
  rw [h]
  constructor
  · intro h1
    exact σ.toRingHom.injective (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, map_one])
  · intro h1
    rw [h1, map_one]

/-- **The Tate point map commutes with isometric `k`-algebra endomorphisms** (proved). -/
theorem tpA_map (u : Aˣ) :
    Affine.Point.map (W' := t.tateCurve) σ (tpA t h12 u) =
      tpA t h12 (Units.map σ.toMonoidHom u) := by
  classical
  by_cases hu : u ∈ (t.baseChange A).qpowers
  · have hu' := (mem_qpowers_map_iff t hσ u).2 hu
    rw [(tpA_eq_zero_iff t h12 u).2 hu, (tpA_eq_zero_iff t h12 _).2 hu', map_zero]
  · have hu' : Units.map σ.toMonoidHom u ∉ (t.baseChange A).qpowers :=
      fun h => hu ((mem_qpowers_map_iff t hσ u).1 h)
    refine eq_of_ptXY' ?_ ?_ ?_
    · rw [map_eq_zero_iff', tpA_eq_zero_iff, tpA_eq_zero_iff]
      exact ⟨fun h => absurd h hu, fun h => absurd h hu'⟩
    · rw [ptX_map', ptX_tpA t h12 hu, ptX_tpA t h12 hu', σ_X t hσ]
    · rw [ptY_map', ptY_tpA t h12 hu, ptY_tpA t h12 hu', σ_Y t hσ]

end Equivariance

end Iut.EtaleTheta.GaussTate
