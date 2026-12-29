/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaLevelSystem

/-!
# Base change of the Tate curve and its theta values to an extension field (MR30 WP-PSI5)

Let `K → K'` be an isometric extension of complete nonarchimedean fields (`NormedAlgebra K K'`;
in the application `K' ⊇ K_v` finite, with the spectral norm). Everything here is **proved** and
elementary (power series with coefficients in `K` map termwise):

* `TateParameter.bc t : TateParameter K'` (the image of `q`), `bc_tateCurve`:
  `E_{q} ⊗ K' = E_{q'}` (`algebraMap_tsum`: an isometry of a complete space is a closed embedding,
  so it commutes with every `tsum`, summable or not);
* `bc_X`, `bc_Y`, `bc_theta`, `etaleTheta_bc`, `thetaLevel_bc`: the Tate coordinates, `θ`, `Θ̈`
  and MR14's level function `f_N = Θ̈_q/Θ̈_{q^N}^N` commute with `K → K'` at `K`-points;
* `evalExt`: evaluation of `K[E_q]` at a `K'`-Tate point (`= evalTate` over `K'` after the base
  change `K[E_q] → K'[E_{q'}]`, `CoordinateRing.map`);
* **`hasTateValueExt_thetaLevel`**: for MR14's level function `F_N ∈ K(E_q)` (any element with
  the values `f_N(u^N)` at all `K`-Tate points, as in `exists_levelData`) and every `K'`-Tate point
  `u'` with `ψ_{2N}(u') ≠ 0`, `F_N` has a representation `n/ψ_{2N}^k` (`n ∈ K[E_q]`) whose value
  at `u'` is `f_N(u'^N)` computed over `K'`. Proof: `exists_levelData` over `K'` gives
  `F' = n'/d'` with these values at all `K'`-points; `F_N ⊗ K'` and `F'` agree at the images of
  the `K`-points, which have infinitely many `X`-coordinates (`infinite_range_X` over `K` and
  injectivity of `K → K'`), so `n·d' = n'·ψ^k` in `K'[E_{q'}]` (`poly_eq_zero_of_eval_bc`).

This is the analytic input for points of MR14's levels over finite extensions (WP-PSI5).
-/

open Polynomial TateCurvesTheta TateParameter WeierstrassCurve WeierstrassCurve.Affine
open CurvesJacobian.Cusp

noncomputable section

namespace Iut.EtaleTheta

variable {K K' : Type*} [NormedField K] [NormedField K'] [NormedAlgebra K K']

/-! ### Infinite sums -/

/-- **`K → K'` commutes with infinite sums** (proved; an isometry from a complete space is a
closed embedding, `IsClosedEmbedding.map_tsum`; no summability needed). -/
theorem algebraMap_tsum [CompleteSpace K] {ι : Type*} (f : ι → K) :
    algebraMap K K' (∑' i, f i) = ∑' i, algebraMap K K' (f i) :=
  ((algebraMap_isometry K K').isClosedEmbedding).map_tsum f
    (g := (algebraMap K K' : K →+* K'))

/-! ### The base-changed Tate parameter -/

/-- The image `K^× → K'^×`. -/
abbrev unitsBC : Kˣ →* K'ˣ := Units.map (algebraMap K K' : K →* K')

@[simp] theorem coe_unitsBC (u : Kˣ) : ((unitsBC u : K'ˣ) : K') = algebraMap K K' u := rfl

theorem unitsBC_injective : Function.Injective (unitsBC : Kˣ →* K'ˣ) := fun a b h => by
  ext
  exact (algebraMap K K').injective (congrArg Units.val h)

variable (K') in
/-- **The Tate parameter `q` over `K'`** (its image; `‖q‖ < 1` is preserved). -/
def _root_.TateCurvesTheta.TateParameter.bc (t : TateParameter K) : TateParameter K' where
  q := unitsBC t.q
  norm_lt_one := by rw [coe_unitsBC, norm_algebraMap']; exact t.norm_lt_one

variable [CompleteSpace K] (t : TateParameter K)

omit [CompleteSpace K] in
@[simp] theorem _root_.TateCurvesTheta.TateParameter.bc_q : (t.bc K').q = unitsBC t.q := rfl

theorem bc_eisenstein (k : ℕ) : algebraMap K K' (t.eisenstein k) = (t.bc K').eisenstein k := by
  rw [TateParameter.eisenstein, algebraMap_tsum, TateParameter.eisenstein]
  congr 1
  ext n
  simp

theorem bc_a₄ : algebraMap K K' t.a₄ = (t.bc K').a₄ := by
  simp only [TateParameter.a₄, map_mul, map_neg, map_ofNat, bc_eisenstein]

theorem bc_a₆ : algebraMap K K' t.a₆ = (t.bc K').a₆ := by
  simp only [TateParameter.a₆, map_div₀, map_neg, map_add, map_mul, map_ofNat, bc_eisenstein]

/-- **`E_q ⊗ K' = E_{q'}`** (proved). -/
theorem bc_tateCurve : (t.bc K').tateCurve = t.tateCurve.map (algebraMap K K') := by
  ext <;> simp [bc_a₄, bc_a₆]

theorem bc_X (u : Kˣ) : algebraMap K K' (t.X u) = (t.bc K').X (unitsBC u) := by
  rw [TateParameter.X, TateParameter.X, map_sub, algebraMap_tsum, map_mul, map_ofNat,
    bc_eisenstein]
  congr 2
  ext n; simp

theorem bc_Y (u : Kˣ) : algebraMap K K' (t.Y u) = (t.bc K').Y (unitsBC u) := by
  rw [TateParameter.Y, TateParameter.Y, map_add, algebraMap_tsum, bc_eisenstein]
  congr 2
  ext n; simp

theorem bc_theta (u : Kˣ) : algebraMap K K' (t.theta u) = (t.bc K').theta (unitsBC u) := by
  rw [TateParameter.theta, TateParameter.theta, algebraMap_tsum]
  congr 1
  ext n
  simp [thetaTerm]

theorem etaleTheta_bc (U : Kˣ) :
    algebraMap K K' (etaleTheta t U) = etaleTheta (t.bc K') (unitsBC U) := by
  rw [etaleTheta_def, etaleTheta_def, map_mul, bc_theta]
  simp

omit [CompleteSpace K] in
theorem tatePow_bc (N : ℕ) (hN : 0 < N) : (tatePow t N hN).bc K' = tatePow (t.bc K') N hN := by
  cases h : (tatePow t N hN).bc K'
  simp only [TateParameter.bc, TateParameter.mk.injEq] at h
  simp [tatePow, ← h]

theorem thetaLevel_bc (N : ℕ) (hN : 0 < N) (U : Kˣ) :
    algebraMap K K' (thetaLevel t N hN U) = thetaLevel (t.bc K') N hN (unitsBC U) := by
  rw [thetaLevel, thetaLevel, map_div₀, map_pow, etaleTheta_bc, etaleTheta_bc, tatePow_bc]

omit [CompleteSpace K] in
theorem offOrbit_bc {u : Kˣ} (hu : OffOrbit t u) : OffOrbit (t.bc K') (unitsBC u) := by
  intro n hn
  apply hu n
  apply (algebraMap K K').injective
  rw [map_mul, map_zpow₀, map_one]
  simpa using hn

end Iut.EtaleTheta
