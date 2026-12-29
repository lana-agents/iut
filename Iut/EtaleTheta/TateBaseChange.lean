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
* `mapRing`, `evalTate_mapRing`: the base change `K[E_q] → K'[E_{q'}]` of coordinate rings
  (`CoordinateRing.map`) commutes with evaluation at `K`-Tate points;
* **`evalTate_mapRing_thetaLevel`**: for MR14's level function `F_N ∈ K(E_q)` (any element with
  the values `f_N(u^N)` at all `K`-Tate points, as in `exists_levelData`) written as
  `F_N · ψ_{2N}^k = a`, the base change of `a = F_N·ψ_{2N}^k` has the value
  `f_N(u'^N) · ψ_{2N}(u')^k` at every `K'`-Tate point `u'` with `ψ_{2N}(u') ≠ 0`. Proof:
  `exists_levelData` over `K'` gives `F' = n'/d'` with these values at all `K'`-points;
  `F_N ⊗ K'` and `F'` agree at the images of the `K`-points, which have infinitely many
  `X`-coordinates (`infinite_range_X` over `K` and injectivity of `K → K'`), so
  `n·d' = n'·ψ^k` in `K'[E_{q'}]` (`poly_eq_zero_of_eval_bc`).

This is the analytic input for points of MR14's levels over finite extensions (WP-PSI5).
-/

open Polynomial TateCurvesTheta TateParameter WeierstrassCurve WeierstrassCurve.Affine
open CurvesJacobian.Cusp

noncomputable section

universe u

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

/-! ### The coordinate ring: base change and evaluation at `K'`-points -/

theorem polynomial_bc :
    t.tateCurve.toAffine.polynomial.map (mapRingHom (algebraMap K K')) =
      (t.bc K').tateCurve.toAffine.polynomial := by
  rw [bc_tateCurve]
  exact (Affine.map_polynomial (W := t.tateCurve.toAffine) (f := algebraMap K K')).symm

/-- **The base change `K[E_q] → K'[E_{q'}]`** (`mk p ↦ mk (p ⊗ K')`). -/
def mapRing : TateRing t →+* TateRing (t.bc K') :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (mapRingHom (algebraMap K K'))) (AdjoinRoot.root _)
    (by rw [← eval₂_map, polynomial_bc, AdjoinRoot.eval₂_root])

theorem mapRing_mkT (p : K[X][X]) :
    mapRing (K' := K') t (mkT t p) = mkT (t.bc K') (p.map (mapRingHom (algebraMap K K'))) := by
  rw [mapRing, mkT, CoordinateRing.mk, AdjoinRoot.lift_mk, ← eval₂_map]
  exact AdjoinRoot.aeval_eq _

/-- `ψ_m` base-changes to `ψ_m` (`map_ψ`). -/
theorem mapRing_psiN (m : ℕ) :
    mapRing (K' := K') t (psiN t.tateCurve m) = psiN (t.bc K').tateCurve m := by
  rw [psiN, ← mkT, mapRing_mkT, ← WeierstrassCurve.map_ψ, psiN, ← bc_tateCurve]

omit [CompleteSpace K] in
theorem twelve_ne_zero_bc (h12 : (12 : K) ≠ 0) : (12 : K') ≠ 0 := by
  rw [← map_ofNat (algebraMap K K')]
  exact (_root_.map_ne_zero _).2 h12

omit [CompleteSpace K] in
theorem norm_two_bc (h2 : ‖(2 : K)‖ = 1) : ‖(2 : K')‖ = 1 := by
  rw [← map_ofNat (algebraMap K K'), norm_algebraMap', h2]

variable [IsUltrametricDist K] [CompleteSpace K'] [IsUltrametricDist K']

variable {t} (h12 : (12 : K) ≠ 0)

/-- **Evaluation commutes with base change at `K`-points** (proved). -/
theorem evalTate_mapRing {u : Kˣ} (hu : OffOrbit t u) (a : TateRing t) :
    evalTate (t.bc K') (twelve_ne_zero_bc h12) (offOrbit_bc t hu) (mapRing t a) =
      algebraMap K K' (evalTate t h12 hu a) := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  have hs : ∀ (r : K[X]) (y : TateRing t), mapRing (K' := K') t (r • y) =
      r.map (algebraMap K K') • mapRing t y := fun r y => by
    rw [CoordinateRing.smul, CoordinateRing.smul, map_mul]
    congr 1
    change mapRing t (mkT t (C r)) = _
    rw [mapRing_mkT, Polynomial.map_C]
    rfl
  rw [map_add, hs, hs, map_one, mapRing_mkT, Polynomial.map_X, evalTate_smul_basis,
    evalTate_smul_basis, map_add, map_mul, eval_map, eval_map, ← bc_X, ← bc_Y, eval₂_hom,
    eval₂_hom]

variable (t) in
include h12 in
/-- **Independence of `Xⁱ`, `XⁱY` over `K'` tested at `K`-points** (proved; as
`poly_eq_zero_of_eval`, with the infinitely many `X`-values of `K`-points, `infinite_range_X`,
mapped injectively to `K'`). -/
theorem poly_eq_zero_of_eval_bc (P Q : K'[X])
    (h : ∀ u : Kˣ, OffOrbit t u → P.eval ((t.bc K').X (unitsBC u)) +
      (t.bc K').Y (unitsBC u) * Q.eval ((t.bc K').X (unitsBC u)) = 0) :
    P = 0 ∧ Q = 0 := by
  set t' := t.bc K'
  have h12' := twelve_ne_zero_bc (K' := K') h12
  have hinv : ∀ u : Kˣ, OffOrbit t u →
      (2 * t'.Y (unitsBC u) + t'.X (unitsBC u)) * Q.eval (t'.X (unitsBC u)) = 0 := by
    intro u hu
    have h1 := h u hu
    have h2 := h u⁻¹ (offOrbit_inv t hu)
    rw [map_inv, t'.X_inv (offOrbit_bc t hu), t'.Y_inv (offOrbit_bc t hu)] at h2
    linear_combination h1 - h2
  set C : Polynomial K' := Polynomial.C (4 : K') * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
    Polynomial.C (4 * t'.a₄) * Polynomial.X + Polynomial.C (4 * t'.a₆) with hCdef
  have hC : C ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial K' => p.coeff 2) h0
    simp [hCdef, Polynomial.coeff_X_pow] at this
  have hroot : ∀ u : Kˣ, OffOrbit t u → (Q * C).eval (t'.X (unitsBC u)) = 0 := by
    intro u hu
    rw [Polynomial.eval_mul]
    by_cases hQ : Q.eval (t'.X (unitsBC u)) = 0
    · rw [hQ, zero_mul]
    · have hY : 2 * t'.Y (unitsBC u) + t'.X (unitsBC u) = 0 :=
        (mul_eq_zero.mp (hinv u hu)).resolve_right hQ
      have hdef := t'.tateDefect_eq_zero h12' (offOrbit_bc t hu)
      rw [tateDefect_apply] at hdef
      have : C.eval (t'.X (unitsBC u)) = 0 := by
        simp only [hCdef, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
        linear_combination (-4 : K') * hdef + (2 * t'.Y (unitsBC u) + t'.X (unitsBC u)) * hY
      rw [this, mul_zero]
  have hinf : ∀ R : Polynomial K', (∀ u : Kˣ, OffOrbit t u → R.eval (t'.X (unitsBC u)) = 0) →
      R = 0 := by
    intro R hR
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine ((infinite_range_X t).image (algebraMap K K').injective.injOn).mono ?_
    rintro _ ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
    change R.IsRoot (algebraMap K K' (t.X u))
    rw [bc_X]
    exact hR u hu
  have hQ0 : Q = 0 := by
    by_contra hQ
    exact mul_ne_zero hQ hC (hinf _ hroot)
  refine ⟨hinf P fun u hu => ?_, hQ0⟩
  have := h u hu
  rwa [hQ0, Polynomial.eval_zero, mul_zero, add_zero] at this

variable (t) in
/-- **An element of `K'[E_{q'}]` vanishing at all `K`-Tate points is zero** (proved). -/
theorem eq_zero_of_evalTate_bc (a : TateRing (t.bc K'))
    (h : ∀ (u : Kˣ) (hu : OffOrbit t u),
      evalTate (t.bc K') (twelve_ne_zero_bc h12) (offOrbit_bc t hu) a = 0) : a = 0 := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  obtain ⟨hp, hq⟩ := poly_eq_zero_of_eval_bc t h12 p q fun u hu => by
    rw [← evalTate_smul_basis (h12 := twelve_ne_zero_bc h12) (offOrbit_bc t hu)]
    exact h u hu
  rw [hp, hq, zero_smul, zero_smul, add_zero]

omit [IsUltrametricDist K] [CompleteSpace K'] [IsUltrametricDist K'] [CompleteSpace K] in
/-- The value of `g = n/d` read off from any representation with `d(u) ≠ 0`. -/
theorem HasTateValue.mul_eval {L : Type*} [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
    {T : TateParameter L} {h12 : (12 : L) ≠ 0} {g : TateField T} {n d : TateRing T}
    (hgd : g * algebraMap _ (TateField T) d = algebraMap _ (TateField T) n) {u : Lˣ}
    {hu : OffOrbit T u} (hd : evalTate T h12 hu d ≠ 0) {v : L} (hv : HasTateValue T h12 g hu v) :
    v * evalTate T h12 hu d = evalTate T h12 hu n := by
  have h : HasTateValue T h12 g hu (evalTate T h12 hu n / evalTate T h12 hu d) :=
    ⟨n, d, hgd, hd, by field_simp⟩
  rw [hv.unique h, div_mul_cancel₀ _ hd]

variable [CharZero K] [CharZero K']

set_option maxHeartbeats 1000000 in
-- `exists_levelData` over `K'` and the coordinate rings of two Tate curves
/-- **MR14's level function at `K'`-points** (proved; WP-PSI5). Let `F ∈ K(E_q)` have the values
`f_N(u^N)` (`thetaLevel`) at all `K`-Tate points `u` with `u^{2N} ∉ q^ℤ` (as `F_N` of
`exists_levelData`), and `F·ψ_{2N}^k = a ∈ K[E_q]`. Then at every `K'`-Tate point `u'` with
`ψ_{2N}(u') ≠ 0`, the base change of `a` has the value `f_N(u'^N)·ψ_{2N}(u')^k`, `f_N`
computed over `K'`: so `F` has the value `f_N(u'^N)` at `u'`. (Compare with `F'` of
`exists_levelData` over `K'` at the images of the `K`-points, `eq_zero_of_evalTate_bc`.) -/
theorem evalTate_mapRing_thetaLevel (h2 : ‖(2 : K)‖ = 1) {s : Kˣ} (hs : s ^ 2 = t.q) {N : ℕ}
    (hN : 0 < N) (hev : Even N) {F : TateField t} {a : TateRing t} {k : ℕ}
    (hFa : F * algebraMap _ (TateField t) (psiN t.tateCurve (2 * N) ^ k) =
      algebraMap _ (TateField t) a)
    (hF : ∀ (u : Kˣ) (hu : OffOrbit t u), OffOrbit t (u ^ (2 * N)) →
      HasTateValue t h12 F hu (thetaLevel t N hN (u ^ N)))
    (u' : K'ˣ) (hu' : OffOrbit (t.bc K') u')
    (hψ : evalTate (t.bc K') (twelve_ne_zero_bc h12) hu' (psiN (t.bc K').tateCurve (2 * N)) ≠ 0) :
    evalTate (t.bc K') (twelve_ne_zero_bc h12) hu' (mapRing t a) =
      thetaLevel (t.bc K') N hN (u' ^ N) *
        evalTate (t.bc K') (twelve_ne_zero_bc h12) hu' (psiN (t.bc K').tateCurve (2 * N)) ^ k := by
  set t' := t.bc K'
  have h12' := twelve_ne_zero_bc (K' := K') h12
  have h2' := norm_two_bc (K' := K') h2
  haveI : t.tateCurve.IsElliptic := t.tateCurve_isElliptic h12
  haveI : t'.tateCurve.IsElliptic := t'.tateCurve_isElliptic h12'
  haveI : NeZero (2 * N) := ⟨by omega⟩
  have hs' : unitsBC (K' := K') s ^ 2 = t'.q := by rw [← map_pow, hs]; rfl
  obtain ⟨gX', gY', F', hFad, hmul', hbb, hvalK⟩ := exists_levelData (t := t') h12' h2' hs' hN hev
  obtain ⟨b₂, -, hb₂, -⟩ := hbb
  obtain ⟨k₂, a₂, hb₂'⟩ := IsLocalization.Away.surj (psiN t'.tateCurve (2 * N)) b₂
  set ψ' := psiN t'.tateCurve (2 * N)
  have hF' : F' * algebraMap _ (TateField t') (ψ' ^ k₂) = algebraMap _ (TateField t') a₂ := by
    rw [← hb₂, IsScalarTower.algebraMap_apply (TateRing t') (coverRingN t'.tateCurve (2 * N))
      (TateField t') a₂, ← hb₂', map_mul, IsScalarTower.algebraMap_apply (TateRing t')
      (coverRingN t'.tateCurve (2 * N)) (TateField t') (ψ' ^ k₂), map_pow]
  -- the value of `a₂` at a `K'`-point with `ψ_{2N} ≠ 0`
  have ha₂ : ∀ (w : K'ˣ) (hw : OffOrbit t' w), evalTate t' h12' hw ψ' ≠ 0 →
      evalTate t' h12' hw a₂ = thetaLevel t' N hN (w ^ N) * evalTate t' h12' hw ψ' ^ k₂ := by
    intro w hw hψw
    obtain ⟨hwm, -⟩ := hasTateValue_mulByNHom (h12 := h12') (2 * N) h2' hw hψw
    have := (hvalK w hw hwm).2.2.mul_eval hF' (by rw [map_pow]; exact pow_ne_zero _ hψw)
    rw [← this, map_pow]
  -- the comparison element vanishes
  set G := mapRing t a * ψ' ^ k₂ - a₂ * ψ' ^ k
  have hG : G * ψ' = 0 := by
    refine eq_zero_of_evalTate_bc t h12 _ fun u hu => ?_
    have hψu : evalTate t' h12' (offOrbit_bc t hu) ψ' =
        algebraMap K K' (evalTate t h12 hu (psiN t.tateCurve (2 * N))) := by
      rw [← evalTate_mapRing h12 hu, mapRing_psiN]
    by_cases h0 : evalTate t h12 hu (psiN t.tateCurve (2 * N)) = 0
    · rw [map_mul, hψu, h0, map_zero, mul_zero]
    have h0' : evalTate t' h12' (offOrbit_bc t hu) ψ' ≠ 0 := by
      rw [hψu]; exact (_root_.map_ne_zero _).2 h0
    obtain ⟨hum, -⟩ := hasTateValue_mulByNHom (h12 := h12) (2 * N) h2 hu h0
    have ha : thetaLevel t N hN (u ^ N) * evalTate t h12 hu (psiN t.tateCurve (2 * N)) ^ k =
        evalTate t h12 hu a := by
      have := (hF u hu hum).mul_eval hFa (by rw [map_pow]; exact pow_ne_zero _ h0)
      rwa [map_pow] at this
    rw [map_mul, map_sub, map_mul, map_mul, map_pow, map_pow, evalTate_mapRing h12 hu,
      ha₂ _ _ h0', ← ha, map_mul, map_pow, thetaLevel_bc, ← hψu, map_pow]
    ring
  have hG0 : G = 0 := by
    rcases mul_eq_zero.mp hG with h | h
    · exact h
    · exact absurd h (psiN_ne_zero_of_neZero _ _)
  have hGu := congrArg (evalTate t' h12' hu') hG0
  rw [map_zero, map_sub, map_mul, map_mul, map_pow, map_pow, ha₂ u' hu' hψ, sub_eq_zero] at hGu
  have hk : evalTate t' h12' hu' ψ' ^ k₂ ≠ 0 := pow_ne_zero _ hψ
  apply mul_right_cancel₀ hk
  rw [hGu]
  ring

/-! ### Finite extensions containing prescribed roots -/

omit [NormedField K'] [NormedAlgebra K K'] in
/-- **A complete finite extension of `K` containing `n`-th roots of `c₁`, `c₂`** (proved,
elementary: adjoin roots in an algebraic closure and take the spectral norm,
`spectralNorm.normedField`, complete by `spectralNorm.completeSpace`). `K` is made nontrivially
normed by the Tate parameter (`‖q‖ ∉ {0, 1}`). This discharges the inputs `u, u₀` of WP-PSI4 over
a finite extension. -/
theorem exists_finiteExt_roots {K : Type u} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] (t : TateParameter K) (n : ℕ) (hn : 0 < n) (c₁ c₂ : Kˣ) :
    ∃ (K' : Type u) (_ : NormedField K') (_ : NormedAlgebra K K') (_ : CompleteSpace K')
      (_ : IsUltrametricDist K') (_ : FiniteDimensional K K') (u₁ u₂ : K'ˣ),
      u₁ ^ n = unitsBC c₁ ∧ u₂ ^ n = unitsBC c₂ := by
  letI : NontriviallyNormedField K := NontriviallyNormedField.ofNormNeOne
    ⟨t.q, t.q.ne_zero, t.norm_lt_one.ne⟩
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) c₁) hn
  obtain ⟨r₂, hr₂⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) c₂) hn
  set L : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {r₁, r₂}
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  letI := spectralNorm.normedField K L
  letI := spectralNorm.normedAlgebra K L
  have h₁ : r₁ ∈ L := IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
  have h₂ : r₂ ∈ L := IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ rfl)
  have hne : ∀ (r : AlgebraicClosure K) (c : Kˣ), r ^ n = algebraMap K _ c → r ≠ 0 :=
    fun r c h h0 => by
      rw [h0, zero_pow hn.ne', eq_comm, map_eq_zero_iff _ (algebraMap K _).injective] at h
      exact c.ne_zero h
  refine ⟨L, _, _, spectralNorm.completeSpace K L,
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm,
    inferInstance, Units.mk0 ⟨r₁, h₁⟩ fun h => hne r₁ c₁ hr₁ (congrArg Subtype.val h),
    Units.mk0 ⟨r₂, h₂⟩ fun h => hne r₂ c₂ hr₂ (congrArg Subtype.val h), ?_, ?_⟩
  · apply Units.ext
    change (⟨r₁, h₁⟩ : L) ^ n = algebraMap K L c₁
    exact Subtype.ext (by simpa using hr₁)
  · apply Units.ext
    change (⟨r₂, h₂⟩ : L) ^ n = algebraMap K L c₂
    exact Subtype.ext (by simpa using hr₂)

end Iut.EtaleTheta
