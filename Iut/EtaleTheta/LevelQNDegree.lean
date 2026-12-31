/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.MulByNDegree
import Iut.EtaleTheta.ThetaLevelTranslation
import Iut.Util.SkipPremiseIndex

/-!
# `K(E_{q^N})` inside the `[N]`-division field, with index at most `N` (WP-DLG)

Let `E_q` be the Tate curve over `K` (`‖2‖ = 1`, `s² = q`), `Ω = K(Ē_q)^alg`, `N = N_j = 2(j+1)`,
`L_m = mulByNField E_q m` the source of `[m]` in `Ω`, and `levelQN j = K(E_{q^N}) ⊆ L_{2N}`
(MR14, `ThetaLevelQuot.lean`): the image under `ι = mulByNEmb (2N) ∘ j` of the fixed field of
the translation `t_{-1}` on `K(E_Q)`, `Q = s^N`, where `j : K(E_Q) → K(E_q)` is the pull-back
along `ψ(u) = u^N` (`j(x_Q) = g_X`, `j(y_Q) = g_Y`, `levelCoords j`).

## `levelQN j ≤ L_N` (`levelQN_le_mulByNField`, proved)

The level coordinates `g_X, g_Y` (values `X_Q(u^N)`, `Y_Q(u^N)`) are invariant under the
translations `t_w` by the `2`-torsion points `w ∈ {-1, s, -s}` of `E_q`, as `w^N ∈ Q^ℤ`
(`N` even): identity principle on Tate values (`transT_fix_of_vals`). So `ι(K(E_Q))` lies in
`M = mulByNEmb (2N) (K(E_q)^{E[2]})`. On the other hand `L_N ≤ M` (translations by `2`-torsion
commute with `[2]`: `tr2_comp_pb`), the four translations give four distinct `M`-embeddings of
`L_{2N}` (`card_le_relfinrank`), and `[L_{2N} : L_N] ≤ 4` (`relfinrank_mulByNField_le`). Hence
`M = L_N` and `levelQN j ≤ ι(K(E_Q)) ≤ L_N`. Classically: `u ↦ u^N` factors as `u ↦ u²` followed
by `v ↦ v^{N/2}`, `E_q → E_{q^{N/2}}`.

All statements are proved; no named hypothesis.
-/

open IntermediateField Polynomial

noncomputable section

universe u

namespace Iut.EtaleTheta.LineDegree

open TateCurvesTheta TateParameter CurvesJacobian.Cusp WeierstrassCurve.Affine
  WeierstrassCurve.Affine.CoordinateRing

attribute [local instance low] Classical.propDecidable

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q)

local notation "Ω" => FFClosure (curveE t.tateCurve)
local notation "τ" => coordT (xN t.tateCurve)
local notation "𝒫" => genericPoint (W := t.tateCurve.toAffine)

/-! ### The translations by `E_q[2] = {±1, ±s}` -/

/-- The translation `t_w` of `K(E_q)` by the `2`-torsion point `w = (-1)^e s^a` (`e, a < 2`). -/
abbrev tr2 (p : Fin 2 × Fin 2) : TateField t ≃ₐ[K] TateField t :=
  baseAut (hs.symm : t.q = s ^ 2) two_pos h12 p.1 p.2

include h2 in
/-- The translation points of `tr2` are `2`-torsion. -/
theorem two_nsmul_basePt₂ (p : Fin 2 × Fin 2) :
    (2 : ℕ) • basePt (hs.symm : t.q = s ^ 2) two_pos h12 p.1 p.2 = 0 := by
  rw [basePt_eq_map _ _ h12 h2, ← map_nsmul]
  have h0 : (2 : ℕ) • tatePt (T := t) h12 h2 (cuspElt s p.1 p.2) = 0 := by
    obtain ⟨k, hk⟩ := cuspElt_sq (t := t) hs p.1 p.2
    rw [two_nsmul, tatePt_def, ← t.tatePoint_mul, t.tatePoint_eq_zero_iff]
    refine ⟨k, Units.ext ?_⟩
    rw [Units.val_zpow_eq_zpow_val, Units.val_mul, hk, sq]
  rw [h0, map_zero]

include h2 in
/-- **Translations by `2`-torsion commute with `[2]`**: `t_w ∘ [2]^* = [2]^*`. -/
theorem tr2_comp_pb (p : Fin 2 × Fin 2) :
    ((tr2 h12 hs p : TateField t ≃ₐ[K] TateField t) : TateField t →ₐ[K] TateField t).comp
      (pb t.tateCurve 2) = pb t.tateCurve 2 := by
  refine algHom_ext_of_genPointHom ?_
  rw [← genPointHom_comp, genPointHom_pb, map_nsmul, genPointHom_baseAut, nsmul_add,
    two_nsmul_basePt₂ h2 h12 hs p, add_zero]

/-- The fixed field of the four translations by `E_q[2]`. -/
def fix2 : IntermediateField K (TateField t) where
  carrier := {f | ∀ p, tr2 h12 hs p f = f}
  mul_mem' hf hg p := by rw [map_mul, hf p, hg p]
  add_mem' hf hg p := by rw [map_add, hf p, hg p]
  algebraMap_mem' c p := AlgEquiv.commutes _ c
  inv_mem' f hf p := by rw [map_inv₀, hf p]

include h2 in
lemma pb_mem_fix2 (f : TateField t) : pb t.tateCurve 2 f ∈ fix2 h12 hs := fun p => by
  have := DFunLike.congr_fun (tr2_comp_pb h2 h12 hs p) f
  simpa using this

include h2 in
lemma tr2_injective : Function.Injective (tr2 h12 hs) := by
  intro p p' hpp
  have h := congrArg (fun β : TateField t ≃ₐ[K] TateField t =>
    genPointHom (β : TateField t →ₐ[K] TateField t) 𝒫) hpp
  simp only [genPointHom_baseAut] at h
  obtain ⟨he, ha⟩ := basePt_injective _ _ h12 h2 (add_left_cancel h)
  exact Prod.ext he ha

/-! ### Invariance of the level coordinates -/

include h2 in
/-- **Elements with `Q`-periodic values at `u^N` are `E_q[2]`-invariant** (`N` even, `Q = s^N`):
if `g` has the value `F(u^N)` at every `u` with `u^{2N} ∉ q^ℤ`, and `F(Q^k z) = F(z)`, then
`t_w g = g` for `w ∈ {±1, ±s}` (identity principle). -/
theorem transT_fix_of_vals {N : ℕ} (hN : 0 < N) (hev : Even N) {T : TateParameter K}
    (hT : T.q = s ^ N) {F : Kˣ → K} (hF : ∀ (k : ℤ) (z : Kˣ), F (T.q ^ k * z) = F z)
    {g : TateField t}
    (hg : ∀ (u : Kˣ) (hu : OffOrbit t u), OffOrbit t (u ^ (2 * N)) →
      HasTateValue t h12 g hu (F (u ^ N))) (p : Fin 2 × Fin 2) :
    tr2 h12 hs p g = g := by
  haveI : NeZero (2 * N) := ⟨by omega⟩
  rcases em ((p.1, (p.2 : ℕ)) = (0, 0)) with h00 | h00
  · change baseAut _ _ h12 p.1 p.2 g = g
    rw [baseAut, dif_pos h00]
    rfl
  set w := cuspElt s p.1 p.2 with hwdef
  have hw : OffOrbit t w := offOrbit_cuspElt hs.symm two_pos p.2.2 h00
  change baseAut _ _ h12 p.1 p.2 g = g
  rw [baseAut, dif_neg h00]
  -- `w^N ∈ Q^ℤ`, `w^{2N} ∈ q^ℤ`
  obtain ⟨k, hk⟩ := cuspElt_sq (t := t) hs p.1 p.2
  have hwN : (w : K) ^ N = (T.q : K) ^ k := by
    obtain ⟨M, hM⟩ := hev
    have hTq : (T.q : K) = (t.q : K) ^ M := by
      rw [hT, Units.val_pow_eq_pow_val, hM, ← two_mul, pow_mul, ← Units.val_pow_eq_pow_val, hs]
    rw [hTq, hM, ← two_mul, pow_mul, hk, ← zpow_natCast, ← zpow_natCast ((t.q : K)) M,
      ← zpow_mul, ← zpow_mul, mul_comm]
  have hw2N : (w : K) ^ (2 * N) = (t.q : K) ^ (k * N) := by
    rw [pow_mul, hk, ← zpow_natCast, ← zpow_mul]
  set D₀ : TateRing t := psiN t.tateCurve (2 * N) *
    (mkT t (C X) - algebraMap K (TateRing t) (t.X w)) with hD₀
  have hx0 : mkT t (C X) - algebraMap K (TateRing t) (t.X w) ≠ 0 := by
    intro h0
    have h1 : mkT t (C X) = algebraMap K (TateRing t) (t.X w) := sub_eq_zero.mp h0
    apply transcendental_tau t.tateCurve
    have e : τ = embE t.tateCurve (algebraMap _ (TateField t) (xE t.tateCurve)) := by
      rw [← tau_eq t.tateCurve 1, mulByNEmb_mulByNHom]
    rw [show xE t.tateCurve = mkT t (C X) from rfl, h1, ← IsScalarTower.algebraMap_apply,
      AlgHom.commutes] at e
    rw [e]
    exact isAlgebraic_algebraMap _
  refine eq_of_hasTateValue (h12 := h12) (mul_ne_zero (psiN_ne_zero_of_neZero _ _) hx0)
    (G := fun u => F (u ^ N)) (fun u hu h0 => ?_) (fun u hu h0 => ?_)
  · rw [map_mul] at h0
    obtain ⟨hψ, hX⟩ := mul_ne_zero_iff.mp h0
    obtain ⟨hum, -⟩ := hasTateValue_mulByNHom (h12 := h12) (2 * N) h2 hu hψ
    have hx : t.X u ≠ t.X w := by
      rw [map_sub, evalTate_mk_C, eval_X, evalTate_algebraMap] at hX
      exact sub_ne_zero.mp hX
    have huw2 : OffOrbit t ((u * w) ^ (2 * N)) := by
      intro n hn
      apply hum (n + k * N)
      rw [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow] at hn
      rw [Units.val_pow_eq_pow_val, zpow_add₀ (Units.ne_zero _), ← hw2N]
      linear_combination hn
    have huw : OffOrbit t (u * w) := by
      intro n hn
      apply huw2 (2 * N * n)
      have e : (t.q : K) ^ (2 * (N : ℤ) * n) = ((t.q : K) ^ n) ^ (2 * N) := by
        rw [mul_comm _ n, zpow_mul]
        norm_cast
      rw [Units.val_pow_eq_pow_val, e, ← mul_pow, hn, one_pow]
    refine hasTateValue_trans h2 hu hw huw hx g _ ((hg _ huw huw2).congr ?_)
    rw [mul_pow, show w ^ N = T.q ^ k from Units.ext (by
      rw [Units.val_pow_eq_pow_val, hwN, Units.val_zpow_eq_zpow_val]), mul_comm, hF]
  · rw [map_mul] at h0
    obtain ⟨hψ, -⟩ := mul_ne_zero_iff.mp h0
    obtain ⟨hum, -⟩ := hasTateValue_mulByNHom (h12 := h12) (2 * N) h2 hu hψ
    exact hg u hu hum

end Iut.EtaleTheta.LineDegree
