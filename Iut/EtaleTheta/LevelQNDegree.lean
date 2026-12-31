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

open IntermediateField Polynomial CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian
  Pi1.Orbifold AffOrbicurve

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
  have h0 : (2 : ℕ) • tatePt (T := t) h12 h2 (cuspElt s p.1 p.2) = 0 := by
    obtain ⟨k, hk⟩ := cuspElt_sq (t := t) hs p.1 p.2
    rw [two_nsmul, tatePt_def, ← t.tatePoint_mul, t.tatePoint_eq_zero_iff]
    refine ⟨k, Units.ext ?_⟩
    rw [Units.val_zpow_eq_zpow_val, Units.val_mul, ← sq, hk]
    try rfl
  rw [basePt_eq_map _ _ h12 h2]
  have := congrArg (Point.map (W' := t.tateCurve) (Algebra.ofId K (TateField t))) h0
  exact (map_nsmul (Point.map (W' := t.tateCurve) (Algebra.ofId K (TateField t)))
    2 (tatePt (T := t) h12 h2 (cuspElt s p.1 p.2))).symm.trans (this.trans (map_zero _))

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
  refine eq_of_hasTateValue (h12 := h12)
    (mul_ne_zero (psiN_ne_zero_of_neZero t.tateCurve (2 * N)) hx0)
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

/-! ### `M = L_N`, and `levelQN j ≤ L_N` -/

section Level

variable (N : ℕ) [NeZero N] [NeZero (2 * N)]

include h2 in
lemma mem_fixField2_aux (x : K₀ K τ) :
    (x : Ω) ∈ (fix2 h12 hs).map (mulByNEmb t.tateCurve (2 * N)) := by
  obtain ⟨f, hf⟩ := (mulByNField t.tateCurve N).algebraMap_mem x
  refine ⟨pb t.tateCurve 2 f, pb_mem_fix2 h2 h12 hs f, ?_⟩
  change mulByNEmb t.tateCurve (2 * N) (pb t.tateCurve 2 f) = _
  rw [← AlgHom.comp_apply, mulByNEmb_comp_pb_mul]
  exact hf

/-- **`M = mulByNEmb (2N) (K(E_q)^{E[2]})`**, an intermediate field of `Ω / K(τ)` (a
definition). -/
def fixField2 : IntermediateField (K₀ K τ) Ω :=
  ((fix2 h12 hs).map (mulByNEmb t.tateCurve (2 * N))).toSubfield.toIntermediateField
    (mem_fixField2_aux h2 h12 hs N)

lemma mem_fixField2 {z : Ω} :
    z ∈ fixField2 h2 h12 hs N ↔ ∃ f ∈ fix2 h12 hs, mulByNEmb t.tateCurve (2 * N) f = z :=
  Iff.rfl

lemma mulByNField_le_fixField2 : mulByNField t.tateCurve N ≤ fixField2 h2 h12 hs N := by
  rintro _ ⟨f, rfl⟩
  refine ⟨pb t.tateCurve 2 f, pb_mem_fix2 h2 h12 hs f, ?_⟩
  change mulByNEmb t.tateCurve (2 * N) (pb t.tateCurve 2 f) = _
  rw [← AlgHom.comp_apply, mulByNEmb_comp_pb_mul]
  rfl

lemma fixField2_le : fixField2 h2 h12 hs N ≤ mulByNField t.tateCurve (2 * N) := by
  rintro _ ⟨f, -, rfl⟩
  exact ⟨f, rfl⟩

instance finiteDimensional_fixField2 : FiniteDimensional (K₀ K τ) (fixField2 h2 h12 hs N) :=
  FiniteDimensional.of_injective
    (IntermediateField.inclusion (fixField2_le h2 h12 hs N)).toLinearMap
    (IntermediateField.inclusion (fixField2_le h2 h12 hs N)).injective

/-- **`[L_{2N} : M] ≥ 4`** (proved: the four translations by `E_q[2]`). -/
theorem four_le_relfinrank_fixField2 :
    4 ≤ relfinrank (fixField2 h2 h12 hs N) (mulByNField t.tateCurve (2 * N)) := by
  haveI := finiteDimensional_extendScalars (fixField2_le h2 h12 hs N)
  have h := card_le_relfinrank (mulByNEmb t.tateCurve (2 * N)) (fixField2_le h2 h12 hs N)
    (fun c hc => hc) (mem_mulByNField t.tateCurve (2 * N)) (tr2 h12 hs)
    (tr2_injective h2 h12 hs) fun p x hx => by
      obtain ⟨y, hy, hyx⟩ := hx
      have e : y = x := (mulByNEmb t.tateCurve (2 * N)).toRingHom.injective hyx
      rw [← e, hy p]
  simpa using h

/-- **`M = L_N`** (proved: `L_N ≤ M ≤ L_{2N}`, `[L_{2N} : L_N] ≤ 4 ≤ [L_{2N} : M]`). -/
theorem fixField2_le_mulByNField : fixField2 h2 h12 hs N ≤ mulByNField t.tateCurve N := by
  have h1 := relfinrank_mulByNField_le t.tateCurve 2 N
  have hmul := relfinrank_mul_relfinrank (mulByNField_le_fixField2 h2 h12 hs N)
    (fixField2_le h2 h12 hs N)
  have h4 := four_le_relfinrank_fixField2 h2 h12 hs N
  haveI := finiteDimensional_extendScalars (mulByNField_le_fixField2 h2 h12 hs N)
  have hpos : 0 < relfinrank (mulByNField t.tateCurve N) (fixField2 h2 h12 hs N) := by
    rw [relfinrank_eq_finrank_of_le (mulByNField_le_fixField2 h2 h12 hs N)]
    exact Module.finrank_pos
  have h11 : relfinrank (mulByNField t.tateCurve N) (fixField2 h2 h12 hs N) = 1 := by
    by_contra hne
    have h2' : 2 ≤ relfinrank (mulByNField t.tateCurve N) (fixField2 h2 h12 hs N) := by omega
    have := Nat.mul_le_mul h2' h4
    omega
  exact relfinrank_eq_one_iff.mp h11

end Level

include h2 in
/-- **`levelQN j ≤ L_{N_j}`** (proved; see the module docstring): `K(E_{q^{N_j}})` lies in the
source of `[N_j]`, `N_j = 2(j+1)`. -/
theorem levelQN_le_mulByNField_half (j : ℕ) :
    levelQN h2 h12 hs j ≤ mulByNField t.tateCurve (2 * (j + 1)) := by
  haveI := isElliptic_sqrtPow h12 hs j
  have hval := (levelCoords_spec h2 h12 hs j).2
  have hev : Even (2 * (j + 1)) := even_two_mul _
  have hfix : IntermediateField.adjoin K ({(levelCoords h2 h12 hs j).1,
      (levelCoords h2 h12 hs j).2} : Set (TateField t)) ≤ fix2 h12 hs := by
    rw [IntermediateField.adjoin_le_iff]
    rintro g (rfl | rfl)
    · exact fun p => transT_fix_of_vals h2 h12 hs (Nat.mul_pos two_pos j.succ_pos) hev rfl
        (X_zpow_mul _) (fun u hu hum => (hval u hu hum).1) p
    · exact fun p => transT_fix_of_vals h2 h12 hs (Nat.mul_pos two_pos j.succ_pos) hev rfl
        (Y_zpow_mul _) (fun u hu hum => (hval u hu hum).2) p
  refine le_trans ?_ (fixField2_le_mulByNField h2 h12 hs (2 * (j + 1)))
  unfold levelQN levelQuot
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨_, ⟨g, -, rfl⟩, rfl⟩
  exact ⟨_, hfix (pullbackT_mem_adjoin _ _ _ _ g), rfl⟩

/-! ### The `2N` translations of `K(E_Q)` over `L_X` -/

section All

variable {N : ℕ} (hN : 0 < N) [NeZero (2 * N)] [(sqrtPow hs N hN).tateCurve.IsElliptic]

/-- The translation `t_w` of `K(E_Q)` (`Q = s^N`) by the kernel point `w = (-1)^e s^a` of
`E_Q → E_q`, `U ↦ U²`. -/
abbrev trQ (p : Fin 2 × Fin N) :
    TateField (sqrtPow hs N hN) ≃ₐ[K] TateField (sqrtPow hs N hN) :=
  baseAut (rfl : (sqrtPow hs N hN).q = s ^ N) hN h12 p.1 p.2

/-- The fixed field of the `2N` translations `trQ`. -/
def fixAll : IntermediateField K (TateField (sqrtPow hs N hN)) where
  carrier := {f | ∀ p, trQ h12 hs hN p f = f}
  mul_mem' hf hg p := by rw [map_mul, hf p, hg p]
  add_mem' hf hg p := by rw [map_add, hf p, hg p]
  algebraMap_mem' c p := AlgEquiv.commutes _ c
  inv_mem' f hf p := by rw [map_inv₀, hf p]

omit [t.tateCurve.IsElliptic] [NeZero (2 * N)] in
include h2 in
lemma trQ_injective : Function.Injective (trQ h12 hs hN) := by
  intro p p' hpp
  have h := congrArg (fun β : TateField (sqrtPow hs N hN) ≃ₐ[K] TateField (sqrtPow hs N hN) =>
    genPointHom (β : TateField (sqrtPow hs N hN) →ₐ[K] TateField (sqrtPow hs N hN))
      (genericPoint (W := (sqrtPow hs N hN).tateCurve.toAffine))) hpp
  simp only [genPointHom_baseAut] at h
  obtain ⟨he, ha⟩ := basePt_injective _ _ h12 h2 (add_left_cancel h)
  exact Prod.ext he ha

omit [(sqrtPow hs N hN).tateCurve.IsElliptic] in
include h2 in
/-- **`L_X ⊆ ι(K(E_Q)^{trQ})`** (proved, as MR14's `hemiL_le_levelQuot`: `[2N]^*x = j(R)`,
`[2N]^*y = j(R_y)` with `R = X_q(U²)`, `R_y = Y_q(U²)` fixed by every translation by a kernel
point, `cand_R`, `cand_Ry`). -/
theorem hemiL_le_map_fixAll (hev : Even N) {gX gY : TateField t}
    (hval : LevelVals h12 hs hN gX gY) (hpt : IsTPoint (sqrtPow hs N hN) gX gY)
    (htr : Transcendental K gX) {z : Ω} (hz : z ∈ (hemiData t.tateCurve).L) :
    ∃ x ∈ fixAll h12 hs hN,
      ((mulByNEmb t.tateCurve (2 * N)).comp (pullbackT gX gY hpt htr)) x = z := by
  have hψ0 := psiN_ne_zero_of_neZero t.tateCurve (2 * N)
  have hpts : ∀ (u : Kˣ) (hu : OffOrbit t u),
      evalTate t h12 hu (psiN t.tateCurve (2 * N)) ≠ 0 → OffOrbit t (u ^ (2 * N)) :=
    fun u hu hψ => (hasTateValue_mulByNHom (h12 := h12) (2 * N) h2 hu hψ).1
  set j := pullbackT gX gY hpt htr with hjdef
  have htrans : ∀ (u : Kˣ) (hu : OffOrbit t u) (hum : OffOrbit t (u ^ (2 * N)))
      {g : TateField (sqrtPow hs N hN)} {c : K},
      HasTateValue (sqrtPow hs N hN) h12 g (offOrbit_sqrt_pow hs (sqrtPow hs N hN) rfl hum) c →
      HasTateValue t h12 (j g) hu c := fun u hu hum _ _ hg =>
    hasTateValue_pullbackT hpt htr _ (hval u hu hum).1 (hval u hu hum).2 hg
  obtain ⟨A₁, B₁, A₂, B₂, -, -, -, -, hR⟩ :=
    exists_poly_isogenyX_deg t h12 hs hN (sqrtPow hs N hN) rfl
  obtain ⟨C₁, E₁, C₂, E₂, hRy⟩ := exists_poly_isogenyY t hs hN (sqrtPow hs N hN) rfl h12 hev
  set R := algebraMap _ (TateField (sqrtPow hs N hN)) (polyXY (sqrtPow hs N hN) A₁ B₁) /
    algebraMap _ (TateField (sqrtPow hs N hN)) (polyXY (sqrtPow hs N hN) A₂ B₂) with hRdef
  set Ry := algebraMap _ (TateField (sqrtPow hs N hN)) (polyXY (sqrtPow hs N hN) C₁ E₁) /
    algebraMap _ (TateField (sqrtPow hs N hN)) (polyXY (sqrtPow hs N hN) C₂ E₂) with hRydef
  have hjR : j R = algebraMap (coverRingN t.tateCurve (2 * N)) (TateField t)
      (mulByNHom t.tateCurve (2 * N) (xE t.tateCurve)) := by
    refine eq_of_hasTateValue (h12 := h12) hψ0 (G := fun u => t.X (u ^ (2 * N)))
      (fun u hu hψ => ?_) (fun u hu hψ => ?_)
    · have hum := hpts u hu hψ
      have e : (u ^ N) ^ 2 = u ^ (2 * N) := by rw [← pow_mul, mul_comm]
      have hum2 : OffOrbit t ((u ^ N) ^ 2) := by rw [e]; exact hum
      exact (htrans u hu hum (hasTateValue_R hR _ hum2)).congr (by rw [e])
    · obtain ⟨hum, hv⟩ := hasTateValue_mulByNHom (h12 := h12) (2 * N) h2 hu hψ
      exact (hv (xE t.tateCurve)).congr (by
        rw [show xE t.tateCurve = mkT t (C X) from rfl, evalTate_mk_C, eval_X])
  have hjRy : j Ry = algebraMap (coverRingN t.tateCurve (2 * N)) (TateField t)
      (mulByNHom t.tateCurve (2 * N) (yE t.tateCurve)) := by
    refine eq_of_hasTateValue (h12 := h12) hψ0 (G := fun u => t.Y (u ^ (2 * N)))
      (fun u hu hψ => ?_) (fun u hu hψ => ?_)
    · have hum := hpts u hu hψ
      have e : (u ^ N) ^ 2 = u ^ (2 * N) := by rw [← pow_mul, mul_comm]
      have hum2 : OffOrbit t ((u ^ N) ^ 2) := by rw [e]; exact hum
      exact (htrans u hu hum (hasTateValue_Ry h12 hRy _ hum2)).congr (by rw [e])
    · obtain ⟨hum, hv⟩ := hasTateValue_mulByNHom (h12 := h12) (2 * N) h2 hu hψ
      exact (hv (yE t.tateCurve)).congr (by
        rw [show yE t.tateCurve = mkT t Polynomial.X from rfl, evalTate_mk_Y])
  have hRfix : R ∈ fixAll h12 hs hN := fun p => by
    have := cand_R rfl hN h12 hs hR h2 (p.1, p.2, false)
    simp only [cand, Bool.false_eq_true, if_false, AlgHom.comp_id] at this
    exact this
  have hRyfix : Ry ∈ fixAll h12 hs hN := fun p => by
    have := cand_Ry rfl hN h12 hs hR hRy h2 (p.1, p.2, false)
    simp only [cand, Bool.false_eq_true, if_false, AlgHom.comp_id] at this
    exact this
  set κ := (mulByNEmb t.tateCurve (2 * N)).comp j with hκ
  have hτ : κ R = τ := by
    rw [hκ, AlgHom.comp_apply, hjR, tau_eq]
  have hK₀ : K₀ K τ ≤ (fixAll h12 hs hN).map κ := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨R, hRfix, hτ⟩
  let P : IntermediateField (K₀ K τ) Ω :=
    ((fixAll h12 hs hN).map κ).toSubfield.toIntermediateField fun x => hK₀ x.2
  have hLP : (hemiData t.tateCurve).L ≤ P := by
    refine le_trans (hemiL_le_adjoin t.tateCurve (2 * N) (S := j '' (fixAll h12 hs hN))
      fun a => mulByNHom_mem_of_xy (2 * N) ?_ ?_ a) ?_
    · exact IntermediateField.subset_adjoin K _ ⟨R, hRfix, hjR⟩
    · exact IntermediateField.subset_adjoin K _ ⟨Ry, hRyfix, hjRy⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  obtain ⟨x, hx, hxz⟩ := hLP hz
  exact ⟨x, hx, hxz⟩

include h2 in
/-- **`[C : L_X] ≥ 2N` for `C = ι(K(E_Q))`** (proved: the `2N` translations `trQ` are distinct
`L_X`-embeddings, `hemiL_le_map_fixAll`, `card_le_relfinrank`). -/
theorem two_mul_le_relfinrank_hemiL (hev : Even N) {gX gY : TateField t}
    (hval : LevelVals h12 hs hN gX gY) (hpt : IsTPoint (sqrtPow hs N hN) gX gY)
    (htr : Transcendental K gX) {C : IntermediateField (K₀ K τ) Ω} [FiniteDimensional (K₀ K τ) C]
    (hLC : (hemiData t.tateCurve).L ≤ C)
    (hC : ∀ c ∈ C, ∃ x, ((mulByNEmb t.tateCurve (2 * N)).comp (pullbackT gX gY hpt htr)) x = c)
    (hκC : ∀ x, ((mulByNEmb t.tateCurve (2 * N)).comp (pullbackT gX gY hpt htr)) x ∈ C) :
    2 * N ≤ relfinrank (hemiData t.tateCurve).L C := by
  haveI := finiteDimensional_extendScalars hLC
  have h := card_le_relfinrank ((mulByNEmb t.tateCurve (2 * N)).comp (pullbackT gX gY hpt htr))
    hLC hC hκC (trQ h12 hs hN) (trQ_injective h2 h12 hs hN) fun p x hx => by
      obtain ⟨y, hy, hyx⟩ := hemiL_le_map_fixAll h2 h12 hs hN hev hval hpt htr hx
      have e : y = x := ((mulByNEmb t.tateCurve (2 * N)).comp
        (pullbackT gX gY hpt htr)).toRingHom.injective hyx
      rw [← e, hy p]
  simpa using h

end All

/-! ### `[levelQN j : L_X] ≥ N_j` -/

section Lower

variable (j : ℕ)

/-- The embedding `ι = mulByNEmb (2N_j) ∘ j : K(E_Q) → Ω` of the level `Ÿ'_{N_j}`. -/
abbrev levelEmbJ : TateField (sqrtPow hs (2 * (j + 1)) (Nat.mul_pos two_pos j.succ_pos)) →ₐ[K] Ω :=
  (mulByNEmb t.tateCurve (2 * (2 * (j + 1)))).comp
    (pullbackT (levelCoords h2 h12 hs j).1 (levelCoords h2 h12 hs j).2
      (isTPoint_levelCoords h2 h12 hs j) (transcendental_levelCoords h2 h12 hs j))

lemma K₀_le_levelEmbJ : K₀ K τ ≤ (levelEmbJ h2 h12 hs j).fieldRange := by
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have hx := (levelCoords_spec h2 h12 hs j).1 (xE t.tateCurve)
  have hle : IntermediateField.adjoin K ({(levelCoords h2 h12 hs j).1,
      (levelCoords h2 h12 hs j).2} : Set (TateField t)) ≤
      (pullbackT (levelCoords h2 h12 hs j).1 (levelCoords h2 h12 hs j).2
        (isTPoint_levelCoords h2 h12 hs j)
          (transcendental_levelCoords h2 h12 hs j)).fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl)
    · exact ⟨_, pullbackT_genX _ _ _ _⟩
    · exact ⟨_, pullbackT_genY _ _ _ _⟩
  obtain ⟨g, hg⟩ := hle hx
  refine ⟨g, ?_⟩
  change mulByNEmb t.tateCurve (2 * (2 * (j + 1))) (pullbackT (levelCoords h2 h12 hs j).1
    (levelCoords h2 h12 hs j).2 (isTPoint_levelCoords h2 h12 hs j)
      (transcendental_levelCoords h2 h12 hs j) g) = τ
  rw [show pullbackT (levelCoords h2 h12 hs j).1 (levelCoords h2 h12 hs j).2
    (isTPoint_levelCoords h2 h12 hs j) (transcendental_levelCoords h2 h12 hs j) g = _ from hg,
    tau_eq]

/-- **The level `L_j = ι(K(E_Q))`** as an intermediate field of `Ω / K(τ)` (a definition). -/
def levelFieldJ : IntermediateField (K₀ K τ) Ω :=
  (levelEmbJ h2 h12 hs j).fieldRange.toSubfield.toIntermediateField fun x =>
    K₀_le_levelEmbJ h2 h12 hs j x.2

lemma levelQN_le_levelFieldJ : levelQN h2 h12 hs j ≤ levelFieldJ h2 h12 hs j := by
  unfold levelQN levelQuot
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨_, ⟨g, -, rfl⟩, rfl⟩
  exact ⟨g, rfl⟩

lemma levelFieldJ_le :
    levelFieldJ h2 h12 hs j ≤ mulByNField t.tateCurve (2 * (2 * (j + 1))) := by
  intro z hz
  obtain ⟨g, hg⟩ := hz
  exact ⟨pullbackT (levelCoords h2 h12 hs j).1 (levelCoords h2 h12 hs j).2
    (isTPoint_levelCoords h2 h12 hs j) (transcendental_levelCoords h2 h12 hs j) g, hg⟩

instance finiteDimensional_levelFieldJ : FiniteDimensional (K₀ K τ) (levelFieldJ h2 h12 hs j) :=
  FiniteDimensional.of_injective
    (IntermediateField.inclusion (levelFieldJ_le h2 h12 hs j)).toLinearMap
    (IntermediateField.inclusion (levelFieldJ_le h2 h12 hs j)).injective

/-- **`[L_j : levelQN j] ≤ 2`** (proved: `L_j` is quadratic over the fixed field of the
involution `t_{-1}`). -/
theorem relfinrank_levelQN_levelFieldJ_le :
    relfinrank (levelQN h2 h12 hs j) (levelFieldJ h2 h12 hs j) ≤ 2 := by
  haveI := isElliptic_sqrtPow h12 hs j
  haveI := finiteDimensional_extendScalars (levelQN_le_levelFieldJ h2 h12 hs j)
  obtain ⟨z, -, hρz, -, -⟩ := exists_iota_xy h2 h12 hs j
  set ρ := transT h12 (offOrbit_neg_one (sqrtPow hs (2 * (j + 1))
    (Nat.mul_pos two_pos j.succ_pos)) h2) with hρdef
  have hρρ : ∀ f, ρ (ρ f) = f := transT_transT_negOne h2 h12 _
  have h2F : (2 : TateField (sqrtPow hs (2 * (j + 1)) (Nat.mul_pos two_pos j.succ_pos))) ≠ 0 := by
    have h := (algebraMap K (TateField (sqrtPow hs (2 * (j + 1))
      (Nat.mul_pos two_pos j.succ_pos)))).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  set a := z - ρ z with ha
  have ha0 : a ≠ 0 := sub_ne_zero.2 (Ne.symm hρz)
  have hρa : ρ a = -a := by rw [ha, map_sub, hρρ]; ring
  have hfixmem : ∀ c, ρ c = c → levelEmbJ h2 h12 hs j c ∈ levelQN h2 h12 hs j := fun c hc => by
    unfold levelQN levelQuot
    exact IntermediateField.subset_adjoin _ _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  refine relfinrank_le_two (levelQN_le_levelFieldJ h2 h12 hs j) (α := levelEmbJ h2 h12 hs j a)
    ⟨a, rfl⟩ ?_ ?_
  · rw [← map_pow]
    exact hfixmem _ (by rw [map_pow, hρa, neg_sq])
  · rintro _ ⟨f, rfl⟩
    set c₀ := (f + ρ f) / 2
    set c₁ := (f - ρ f) / (2 * a)
    have hc₀ : ρ c₀ = c₀ := by
      simp only [c₀, map_div₀, map_add, hρρ, map_ofNat]; ring
    have hc₁ : ρ c₁ = c₁ := by
      simp only [c₁, map_div₀, map_sub, map_mul, hρa, hρρ, map_ofNat]
      field_simp
      ring
    have hf : f = c₀ + c₁ * a := by
      simp only [c₀, c₁]; field_simp; ring
    refine ⟨_, hfixmem c₀ hc₀, _, hfixmem c₁ hc₁, ?_⟩
    change levelEmbJ h2 h12 hs j f = _
    conv_lhs => rw [hf]
    rw [map_add, map_mul]

end Lower

/-! ### `[L_{N_j} : levelQN j] ≤ N_j`, and the count of the cocycle -/

include h2 in
/-- **`[L_{N_j} : K(E_{q^{N_j}})] ≤ N_j`** (proved): `[L_{N_j} : L_X] ≤ N_j²`
(`relfinrank_hemiL_mulByNField_le`) and `[levelQN j : L_X] ≥ N_j` (`2N_j ≤ [L_j : L_X]`,
`[L_j : levelQN j] ≤ 2`). -/
theorem relfinrank_levelQN_le (j : ℕ) :
    relfinrank (levelQN h2 h12 hs j) (mulByNField t.tateCurve (2 * (j + 1))) ≤ 2 * (j + 1) := by
  haveI := isElliptic_sqrtPow h12 hs j
  set N := 2 * (j + 1) with hNdef
  have hX : (hemiData t.tateCurve).L ≤ levelQN h2 h12 hs j := hemiL_le_levelQN h2 h12 hs j
  have h2N : 2 * N ≤ relfinrank (hemiData t.tateCurve).L (levelFieldJ h2 h12 hs j) :=
    two_mul_le_relfinrank_hemiL h2 h12 hs (Nat.mul_pos two_pos j.succ_pos) (even_two_mul _)
      (levelCoords_spec h2 h12 hs j).2 (isTPoint_levelCoords h2 h12 hs j)
      (transcendental_levelCoords h2 h12 hs j) (hX.trans (levelQN_le_levelFieldJ h2 h12 hs j))
      (fun c hc => hc) (fun x => ⟨x, rfl⟩)
  have hq := relfinrank_levelQN_levelFieldJ_le h2 h12 hs j
  have hm1 := relfinrank_mul_relfinrank hX (levelQN_le_levelFieldJ h2 h12 hs j)
  have hm2 := relfinrank_mul_relfinrank hX (levelQN_le_mulByNField_half h2 h12 hs j)
  have hF := relfinrank_hemiL_mulByNField_le t.tateCurve N
  have hlow : N ≤ relfinrank (hemiData t.tateCurve).L (levelQN h2 h12 hs j) := by
    by_contra hlt
    push Not at hlt
    have := Nat.mul_le_mul hlt.le hq
    nlinarith
  have hN0 : 0 < N := Nat.mul_pos two_pos j.succ_pos
  by_contra hgt
  push Not at hgt
  have := Nat.mul_le_mul hlow hgt
  nlinarith

include h2 in
/-- **At most `N_j` values of the `[N_j]`-division cocycle on automorphisms fixing
`K(E_{q^{N_j}})`** (proved): `σ ↦ σ(P) − P` (`P = ptM`, the generic point of the source of
`[N_j]`) only depends on `σ|_{L_{N_j}}`, and `[L_{N_j} : levelQN j] ≤ N_j`. No condition on `σ`
beyond fixing `levelQN j`. -/
theorem encard_cocycle_le (j : ℕ) (S : Set (Ω ≃ₐ[K₀ K τ] Ω))
    (hS : ∀ σ ∈ S, σ ∈ (levelQN h2 h12 hs j).fixingSubgroup) :
    (cocycle t.tateCurve (2 * (j + 1)) '' S).encard ≤ 2 * (j + 1) := by
  haveI := finiteDimensional_extendScalars (levelQN_le_mulByNField_half h2 h12 hs j)
  refine (encard_image_le_relfinrank (levelQN_le_mulByNField_half h2 h12 hs j) _ S
    (fun σ hσ a ha => (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hS σ hσ) a ha)
    fun σ _ σ' _ hσσ => ?_).trans (by exact_mod_cast relfinrank_levelQN_le h2 h12 hs j)
  have h : (resK t.tateCurve σ).comp (mulByNEmb t.tateCurve (2 * (j + 1))) =
      (resK t.tateCurve σ').comp (mulByNEmb t.tateCurve (2 * (j + 1))) :=
    AlgHom.ext fun f => hσσ _ (mem_mulByNField t.tateCurve _ f)
  rw [cocycle, cocycle, ptM, act_map, act_map, h]

end Iut.EtaleTheta.LineDegree

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
