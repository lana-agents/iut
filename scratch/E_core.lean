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
      rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_one, mul_pow, Units.val_zpow_eq_zpow_val,
        Units.val_pow_eq_pow_val, ← pow_mul, mul_comm 2 (j + 1), pow_mul, ← pow_mul, mul_comm (j + 1) 2, hm,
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
