import Iut.EtaleTheta.ThetaLevelQuot
import Iut.EtaleTheta.ThetaEvalPoints

open Polynomial

noncomputable section

namespace Iut.EtaleTheta

open CurvesJacobian.Cusp TateCurvesTheta TateParameter WeierstrassCurve.Affine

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

end Iut.EtaleTheta
