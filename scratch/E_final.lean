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
