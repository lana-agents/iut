import Iut.EtaleTheta.MulByNTorsion
import Iut.EtaleTheta.ThetaTranslate
import Iut.Cor312.ThetaData.PointMap
import EllipticCurves.Torsion.OmegaChordSum
import EllipticCurves.Torsion.TwoTorsion
import EllipticCurves.Torsion.Coprime
import TateCurvesTheta.TateCurve.TateUniformization

open CategoryTheory AlgebraicGeometry Polynomial Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open IntermediateField AffOrbicurve

noncomputable section

universe u

namespace Iut.EtaleTheta

open CurvesJacobian.Cusp TateCurvesTheta TateParameter

section Points

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  (t : TateParameter K) (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)

local notation "Ω" => FFClosure (curveE t.tateCurve)
local notation "Pt" => WeierstrassCurve.Affine.Point (t.tateCurve.toAffine.baseChange Ω)

attribute [local instance] Classical.propDecidable

/-- The Tate point `P(u) ∈ E_q(K)`. -/
abbrev tP (u : Kˣ) : t.tateCurve.toAffine.Point :=
  t.tatePoint (fun _ hw => t.tatePoint_mem' h12 hw) ⟨h2, h12⟩ u

/-- `E_q(K) → E_q(Ω)`. -/
abbrev baseK : t.tateCurve.toAffine.Point →+ Pt :=
  Iut.Anabelian.pointMap t.tateCurve (algebraMap K Ω)

theorem baseK_injective : Function.Injective (baseK t) :=
  Iut.Anabelian.pointMap_injective _ _

theorem tP_mul (u v : Kˣ) : tP t h2 h12 (u * v) = tP t h2 h12 u + tP t h2 h12 v :=
  t.tatePoint_mul _ _ u v

theorem tP_one : tP t h2 h12 (1 : Kˣ) = 0 := t.tatePoint_one _ _

theorem tP_pow (u : Kˣ) (n : ℕ) : tP t h2 h12 (u ^ n) = n • tP t h2 h12 u := by
  induction n with
  | zero => simp [tP_one]
  | succ n ih => rw [pow_succ, tP_mul, ih, succ_nsmul]

theorem tP_inv (u : Kˣ) : tP t h2 h12 u⁻¹ = -tP t h2 h12 u := by
  rw [eq_neg_iff_add_eq_zero, ← tP_mul, inv_mul_cancel, tP_one]

omit [CharZero K] in
theorem tP_eq_zero_iff (u : Kˣ) : tP t h2 h12 u = 0 ↔ ∃ n : ℤ, (u : K) = (t.q : K) ^ n := by
  rw [tP, t.tatePoint_eq_zero_iff, t.mem_qpowers_iff_val_eq]

theorem tP_surjective : Function.Surjective (tP t h2 h12) :=
  t.tatePoint_surjective _ _

omit [CharZero K] in
theorem tP_zpow_q_mul (n : ℤ) (u : Kˣ) : tP t h2 h12 (t.q ^ n * u) = tP t h2 h12 u :=
  t.tatePoint_zpow_q_mul _ _ n u

/-! ### Rationality of the torsion -/

/-- **A finite torsion subgroup of `E_q(Ω)` with at most as many elements as that of `E_q(K)`
consists of base-changed points.** -/
theorem exists_base_of_card {n : ℕ} [Finite ((t.tateCurve.toAffine.baseChange Ω).torsion n)]
    (hcard : Nat.card ((t.tateCurve.toAffine.baseChange Ω).torsion n) ≤
      Nat.card (t.tateCurve.toAffine.torsion n))
    {T : Pt} (hT : n • T = 0) : ∃ c : Kˣ, T = baseK t (tP t h2 h12 c) := by
  set A := (t.tateCurve.toAffine.baseChange Ω).torsion n
  set B := (t.tateCurve.toAffine.torsion n).map (baseK t)
  have hBA : B ≤ A := by
    rintro _ ⟨P, hP, rfl⟩
    have hP' := WeierstrassCurve.Affine.mem_torsion_iff.mp
      (show P ∈ t.tateCurve.toAffine.torsion n from hP)
    exact WeierstrassCurve.Affine.mem_torsion_iff.mpr (by rw [← map_nsmul, hP', map_zero])
  have hB : Nat.card B = Nat.card (t.tateCurve.toAffine.torsion n) :=
    Nat.card_congr ((t.tateCurve.toAffine.torsion n).equivMapOfInjective _
      (baseK_injective t)).toEquiv.symm
  have hEq : B = A := AddSubgroup.eq_of_le_of_card_ge hBA (by rw [hB]; exact hcard)
  have hTA : T ∈ A := WeierstrassCurve.Affine.mem_torsion_iff.mpr hT
  rw [← hEq] at hTA
  obtain ⟨P, -, rfl⟩ := hTA
  obtain ⟨c, rfl⟩ := tP_surjective t h2 h12 P
  exact ⟨c, rfl⟩

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] in
theorem zpow_q_eq_one_iff {n : ℤ} : (t.q : K) ^ n = 1 ↔ n = 0 := by
  have hq0 : (0 : ℝ) < ‖(t.q : K)‖ := norm_pos_iff.2 t.q.ne_zero
  refine ⟨fun h => ?_, fun h => by rw [h, zpow_zero]⟩
  have := congrArg norm h
  rw [norm_zpow, norm_one] at this
  exact (zpow_eq_one_iff_right₀ hq0.le t.norm_lt_one.ne).1 this

include h2 h12 in
/-- **The four `2`-torsion points `P(±1)`, `P(±s)` are distinct** (`s² = q`). -/
theorem card_torsion_two_ge {s : Kˣ} (hs : s ^ 2 = t.q) :
    4 ≤ Nat.card (t.tateCurve.toAffine.torsion 2) := by
  haveI := t.tateCurve_isElliptic h12
  have h2' : (2 : K) ≠ 0 := two_ne_zero
  haveI : Finite (t.tateCurve.toAffine.torsion 2) :=
    t.tateCurve.toAffine.finite_torsion_two h2'
  -- `P(a) = P(b)` forces `a b⁻¹ ∈ q^ℤ`
  have hne : ∀ a b : Kˣ, (a * b⁻¹) ^ 2 = 1 ∨ (a * b⁻¹) ^ 2 = t.q⁻¹ → a ≠ b →
      tP t h2 h12 a ≠ tP t h2 h12 b := by
    intro a b hab hne' h
    have h0 : tP t h2 h12 (a * b⁻¹) = 0 := by rw [tP_mul, tP_inv, h, add_neg_cancel]
    obtain ⟨n, hn⟩ := (tP_eq_zero_iff t h2 h12 _).mp h0
    have hsq : ((a * b⁻¹ : Kˣ) : K) ^ 2 = (t.q : K) ^ (2 * n) := by
      rw [hn, ← zpow_natCast, ← zpow_mul, mul_comm]; rfl
    rcases hab with h1 | h1
    · have e1 : ((t.q : K)) ^ (2 * n) = 1 := by
        rw [← hsq, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
      have hn0 : n = 0 := by
        have := (zpow_q_eq_one_iff t).mp e1; omega
      rw [hn0, zpow_zero] at hn
      exact hne' (by
        have : a * b⁻¹ = 1 := Units.ext hn
        exact mul_inv_eq_one.mp this)
    · have e1 : ((t.q : K)) ^ (2 * n + 1) = 1 := by
        rw [zpow_add_one₀ t.q.ne_zero, ← hsq, ← Units.val_pow_eq_pow_val, h1,
          Units.val_inv_eq_inv_val, inv_mul_cancel₀ t.q.ne_zero]
      have := (zpow_q_eq_one_iff t).mp e1; omega
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have hsq : ((s : K)) ^ 2 = t.q := by rw [← Units.val_pow_eq_pow_val, hs]
  have hs1 : (s : K) ≠ 1 ∧ (s : K) ≠ -1 := by
    have hq1 : (t.q : K) ≠ 1 := fun h => by
      have := (zpow_q_eq_one_iff t (n := 1)).mp (by rw [zpow_one]; exact h); omega
    refine ⟨fun h => hq1 ?_, fun h => hq1 ?_⟩ <;> rw [← hsq, h] <;> norm_num
  have hm1 : (-1 : K) ≠ 1 := by norm_num
  have hss : (s : K) ≠ -(s : K) := fun h => hs0 (by linear_combination h / 2)
  -- the six pairs
  have sq_neg_one : ((-1 : Kˣ) * (1 : Kˣ)⁻¹) ^ 2 = 1 := by simp
  set F : Finset t.tateCurve.toAffine.Point :=
    {tP t h2 h12 1, tP t h2 h12 (-1), tP t h2 h12 s, tP t h2 h12 (-s)} with hF
  have hval : ∀ a b : Kˣ, ((a : K) ≠ b) → a ≠ b := fun a b h e => h (by rw [e])
  have hq_inv : ∀ c : Kˣ, (c : K) ^ 2 = t.q → (c⁻¹) ^ 2 = t.q⁻¹ := fun c hc => by
    rw [inv_pow]; congr 1; exact Units.ext (by rw [Units.val_pow_eq_pow_val, hc])
  have hFcard : F.card = 4 := by
    have h1 : tP t h2 h12 1 ∉ ({tP t h2 h12 (-1), tP t h2 h12 s, tP t h2 h12 (-s)} :
        Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne 1 (-1) (Or.inl (by simp)) (hval _ _ (by simpa using hm1.symm)),
        hne 1 s (Or.inr (by rw [one_mul]; exact hq_inv s hsq))
          (hval _ _ (by simpa using hs1.1.symm)),
        hne 1 (-s) (Or.inr (by rw [one_mul]; exact hq_inv (-s) (by simp [hsq])))
          (hval _ _ (by simpa [neg_eq_iff_eq_neg] using hs1.2.symm))⟩
    have h2'' : tP t h2 h12 (-1) ∉ ({tP t h2 h12 s, tP t h2 h12 (-s)} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hne (-1) s (Or.inr ?_) (hval _ _ (by simpa using fun h => hs1.2 h.symm)),
        hne (-1) (-s) (Or.inr ?_) (hval _ _ (by simpa using fun h => hs1.1 h.symm))⟩
      · rw [neg_one_mul, neg_sq]; exact hq_inv s hsq
      · rw [neg_one_mul, neg_sq]; exact hq_inv (-s) (by simp [hsq])
    have h3 : tP t h2 h12 s ∉ ({tP t h2 h12 (-s)} : Finset _) := by
      rw [Finset.mem_singleton]
      refine hne s (-s) (Or.inl ?_) (hval _ _ (by simpa using hss))
      rw [inv_neg, mul_neg, mul_inv_cancel, neg_sq, one_pow]
    rw [hF, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2'',
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hsub : (F : Set t.tateCurve.toAffine.Point) ⊆ (t.tateCurve.toAffine.torsion 2 : Set _) := by
    have h2tors : ∀ c : Kˣ, c ^ 2 = 1 ∨ c ^ 2 = t.q → tP t h2 h12 c ∈
        t.tateCurve.toAffine.torsion 2 := by
      intro c hc
      rw [WeierstrassCurve.Affine.mem_torsion_iff, ← tP_pow]
      rcases hc with hc | hc
      · rw [hc, tP_one]
      · rw [hc, tP_eq_zero_iff]; exact ⟨1, by rw [zpow_one]⟩
    intro P hP
    simp only [hF, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact h2tors 1 (Or.inl (one_pow 2))
    · exact h2tors (-1) (Or.inl (by simp))
    · exact h2tors s (Or.inr hs)
    · exact h2tors (-s) (Or.inr (by rw [neg_sq, hs]))
  calc 4 = (F : Set t.tateCurve.toAffine.Point).ncard := by rw [Set.ncard_coe_finset, hFcard]
    _ ≤ (t.tateCurve.toAffine.torsion 2 : Set _).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = Nat.card (t.tateCurve.toAffine.torsion 2) := Nat.card_coe_set_eq _ |>.symm


/-- **A point of `E_q(K)` with the coordinates of `P(ζ)` is `P(ζ)`** (and `0` if `ζ ∈ q^ℤ`). -/
theorem eq_tP_of {P : t.tateCurve.toAffine.Point} {ζ : Kˣ}
    (h0 : (∃ n : ℤ, (ζ : K) = (t.q : K) ^ n) → P = 0)
    (h1 : OffOrbit t ζ → Iut.Anabelian.ptX P = t.X ζ ∧ Iut.Anabelian.ptY P = t.Y ζ ∧ P ≠ 0) :
    P = tP t h2 h12 ζ := by
  by_cases hζ : OffOrbit t ζ
  · obtain ⟨hx, hy, hP⟩ := h1 hζ
    have hnot : ζ ∉ t.qpowers := fun hq =>
      (t.mem_qpowers_iff _).mp hq |>.elim fun n hn => hζ n hn
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP
    · rw [tP, t.tatePoint_of_notMem _ _ hnot]
      exact Iut.Anabelian.some_ext hx hy
  · simp only [OffOrbit, not_forall, not_not] at hζ
    obtain ⟨n, hn⟩ := hζ
    have hq : ∃ m : ℤ, (ζ : K) = (t.q : K) ^ m :=
      ⟨-n, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right hn⟩
    rw [h0 hq, eq_comm, tP_eq_zero_iff]
    exact hq

variable [t.tateCurve.IsElliptic]

/-- **`E_q[2] ⊆ E_q(K)`**: the `2`-torsion of `E_q(Ω)` is `{P(±1), P(±s)}` (at most `4` points,
`card_torsion_two_le`; these four are distinct). -/
theorem exists_base_two {s : Kˣ} (hs : s ^ 2 = t.q) {T : Pt} (hT : 2 • T = 0) :
    ∃ c : Kˣ, T = baseK t (tP t h2 h12 c) := by
  have h2' : (2 : Ω) ≠ 0 := by
    have := (map_ne_zero (algebraMap K Ω)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  haveI : Finite ((t.tateCurve.toAffine.baseChange Ω).torsion 2) :=
    (t.tateCurve.toAffine.baseChange Ω).finite_torsion_two h2'
  exact exists_base_of_card t h2 h12
    (((t.tateCurve.toAffine.baseChange Ω).card_torsion_two_le h2').trans
      (card_torsion_two_ge t h2 h12 hs)) hT

/-- **`E_q[ℓ] ⊆ E_q(K)`** (`ℓ` odd) when `E_q(K)[ℓ]` has `ℓ²` elements: `E_q(Ω)[ℓ]` has `ℓ²`
elements (`Ω` algebraically closed, `card_torsion_eq_sq_of_odd`). -/
theorem exists_base_odd {ℓ : ℕ} (hℓ : Odd ℓ)
    (hcard : Nat.card (t.tateCurve.toAffine.torsion ℓ) = ℓ ^ 2) {T : Pt} (hT : ℓ • T = 0) :
    ∃ c : Kˣ, T = baseK t (tP t h2 h12 c) := by
  have h2' : (2 : Ω) ≠ 0 := by
    have := (map_ne_zero (algebraMap K Ω)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hℓ0 : (ℓ : Ω) ≠ 0 := by
    have := (map_ne_zero (algebraMap K Ω)).mpr
      (Nat.cast_ne_zero.mpr (by rintro rfl; simp at hℓ) : (ℓ : K) ≠ 0)
    rwa [map_natCast] at this
  have hc := WeierstrassCurve.Affine.card_torsion_eq_sq_of_odd
    (W := t.tateCurve.toAffine.baseChange Ω) h2' hℓ hℓ0
  haveI : Finite ((t.tateCurve.toAffine.baseChange Ω).torsion ℓ) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero 2 (by rintro rfl; simp at hℓ))
  exact exists_base_of_card t h2 h12 (by rw [hc, hcard]) hT

/-- **`E_q[2ℓ] ⊆ E_q(K)`** (`ℓ` odd, `E_q(K)[ℓ]` of order `ℓ²`): `T = ℓT − k(2T)` for
`ℓ = 2k + 1`. -/
theorem exists_base_two_odd {s : Kˣ} (hs : s ^ 2 = t.q) {ℓ : ℕ} (hℓ : Odd ℓ)
    (hcard : Nat.card (t.tateCurve.toAffine.torsion ℓ) = ℓ ^ 2) {T : Pt}
    (hT : (2 * ℓ) • T = 0) : ∃ c : Kˣ, T = baseK t (tP t h2 h12 c) := by
  obtain ⟨k, hk⟩ := hℓ
  obtain ⟨a, ha⟩ := exists_base_two t h2 h12 hs (T := ℓ • T) (by rw [smul_smul, hT])
  obtain ⟨b, hb⟩ := exists_base_odd t h2 h12 ⟨k, hk⟩ hcard (T := 2 • T)
    (by rw [smul_smul, mul_comm, hT])
  refine ⟨a * (b ^ k)⁻¹, ?_⟩
  have e : T = ℓ • T - k • (2 • T) := by
    rw [smul_smul, hk, add_nsmul, one_nsmul, mul_comm k 2]
    abel
  rw [e, ha, hb, tP_mul, tP_inv, tP_pow, map_add, map_neg, map_nsmul, sub_eq_add_neg]

/-- **The translation by a rational point on the source of `[m]`**: if `σ` moves the generic
point `P_m = ptM m` of the source of `[m]` by the rational point `P(w)`, then
`σ ∘ φ_m = φ_m ∘ t_w` (`φ_m = mulByNEmb m`, `t_w = transT`). -/
theorem comp_mulByNEmb_eq (m : ℕ) [NeZero m]
    (σ : Ω ≃ₐ[K₀ K (coordT (xN t.tateCurve))] Ω) {w : Kˣ} (hw : OffOrbit t w)
    (h : act t.tateCurve σ (ptM t.tateCurve m) =
      ptM t.tateCurve m + baseK t (tP t h2 h12 w)) :
    (resK t.tateCurve σ).comp (mulByNEmb t.tateCurve m) =
      (mulByNEmb t.tateCurve m).comp (transT h12 hw : TateField t →ₐ[K] TateField t) := by
  set f := mulByNEmb t.tateCurve m with hf
  have hnot : w ∉ t.qpowers := fun hq =>
    (t.mem_qpowers_iff _).mp hq |>.elim fun n hn => hw n hn
  have hg : WeierstrassCurve.Affine.Point.map (W' := t.tateCurve.toAffine)
      (transT h12 hw : TateField t →ₐ[K] TateField t) (genPt t.tateCurve) =
      genPt t.tateCurve + (show (t.tateCurve.toAffine.baseChange (TateField t)).Point from
        WeierstrassCurve.Affine.CoordinateRing.translatePoint (tateEquation h12 hw)) :=
    (WeierstrassCurve.Affine.CoordinateRing.genericPoint_add_translatePoint
      (tateEquation h12 hw)).symm
  have hb : WeierstrassCurve.Affine.Point.map (W' := t.tateCurve.toAffine) f
      (show (t.tateCurve.toAffine.baseChange (TateField t)).Point from
        WeierstrassCurve.Affine.CoordinateRing.translatePoint (tateEquation h12 hw)) =
      baseK t (tP t h2 h12 w) := by
    rw [tP, t.tatePoint_of_notMem _ _ hnot]
    change WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨f.commutes _, f.commutes _⟩
  have hpt : WeierstrassCurve.Affine.Point.map (W' := t.tateCurve.toAffine)
      (f.comp (transT h12 hw : TateField t →ₐ[K] TateField t)) (genPt t.tateCurve) =
      act t.tateCurve σ (ptM t.tateCurve m) := by
    rw [← WeierstrassCurve.Affine.Point.map_map, hg, map_add, hb, h]
    rfl
  rw [ptM, act_map] at hpt
  obtain ⟨h₁, e₁⟩ := map_genPt t.tateCurve ((resK t.tateCurve σ).comp f)
  obtain ⟨h₂, e₂⟩ := map_genPt t.tateCurve
    (f.comp (transT h12 hw : TateField t →ₐ[K] TateField t))
  rw [e₁, e₂, WeierstrassCurve.Affine.Point.some.injEq] at hpt
  exact CurvesJacobian.Cusp.algHom_ext_genXY t.tateCurve hpt.1.symm hpt.2.symm

end Points

end Iut.EtaleTheta
