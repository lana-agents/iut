/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.CuspEval

/-!
# [AbsTopIII] Thm 1.9 (b), (d) at one stage: the NF-Kummer test along isomorphisms preserving
the NF-point decomposition groups (MR9 wave 8, local NF-stage chain)

[AbsTopIII] Thm 1.9 (`Topics in Absolute Anabelian Geometry III.txt` l.2109–2199) is stated over
any sub-`p`-adic field. Over a field `k` that is not a number field (e.g. `k = K_v`), the
Kummer classes of the NF-rational functions are singled out *group-theoretically* by the test of
[AbsTopIII] Prop 1.8 (i) (`IsNFKummerTest`): some positive multiple restricts trivially to the
decomposition group of one NF-point and nontrivially to that of another
(`Thm19/NFKummer.lean`, `isNFKummerTest_iff`, over any torally Kummer-faithful `k`). So an
isomorphism of Galois models which maps the decomposition groups of NF-points to (conjugates of)
decomposition groups of NF-points carries this test along, and with it the Kummer classes of the
NF-rational functions (up to positive multiples). This is the point where the NF-point
permutation hypothesis of the local NF-stage debt of `PrimeStrip/LocalNFStage.lean` enters
the local reconstruction. Here, generically for Galois models `D`,
`D'` over fields of characteristic `0` with NF-models `N`, `N'`:

* `MapsNFDecomps N N' e`: `e : Π_U ≃ₜ* Π_{U'}` maps the image of the decomposition group of every
  NF-point `x ∈ U(k_x)`, `[k_x : k] < ∞`, onto a conjugate of the image of the decomposition group
  of such an NF-point of `U'` (the points of the test);
* **`restrictTrivAt_h1Congr`**, **`restrictNontrivAt_h1Congr`**: `η|_x = 0` (resp. `≠ 0`) at
  some NF-point is carried along `h1Congr e χ` (via `restrictClosed_eq_one_iff` and
  `decompTriv_h1Congr_iff`);
* **`isNFKummerTest_h1Congr`**: the test of Prop 1.8 (i) is carried along `h1Congr e χ`;
* **`exists_pow_eq_kummer_h1Congr`**: if `η ∈ P_U` and `h1Congr e χ η ∈ P_{U'}`, and some positive
  multiple of `η` is the Kummer class of a nonconstant NF-rational unit, then so is some positive
  multiple of `h1Congr e χ η` (Prop 1.8 (i) on both sides; torally Kummer-faithful `k'`, e.g. a
  finite extension of `ℚ_p`, and a Kummer-faithful Jacobian on the target).

**Not done here:** the stages (Belyi cuspidalisations `V ⊆ U` with NF complement, the colimit of
Thm 1.9 (d) over them, and the matching of `P_V`), i.e. the rest of the local `RecTripleIso` chain.
-/

open KummerTheory Curve AffOrbicurve IsLocalRing CurvesJacobian.Kummer

universe u

noncomputable section

namespace Iut.Reconstruction.Thm19

section Transport

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  {D : Pi1.Orbifold.GaloisData k t} [IsGalois (K₀ k t) Ω] [CharZero k] [CharZero Ω]
  [IsAlgClosed Ω] (N : NFModel D) (hHL : D.HL = D.H)
  {k' Ω' : Type u} [Field k'] [Field Ω'] [Algebra k' Ω'] {t' : Ω'}
  {D' : Pi1.Orbifold.GaloisData k' t'} [IsGalois (K₀ k' t') Ω'] [CharZero k'] [CharZero Ω']
  [IsAlgClosed Ω'] (N' : NFModel D') (hHL' : D'.HL = D'.H)

/-- **`e` maps the decomposition groups of NF-points to those of NF-points**: for every NF-point
`x ∈ U(k_x)` with `[k_x : k] < ∞` (a place `A ⊇ k` of `Ω` with `t ∈ A`, the points of the test of
[AbsTopIII] Prop 1.8 (i)), the image of `D_A → Π_U` is mapped by `e` onto a conjugate of the
image of `D_{A'} → Π_{U'}` for such an NF-point `A'` of `U'`. -/
def MapsNFDecomps (e : Pi D ≃ₜ* Pi D') : Prop :=
  ∀ (A : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ A) (_ : t ∈ A), N.IsNFPoint A →
    letI := Decomposition.residueAlgebra A hk
    Algebra.IsIntegral k (ResidueField A) →
    FiniteDimensional k (Decomposition.pointField (F D) A hk
      (Decomposition.residue_algebraMap_residueAlgebra A hk)) →
    ∃ (A' : ValuationSubring Ω') (hk' : ∀ c : k', algebraMap k' Ω' c ∈ A') (_ : t' ∈ A'),
      N'.IsNFPoint A' ∧
      letI := Decomposition.residueAlgebra A' hk'
      Algebra.IsIntegral k' (ResidueField A') ∧
      FiniteDimensional k' (Decomposition.pointField (F D') A' hk'
        (Decomposition.residue_algebraMap_residueAlgebra A' hk')) ∧
      ∃ M : Pi D', (decompToPi D A).range.map e.toMulEquiv.toMonoidHom =
        (decompToPi D' A').range.map (MulAut.conj M).toMonoidHom

variable {N N'}

/-- **`η|_x = 0` at an NF-point is carried along `h1Congr e χ`** if `e` maps NF-points to
NF-points. -/
theorem restrictTrivAt_h1Congr (e : Pi D ≃ₜ* Pi D')
    (χ : ZHatOne (F D) Ω ≃ₜ* ZHatOne (F D') Ω') (hχ : ∀ p z, χ (p • z) = e p • χ z)
    (he : MapsNFDecomps N N' e) {η : ContH1 (Pi D) (ZHatOne (F D) Ω)}
    (h : RestrictTrivAt N hHL η) : RestrictTrivAt N' hHL' (h1Congr e χ hχ η) := by
  obtain ⟨A, hk, ht, hA, hint, hfin, h1⟩ := h
  letI := Decomposition.residueAlgebra A hk
  obtain ⟨A', hk', ht', hA', hint', hfin', M, hdec⟩ := he A hk ht hA hint hfin
  letI := Decomposition.residueAlgebra A' hk'
  refine ⟨A', hk', ht', hA', hint', hfin', ?_⟩
  rw [restrictClosed_eq_one_iff] at h1 ⊢
  exact (decompTriv_h1Congr_iff A hk (Decomposition.residue_algebraMap_residueAlgebra A hk)
    A' hk' (Decomposition.residue_algebraMap_residueAlgebra A' hk') e χ hχ M hdec η).1 h1

/-- **`η|_x ≠ 0` at an NF-point is carried along `h1Congr e χ`** if `e` maps NF-points to
NF-points. -/
theorem restrictNontrivAt_h1Congr (e : Pi D ≃ₜ* Pi D')
    (χ : ZHatOne (F D) Ω ≃ₜ* ZHatOne (F D') Ω') (hχ : ∀ p z, χ (p • z) = e p • χ z)
    (he : MapsNFDecomps N N' e) {η : ContH1 (Pi D) (ZHatOne (F D) Ω)}
    (h : RestrictNontrivAt N hHL η) : RestrictNontrivAt N' hHL' (h1Congr e χ hχ η) := by
  obtain ⟨A, hk, ht, hA, hint, hfin, h1⟩ := h
  letI := Decomposition.residueAlgebra A hk
  obtain ⟨A', hk', ht', hA', hint', hfin', M, hdec⟩ := he A hk ht hA hint hfin
  letI := Decomposition.residueAlgebra A' hk'
  refine ⟨A', hk', ht', hA', hint', hfin', fun h2 => h1 ?_⟩
  rw [restrictClosed_eq_one_iff] at h2 ⊢
  exact (decompTriv_h1Congr_iff A hk (Decomposition.residue_algebraMap_residueAlgebra A hk)
    A' hk' (Decomposition.residue_algebraMap_residueAlgebra A' hk') e χ hχ M hdec η).2 h2

/-- **The test of [AbsTopIII] Prop 1.8 (i) is carried along `h1Congr e χ`** if `e` maps the
decomposition groups of NF-points to those of NF-points. -/
theorem isNFKummerTest_h1Congr (e : Pi D ≃ₜ* Pi D')
    (χ : ZHatOne (F D) Ω ≃ₜ* ZHatOne (F D') Ω') (hχ : ∀ p z, χ (p • z) = e p • χ z)
    (he : MapsNFDecomps N N' e) {η : ContH1 (Pi D) (ZHatOne (F D) Ω)}
    (h : IsNFKummerTest N hHL η) : IsNFKummerTest N' hHL' (h1Congr e χ hχ η) := by
  obtain ⟨M, hM, h1, h2⟩ := h
  refine ⟨M, hM, ?_, ?_⟩
  · rw [← map_pow]
    exact restrictTrivAt_h1Congr hHL hHL' e χ hχ he h1
  · rw [← map_pow]
    exact restrictNontrivAt_h1Congr hHL hHL' e χ hχ he h2

include hHL hHL' in
/-- **[AbsTopIII] Thm 1.9 (b), (d) at one stage: Kummer classes of NF-rational functions are
carried along isomorphisms preserving the NF-point decomposition groups** (up to positive
multiples, the exact form of Prop 1.8 (i) over `k`). If `e` maps the decomposition groups of
NF-points to those of NF-points, `η ∈ P_U`, `h1Congr e χ η ∈ P_{U'}`, and some positive multiple
of `η` is the Kummer class of a nonconstant NF-rational unit of `U`, then some positive multiple
of `h1Congr e χ η` is the Kummer class of a nonconstant NF-rational unit of `U'`. Inputs: `k`,
`k'` torally Kummer-faithful (number fields, finite extensions of `ℚ_p`), a Kummer-faithful
Jacobian on the target, `k` (resp. `k'`) algebraically closed in `F D` (resp. `F D'`). -/
theorem exists_pow_eq_kummer_h1Congr (htf : IsTorallyKummerFaithful k)
    (hkF : ∀ x : F D, IsAlgebraic k x → x ∈ Set.range (algebraMap k (F D)))
    (htf' : IsTorallyKummerFaithful k') (hJ' : IsKummerFaithfulJac D')
    (hkF' : ∀ x : F D', IsAlgebraic k' x → x ∈ Set.range (algebraMap k' (F D')))
    (e : Pi D ≃ₜ* Pi D')
    (χ : ZHatOne (F D) Ω ≃ₜ* ZHatOne (F D') Ω') (hχ : ∀ p z, χ (p • z) = e p • χ z)
    (he : MapsNFDecomps N N' e) {η : ContH1 (Pi D) (ZHatOne (F D) Ω)}
    (hη' : h1Congr e χ hχ η ∈ PU D')
    (h : ∃ M : ℕ, 0 < M ∧ ∃ w : units D, η ^ M = kummerMapZHat D w ∧
      w ∉ Set.range (constUnit D) ∧ N.IsNFFunction ((w : (F D)ˣ) : F D)) :
    ∃ M : ℕ, 0 < M ∧ ∃ w : units D', h1Congr e χ hχ η ^ M = kummerMapZHat D' w ∧
      w ∉ Set.range (constUnit D') ∧ N'.IsNFFunction ((w : (F D')ˣ) : F D') := by
  obtain ⟨M, hM, w, hw, hwc, hwNF⟩ := h
  -- the "if" direction of Prop 1.8 (i) on the source
  obtain ⟨M', hM', h₁, h₂⟩ := N.exists_restrictClosed_of_isNF htf hHL w
    (transcendental_of_not_mem_range_constUnit hkF w hwc) hwNF
  have htest : IsNFKummerTest N hHL η := by
    refine ⟨M * M', Nat.mul_pos hM hM', ?_, ?_⟩
    · rw [pow_mul, hw, ← map_pow]
      exact h₁
    · rw [pow_mul, hw, ← map_pow]
      exact h₂
  -- the "only if" direction on the target
  exact (isNFKummerTest_iff htf' hJ' hkF' _ hη').1
    (isNFKummerTest_h1Congr hHL hHL' e χ hχ he htest)

end Transport

end Iut.Reconstruction.Thm19
