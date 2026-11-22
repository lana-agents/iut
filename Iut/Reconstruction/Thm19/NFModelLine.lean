/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import CurvesJacobian.Kummer.NF

/-!
# The NF-model of the coarse line `|C_L|` over any field of characteristic zero (R8b step 1)

IUT I, Remark 3.1.7 (i) (`Inter-universal Teichmuller Theory I.txt` l.4320–4345): `C_F` has a
unique model `C_{F_mod}` over `F_mod`; for `v ∈ V_mod`, `C_v` is its base change to `(F_mod)_v`;
for `L = F_mod` or `L = (F_mod)_v` the coarse space `|C_L|` of `C_L` is the affine line over `L`,
and the rational functions on `C_L` are those of `|C_L|`, i.e. the elements of `L(x)` (`x` the
coordinate of `|C_L|`). [AbsTopIII] Def. 1.7 (l.2040–2050) asks for a descent of `X_{k̄}` to
`k̄_NF = ℚ̄ ∩ k̄` (an NF-curve); over a number field this is `nfModelNF` (`F_NF = F k̄`), but over
`(F_mod)_v` (`k̄_NF ⊊ k̄`) the model has to be produced. For the coarse line this is the field
`ℚ̄(t)`: since `|C_{F_mod}|` is the `x`-line over `F_mod ⊆ ℚ̄`, its function field over `ℚ̄` is
`ℚ̄(x)`, and `|C_v|_{\bar{L}} = |C_{F_mod}|_{ℚ̄} ×_{ℚ̄} \bar{L}`.

Here, for a Galois model `D` (`pi1`'s `GaloisData k t`) whose function field is the whole
`k(t)` (`D.H = ⊤`, e.g. **`lineData`**, the Galois model of the `t`-line):

* `linearDisjoint_adjoin_kbarNF`: `ℚ̄(t)` and `k̄` are linearly disjoint over `ℚ̄` when `t` is
  transcendental over `k̄` (clearing denominators and comparing coefficients);
* `mem_F_baseChange_iff_of_H_eq_top`: `F k̄ = k̄(t)`;
* **`nfModelOfHTop`**: the NF-model `F_NF = ℚ̄(t)` (curves-jacobian `NFModel`), with `t ∈ F_NF`
  (`t_mem_nfModelOfHTop`); **`nfModelLine`** for `lineData`.

These hold over any `k` of characteristic `0`; with `[Fact (IsTorallyKummerFaithful k)]` (e.g. `k`
a finite extension of `ℚ_p`, `fact_isTorallyKummerFaithful_localField`) the reconstruction
`recFunctionField` of `Thm19/RecFunctionField.lean` applies to `nfModelLine` (R8b, see
`Plans/MR9Plan.md`, "R8b scoping").
-/

open KummerTheory Curve AffOrbicurve WeilCurves.FunctionField CurvesJacobian.Kummer Polynomial

universe u

noncomputable section

namespace Iut.Reconstruction.Thm19

open CurvesJacobian

set_option linter.unusedSectionVars false

section LinearDisjoint

variable {K M Ω : Type*} [Field K] [Field M] [Field Ω] [Algebra K M] [Algebra M Ω] [Algebra K Ω]
  [IsScalarTower K M Ω]

/-- **Comparing coefficients**: if `t` is transcendental over `M` and `b : ι → M` is `K`-linearly
independent, then `∑ R_i(t) b_i = 0` with `R_i ∈ K[X]` forces all `R_i = 0`. -/
theorem eq_zero_of_sum_aeval_mul_eq_zero {t : Ω} (ht : Transcendental M t) {ι : Type*}
    {b : ι → M} (hb : LinearIndependent K b) (s : Finset ι) (R : ι → K[X])
    (h : ∑ i ∈ s, aeval t (R i) * algebraMap M Ω (b i) = 0) : ∀ i ∈ s, R i = 0 := by
  set Q : M[X] := ∑ i ∈ s, (R i).map (algebraMap K M) * C (b i) with hQ
  have hQt : aeval t Q = 0 := by
    rw [hQ, map_sum, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_map_algebraMap]
  have hQ0 : Q = 0 := transcendental_iff_injective.1 ht (hQt.trans (map_zero _).symm)
  intro i hi
  ext n
  have hn : ∑ j ∈ s, (R j).coeff n • b j = 0 := by
    have := congrArg (fun p => Polynomial.coeff p n) hQ0
    simp only [hQ, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _)
  rw [coeff_zero]
  exact linearIndependent_iff'.1 hb s (fun j => (R j).coeff n) hn i hi

end LinearDisjoint

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [CharZero k] [CharZero Ω]

/-- `t` transcendental over `k̄` is transcendental over `k̄` viewed as an extension of `k̄_NF`. -/
lemma transcendental_kbarNF {t : Ω} (ht : Transcendental (kbar k Ω) t) :
    Transcendental (kbarNF k Ω) t := fun ⟨p, hp0, hp⟩ => by
  let φ : kbarNF k Ω →+* kbar k Ω :=
    { toFun := fun x => ⟨x, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Injective φ := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  refine ht ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).2 hp0, ?_⟩
  have hc : (algebraMap (kbar k Ω) Ω).comp φ = algebraMap (kbarNF k Ω) Ω := RingHom.ext fun _ => rfl
  rw [aeval_def, eval₂_map, hc, ← aeval_def]
  exact hp

variable (k) in
/-- **`ℚ̄(t)` and `k̄` are linearly disjoint over `ℚ̄`** (`t` transcendental over `k̄`). -/
theorem linearDisjoint_adjoin_kbarNF {t : Ω} (ht : Transcendental (kbar k Ω) t) :
    (IntermediateField.adjoin (algebraicClosure ℚ Ω) {t}).LinearDisjoint (kbarNF k Ω) := by
  classical
  set A := IntermediateField.adjoin (algebraicClosure ℚ Ω) {t}
  let b := Module.Basis.ofVectorSpace (algebraicClosure ℚ Ω) (kbarNF k Ω)
  refine IntermediateField.LinearDisjoint.of_basis_right b ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hrep : ∀ j, ∃ r d : (algebraicClosure ℚ Ω)[X], aeval t d ≠ 0 ∧
      (g j : Ω) = aeval t r / aeval t d := by
    intro j
    obtain ⟨r, d, hrd⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (algebraicClosure ℚ Ω) (g j : Ω)).1 (g j).2
    by_cases hd : aeval t d = 0
    · exact ⟨0, 1, by simp, by rw [hrd, hd, div_zero, map_zero, zero_div]⟩
    · exact ⟨r, d, hd, hrd⟩
  choose r d hd hrd using hrep
  set S := ∏ j ∈ s, d j with hSd
  have hS : aeval t S ≠ 0 := by
    rw [hSd, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => hd j
  have hgS : ∀ j ∈ s, (g j : Ω) * aeval t S = aeval t (r j * ∏ m ∈ s.erase j, d m) := by
    intro j hj
    rw [hSd, ← Finset.mul_prod_erase s d hj, map_mul, map_mul, hrd j, ← mul_assoc,
      div_mul_cancel₀ _ (hd j)]
  have hsum : ∑ j ∈ s, aeval t (r j * ∏ m ∈ s.erase j, d m) *
      algebraMap (kbarNF k Ω) Ω (b j) = 0 := by
    have h0 : (∑ j ∈ s, g j • (kbarNF k Ω).val (b j) : Ω) = 0 := hg
    calc _ = ∑ j ∈ s, ((g j : Ω) * aeval t S) * algebraMap (kbarNF k Ω) Ω (b j) :=
          Finset.sum_congr rfl fun j hj => by rw [hgS j hj]
      _ = aeval t S * ∑ j ∈ s, g j • (kbarNF k Ω).val (b j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def]
          change _ = aeval t S * ((g j : Ω) * (b j : Ω))
          change (g j : Ω) * aeval t S * (b j : Ω) = _
          ring
      _ = 0 := by rw [h0, mul_zero]
  have h0 : r i * ∏ m ∈ s.erase i, d m = 0 :=
    eq_zero_of_sum_aeval_mul_eq_zero (transcendental_kbarNF ht) b.linearIndependent s _ hsum i hi
  have h1 := hgS i hi
  rw [h0, map_zero] at h1
  exact Subtype.ext ((mul_eq_zero.1 h1).resolve_right hS)

variable {t : Ω} (D : Pi1.Orbifold.GaloisData k t) [IsGalois (K₀ k t) Ω]

/-- **`F k̄ = k̄(t)`** when the function field of `D` is all of `k(t)` (`D.H = ⊤`). -/
theorem mem_F_baseChange_iff_of_H_eq_top (hH : D.H = ⊤) {x : Ω} :
    x ∈ F (baseChange D) ↔ x ∈ K₀ (kbar k Ω) t := by
  have hH' : (baseChange D).H = ⊤ := by
    ext σ
    simp [mem_baseChange_H, hH]
  have hfix : F (baseChange D) = ⊥ := by
    change IntermediateField.fixedField (baseChange D).H = ⊥
    rw [hH', ← IntermediateField.fixingSubgroup_bot]
    exact InfiniteGalois.fixedField_fixingSubgroup ⊥
  rw [hfix, IntermediateField.mem_bot]
  exact ⟨fun ⟨y, hy⟩ => by rw [← hy]; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

lemma t_mem_F_baseChange : t ∈ F (baseChange D) :=
  le_F_baseChange D fun σ => σ.1.commutes ⟨t, IntermediateField.mem_adjoin_simple_self k t⟩

/-- **The NF-model `F_NF = ℚ̄(t)`** of a Galois model whose function field is `k(t)`
(`D.H = ⊤`; IUT I, Rem. 3.1.7 (i): `|C_L|` is the affine line over `L`, defined over `F_mod`). -/
def nfModelOfHTop (hH : D.H = ⊤) : NFModel D where
  FNF := (IntermediateField.adjoin (algebraicClosure ℚ Ω) {t}).toSubfield
  algebraic_mem x hx := (IntermediateField.adjoin (algebraicClosure ℚ Ω) {t}).algebraMap_mem
    ⟨x, mem_algebraicClosure_iff.2 hx⟩
  mem_F x hx := by
    have hx' : x ∈ Subfield.closure (Set.range (algebraMap (algebraicClosure ℚ Ω) Ω) ∪ {t}) := hx
    refine (Subfield.closure_le (t := (F (baseChange D)).toSubfield)).2 ?_ hx'
    rintro y (⟨z, rfl⟩ | rfl)
    · exact kbar_le_F_baseChange D (mem_kbar_of_isAlgebraic (mem_algebraicClosure_iff.1 z.2))
    · exact t_mem_F_baseChange D
  isAlgebraic_of_mem_kbar x hx hxk := by
    have hinf := (linearDisjoint_adjoin_kbarNF k (transcendental_kbar (D := D))).inf_eq_bot
    have hmem : x ∈ IntermediateField.adjoin (algebraicClosure ℚ Ω) {t} ⊓ kbarNF k Ω :=
      ⟨hx, hxk⟩
    rw [hinf, IntermediateField.mem_bot] at hmem
    obtain ⟨y, rfl⟩ := hmem
    exact mem_algebraicClosure_iff.1 y.2
  mem_closure x hx := by
    rw [mem_F_baseChange_iff_of_H_eq_top D hH] at hx
    have hx' : x ∈ Subfield.closure (Set.range (algebraMap (kbar k Ω) Ω) ∪ {t}) := hx
    refine (Subfield.closure_le.2 ?_) hx'
    rintro y (⟨z, rfl⟩ | rfl)
    · exact Subfield.subset_closure (Or.inr z.2)
    · exact Subfield.subset_closure (Or.inl (IntermediateField.subset_adjoin _ _ rfl))
  cusp_nf _ _ ht := ⟨t, IntermediateField.subset_adjoin _ _ rfl, ht⟩
  linearDisjoint := linearDisjoint_adjoin_kbarNF k (transcendental_kbar (D := D))

lemma mem_nfModelOfHTop_iff (hH : D.H = ⊤) {x : Ω} :
    x ∈ (nfModelOfHTop D hH).FNF ↔ x ∈ IntermediateField.adjoin (algebraicClosure ℚ Ω) {t} :=
  Iff.rfl

lemma t_mem_nfModelOfHTop (hH : D.H = ⊤) : t ∈ (nfModelOfHTop D hH).FNF :=
  IntermediateField.subset_adjoin _ _ rfl

variable (k) in
/-- **The Galois model of the `t`-line** over `k` (`H = H_L = Gal(Ω/k(t))`). -/
def lineData (ht : Transcendental k t) : Pi1.Orbifold.GaloisData k t where
  H := ⊤
  HL := ⊤
  le := le_rfl
  isOpen_HL := by rw [Subgroup.coe_top]; exact isOpen_univ
  conj_mem _ _ _ _ := Subgroup.mem_top _
  transcendental := ht

lemma lineData_H (ht : Transcendental k t) : (lineData k ht).H = ⊤ := rfl

instance (ht : Transcendental k t) : Fact ((lineData k ht).H ≤ (lineData k ht).HL) :=
  ⟨le_rfl⟩

/-- The function field of `lineData` is `k(t)`. -/
theorem mem_F_lineData_iff (ht : Transcendental k t) {x : Ω} :
    x ∈ F (lineData k ht) ↔ x ∈ K₀ k t := by
  have hfix : F (lineData k ht) = ⊥ := by
    change IntermediateField.fixedField ⊤ = ⊥
    rw [← IntermediateField.fixingSubgroup_bot]
    exact InfiniteGalois.fixedField_fixingSubgroup ⊥
  rw [hfix, IntermediateField.mem_bot]
  exact ⟨fun ⟨y, hy⟩ => by rw [← hy]; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- **`k` is algebraically closed in `k(t)`**, from any Galois model `D'` with the same
`k`, `t`, `Ω` in whose function field `k` is algebraically closed (`F (lineData) = k(t) ⊆ F D'`). -/
theorem mem_range_of_isAlgebraic_F_lineData (ht : Transcendental k t)
    (D' : Pi1.Orbifold.GaloisData k t)
    (hk : ∀ x : F D', IsAlgebraic k x → x ∈ Set.range (algebraMap k (F D')))
    (x : F (lineData k ht)) (hx : IsAlgebraic k x) :
    x ∈ Set.range (algebraMap k (F (lineData k ht))) := by
  have hle : (x : Ω) ∈ F D' := fun σ => x.2 ⟨σ.1, Subgroup.mem_top _⟩
  have hxΩ : IsAlgebraic k (x : Ω) :=
    (isAlgebraic_algHom_iff ((F (lineData k ht)).val.restrictScalars k)
      Subtype.val_injective).2 hx
  have hx' : IsAlgebraic k (⟨x, hle⟩ : F D') :=
    (isAlgebraic_algHom_iff ((F D').val.restrictScalars k) Subtype.val_injective).1 hxΩ
  obtain ⟨c, hc⟩ := hk _ hx'
  refine ⟨c, Subtype.ext ?_⟩
  have h := congrArg Subtype.val hc
  exact h

/-- **The NF-model `ℚ̄(t)` of the `t`-line** over any field `k` of characteristic `0`. -/
abbrev nfModelLine (ht : Transcendental k t) : NFModel (lineData k ht) :=
  nfModelOfHTop (lineData k ht) rfl

end Iut.Reconstruction.Thm19
