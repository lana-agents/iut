/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Continuous automorphisms of `\bar{ℚ}` extend to `\bar{ℚ}_p` ([AbsTopIII] Cor 1.10 (h))

[AbsTopIII] Cor 1.10 (h) (`Topics in Absolute Anabelian Geometry III.txt` l.2512–2530) obtains
the field `\bar{k}` (`k` an MLF) from the field `\bar{k}_{NF}` of Thm 1.9 (e) as a *continuous
extension*. Here, for `\bar{ℚ} = qbar p` the algebraic closure of `ℚ` in `\bar{ℚ}_p = PadicAlgCl p`:

* **`dense_qbar`**: `\bar{ℚ}` is dense in `\bar{ℚ}_p` (approximate the coefficients of the minimal
  polynomial `f` of `x` over `ℚ_p` by rationals; the resulting monic `g ∈ ℚ[X]` is small at `x`,
  so `x` is close to one of the roots of `g`);
* **`exists_continuous_extension`**: every continuous field automorphism `τ₀` of `\bar{ℚ}` extends
  to a continuous field automorphism `τ` of `\bar{ℚ}_p`. Proof: `τ₀` is uniformly continuous, so
  it extends to `\bar{ℚ}_p → ℂ_p` (completeness of `ℂ_p`); by density the extension is a ring
  homomorphism fixing `ℚ_p`, so its image is the (normal) copy of `\bar{ℚ}_p` in `ℂ_p`, and an
  endomorphism of the algebraic extension `\bar{ℚ}_p / ℚ_p` is bijective;
* `mem_qbar_map`: field automorphisms of `\bar{ℚ}_p` preserve `\bar{ℚ}`;
* `continuous_algEquiv`: automorphisms of `\bar{ℚ}_p` over an intermediate field of
  `\bar{ℚ}_p / ℚ_p` are continuous (isometries for the spectral norm).
-/

noncomputable section

namespace Iut.Multiradial.PrimeStrip

open Polynomial

variable (p : ℕ) [Fact p.Prime]

/-- **`\bar{ℚ} ⊆ \bar{ℚ}_p`**: the algebraic closure of `ℚ` in `PadicAlgCl p`. -/
abbrev qbar : IntermediateField ℚ (PadicAlgCl p) := algebraicClosure ℚ (PadicAlgCl p)

variable {p}

lemma continuous_algebraMap_padicAlgCl : Continuous (algebraMap ℚ_[p] (PadicAlgCl p)) :=
  (algebraMap_isometry ℚ_[p] (PadicAlgCl p)).continuous

/-- **`\bar{ℚ}` is dense in `\bar{ℚ}_p`.** -/
theorem dense_qbar : Dense (qbar p : Set (PadicAlgCl p)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  set f := minpoly ℚ_[p] x
  have hf : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  set n := f.natDegree with hn
  have hn0 : 0 < n := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
  let Φ : (Fin n → ℚ_[p]) → PadicAlgCl p := fun c =>
    x ^ n + ∑ i : Fin n, algebraMap ℚ_[p] (PadicAlgCl p) (c i) * x ^ (i : ℕ)
  have hΦc : Continuous Φ := by
    refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_algebraMap_padicAlgCl.comp (continuous_apply i)).mul continuous_const
  have hΦa : Φ (fun i => f.coeff i) = 0 := by
    have h := minpoly.aeval ℚ_[p] x
    rw [← show f = minpoly ℚ_[p] x from rfl, hf.as_sum] at h
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h
    rw [← h, ← hn]
    simp only [Φ]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i => algebraMap ℚ_[p] (PadicAlgCl p) (f.coeff i) *
      x ^ i) n)
  have hU : IsOpen (Φ ⁻¹' Metric.ball 0 (ε ^ n)) := Metric.isOpen_ball.preimage hΦc
  have hd : DenseRange (fun (c : Fin n → ℚ) (i : Fin n) => ((c i : ℚ) : ℚ_[p])) :=
    DenseRange.piMap fun _ => Padic.denseRange_ratCast p
  obtain ⟨c, hc⟩ := hd.exists_mem_open hU ⟨_, by
    change Φ _ ∈ Metric.ball 0 (ε ^ n)
    rw [hΦa]
    exact Metric.mem_ball_self (pow_pos hε n)⟩
  let g : ℚ[X] := X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)
  have hdeg : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).degree < (X ^ n : ℚ[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i _ => ?_
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr i.2)
  have hg : g.Monic := (monic_X_pow n).add_of_left hdeg
  have hgdeg : g.natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]
  have hgx : aeval x g = Φ (fun i => ((c i : ℚ) : ℚ_[p])) := by
    simp only [g, Φ, map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C, map_ratCast,
      eq_ratCast]
  set gA := g.map (algebraMap ℚ (PadicAlgCl p))
  have hgA : gA.Monic := hg.map _
  have hcard : gA.roots.card = n := by
    rw [← (IsAlgClosed.splits gA).natDegree_eq_card_roots, natDegree_map, hgdeg]
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hfar : ∀ a ∈ gA.roots, ⟨ε, hε.le⟩ ≤ ‖x - a‖₊ := by
    intro a ha
    have ha' : a ∈ qbar p := by
      rw [mem_algebraicClosure_iff]
      refine ⟨g, hg.ne_zero, ?_⟩
      have := (mem_roots hgA.ne_zero).1 ha
      rwa [IsRoot, eval_map_algebraMap] at this
    by_contra hlt
    rw [not_le] at hlt
    have : a ∈ Metric.ball x ε ∩ (qbar p : Set (PadicAlgCl p)) := by
      refine ⟨?_, ha'⟩
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact_mod_cast hlt
    rw [hne] at this
    exact this
  have hge : (⟨ε, hε.le⟩ : NNReal) ^ n ≤ ‖aeval x g‖₊ := by
    rw [← eval_map_algebraMap, (IsAlgClosed.splits gA).eval_eq_prod_roots_of_monic hgA x]
    rw [show ‖(gA.roots.map (x - ·)).prod‖₊ = ((gA.roots.map fun a => ‖x - a‖₊)).prod by
        have h := map_multiset_prod (nnnormHom : PadicAlgCl p →*₀ NNReal) (gA.roots.map (x - ·))
        simpa [Multiset.map_map] using h]
    rw [← hcard, ← Multiset.card_map (fun a => ‖x - a‖₊)]
    refine Multiset.pow_card_le_prod fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    exact hfar a ha
  have hlt : ‖aeval x g‖ < ε ^ n := by
    rw [hgx]
    simpa using hc
  have : ε ^ n ≤ ‖aeval x g‖ := by exact_mod_cast hge
  exact absurd hlt (not_lt.2 this)

/-- Field automorphisms of `\bar{ℚ}_p` preserve `\bar{ℚ}`. -/
lemma mem_qbar_map (φ : PadicAlgCl p ≃+* PadicAlgCl p) {x : PadicAlgCl p} (hx : x ∈ qbar p) :
    φ x ∈ qbar p := by
  rw [mem_algebraicClosure_iff] at hx ⊢
  exact hx.algHom φ.toRingHom.toRatAlgHom

/-- Automorphisms of `\bar{ℚ}_p` over an intermediate field `L` of `\bar{ℚ}_p / ℚ_p` are
continuous: they are `ℚ_p`-linear, hence isometries of the spectral norm. -/
lemma continuous_algEquiv {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) : Continuous g := by
  have hiso : Isometry g := by
    refine AddMonoidHomClass.isometry_of_norm g fun y => ?_
    rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
    exact (spectralNorm_eq_of_equiv (g.restrictScalars ℚ_[p]) y).symm
  exact hiso.continuous

/-- **Continuous automorphisms of `\bar{ℚ}` extend to `\bar{ℚ}_p`** ([AbsTopIII] Cor 1.10 (h),
continuous extension): every continuous field automorphism `τ₀` of `\bar{ℚ} ⊆ \bar{ℚ}_p` is the
restriction of a continuous field automorphism `τ` of `\bar{ℚ}_p`. -/
theorem exists_continuous_extension (τ₀ : qbar p ≃+* qbar p) (hτ₀ : Continuous τ₀) :
    ∃ τ : PadicAlgCl p ≃+* PadicAlgCl p, Continuous τ ∧
      ∀ x : qbar p, τ (x : PadicAlgCl p) = (τ₀ x : PadicAlgCl p) := by
  -- the embedding `\bar{ℚ} → ℂ_p`
  let ι : qbar p → ℂ_[p] := fun x => ((x : PadicAlgCl p) : ℂ_[p])
  have hdA : DenseRange (Subtype.val : qbar p → PadicAlgCl p) := by
    rw [DenseRange, Subtype.range_coe]
    exact dense_qbar
  have hιu : IsUniformInducing ι :=
    (UniformSpace.Completion.isUniformInducing_coe (PadicAlgCl p)).comp
      isUniformEmbedding_subtype_val.isUniformInducing
  have hιd : DenseRange ι :=
    (UniformSpace.Completion.denseRange_coe).comp hdA
      (UniformSpace.Completion.continuous_coe (PadicAlgCl p))
  let f : qbar p → ℂ_[p] := fun x => ι (τ₀ x)
  have hfu : UniformContinuous f :=
    hιu.uniformContinuous.comp (uniformContinuous_addMonoidHom_of_continuous
      (f := τ₀.toRingHom.toAddMonoidHom) hτ₀)
  let F : ℂ_[p] → ℂ_[p] := (hιu.isDenseInducing hιd).extend f
  have hFc : Continuous F := (uniformContinuous_uniformly_extend hιu hιd hfu).continuous
  have hFι : ∀ x, F (ι x) = f x := uniformly_extend_of_ind hιu hιd hfu
  -- `G = F ∘ coe : \bar{ℚ}_p → ℂ_p`
  let G : PadicAlgCl p → ℂ_[p] := fun x => F (x : ℂ_[p])
  have hGc : Continuous G := hFc.comp (UniformSpace.Completion.continuous_coe _)
  have hGq : ∀ x : qbar p, G x = ι (τ₀ x) := hFι
  have hGadd : ∀ x y, G (x + y) = G x + G y := by
    intro x y
    refine hdA.induction_on₂ (p := fun x y => G (x + y) = G x + G y)
      (isClosed_eq (hGc.comp continuous_add)
        ((hGc.comp continuous_fst).add (hGc.comp continuous_snd))) (fun a b => ?_) x y
    change G ((a + b : qbar p) : PadicAlgCl p) = _
    rw [hGq, hGq, hGq, map_add]
    simp [ι, UniformSpace.Completion.coe_add]
  have hGmul : ∀ x y, G (x * y) = G x * G y := by
    intro x y
    refine hdA.induction_on₂ (p := fun x y => G (x * y) = G x * G y)
      (isClosed_eq (hGc.comp continuous_mul)
        ((hGc.comp continuous_fst).mul (hGc.comp continuous_snd))) (fun a b => ?_) x y
    change G ((a * b : qbar p) : PadicAlgCl p) = _
    rw [hGq, hGq, hGq, map_mul]
    simp [ι, UniformSpace.Completion.coe_mul]
  have hG1 : G 1 = 1 := by
    change G ((1 : qbar p) : PadicAlgCl p) = 1
    rw [hGq, map_one]
    simp [ι]
  let Gr : PadicAlgCl p →+* ℂ_[p] :=
    { toFun := G, map_one' := hG1, map_mul' := hGmul, map_zero' := by
        have := hGadd 0 0
        simpa using this
      map_add' := hGadd }
  -- `G` fixes `ℚ_p`
  have hGQp : Gr.comp (algebraMap ℚ_[p] (PadicAlgCl p)) = algebraMap ℚ_[p] ℂ_[p] := by
    have hc1 : Continuous (Gr.comp (algebraMap ℚ_[p] (PadicAlgCl p))) :=
      hGc.comp continuous_algebraMap_padicAlgCl
    have hc2 : Continuous (algebraMap ℚ_[p] ℂ_[p]) := by
      rw [IsScalarTower.algebraMap_eq ℚ_[p] (PadicAlgCl p) ℂ_[p]]
      exact (UniformSpace.Completion.continuous_coe _).comp continuous_algebraMap_padicAlgCl
    refine RingHom.coe_inj ((Padic.denseRange_ratCast p).equalizer hc1 hc2 ?_)
    funext q
    simp
  let Ga : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] :=
    { Gr with commutes' := fun r => RingHom.congr_fun hGQp r }
  -- the image of `G` is the copy of `\bar{ℚ}_p` in `ℂ_p`
  let e : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
  let E : IntermediateField ℚ_[p] ℂ_[p] := e.fieldRange
  let eE : PadicAlgCl p ≃ₐ[ℚ_[p]] E := AlgEquiv.ofInjectiveField e
  haveI : Normal ℚ_[p] (PadicAlgCl p) := IsAlgClosure.normal ℚ_[p] (PadicAlgCl p)
  haveI : Normal ℚ_[p] E := Normal.of_algEquiv eE
  have hrange : ∀ x, Ga x ∈ E := by
    intro x
    have h := AlgHom.fieldRange_of_normal (E := E) (Ga.comp eE.symm.toAlgHom)
    rw [← h]
    exact ⟨eE x, by simp⟩
  let τa : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p :=
    eE.symm.toAlgHom.comp (Ga.codRestrict E.toSubalgebra hrange)
  have hτa : ∀ x, ((τa x : PadicAlgCl p) : ℂ_[p]) = G x := by
    intro x
    have h : eE (τa x) = ⟨Ga x, hrange x⟩ := by
      change eE (eE.symm _) = _
      rw [AlgEquiv.apply_symm_apply]
      rfl
    exact congrArg Subtype.val h
  let τ : PadicAlgCl p ≃+* PadicAlgCl p :=
    (AlgEquiv.ofBijective τa (Algebra.IsAlgebraic.algHom_bijective τa)).toRingEquiv
  have hcoe : Topology.IsEmbedding ((↑) : PadicAlgCl p → ℂ_[p]) :=
    (UniformSpace.Completion.isUniformEmbedding_coe (PadicAlgCl p)).isEmbedding
  refine ⟨τ, ?_, fun x => ?_⟩
  · rw [hcoe.continuous_iff]
    change Continuous fun x => ((τa x : PadicAlgCl p) : ℂ_[p])
    simp_rw [hτa]
    exact hGc
  · apply UniformSpace.Completion.coe_injective (PadicAlgCl p)
    change ((τa x : PadicAlgCl p) : ℂ_[p]) = _
    rw [hτa, hGq]

end Iut.Multiradial.PrimeStrip
