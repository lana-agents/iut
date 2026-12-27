/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.Values
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.FieldTheory.AbelRuffini

/-!
# Values of κ-coric functions over a solvably closed `L^□` (IUT I, Rem. 3.1.7 (ii)) (WP-KAPPA2)

**Paper.** IUT I, Remark 3.1.7 (ii) (`references/iut1.txt` l.3995–4012): "Let `L^□` be an
intermediate field between `L` and `\bar{L}` that is solvably closed [cf. [GlSol], Definition 1,
(i)], i.e., has no nontrivial abelian extensions. [...] it follows immediately [...] (respectively,
from the existence of `f_sol` [together with the well-known fact that the symmetric group on 4
letters is solvable]) that every element of `L` (respectively, `L^□`) appears as a value of some
κ-coric rational function on `C_L` at some `L`- (respectively, `L^□`-) valued point of `C_L` that
is not critical."

## Results (all **proved**, no named hypothesis)

* `isSolvable_perm_fin_four`: `S₄` is solvable (not in Mathlib; from `A₄ = ker(sign)` and
  Mathlib's `alternatingGroup.kleinFour_eq_commutator`), hence
  `isSolvable_gal_of_natDegree_le_four`.
* `IsSolvablyClosed S Lb` (a definition: every finite Galois subextension of `Lb / S` with
  commutative group is trivial; for `Lb` an algebraic closure of `S` this is "has no nontrivial
  abelian extensions") and `mem_range_of_isRoot`: a solvably closed field contains the roots of its
  polynomials of degree `≤ 4`.
* `exists_value_eq_solvablyClosed` (generic) and **`Genuine.exists_value_eq_sol`** (`L = F_mod`),
  **`Genuine.exists_value_eq_solV`** (`L = (F_mod)_v`): the paper's claim for `L^□`, with the
  function `f_sol` of `Kappa/InfKappa.lean` (defined over `F_mod`) and `b` a root of the quartic
  `f_sol(x) = c`. **Input:** `L^□` is any subfield of `\bar{L}` containing `L` and solvably closed
  (an explicit argument; whether a given field, e.g. `F_sol`, is solvably closed is not examined).
  As in `Kappa/Values.lean`, the point `b` is an `L^□`-point of the coarse space `𝔸¹_x`.
-/

open Polynomial
open scoped commutatorElement

noncomputable section

namespace Iut.Multiradial.Kappa.Sol

/-- **`A₄` is solvable**: its commutator subgroup is the Klein four group (Mathlib's
`alternatingGroup.kleinFour_eq_commutator`), which is commutative. Proved. -/
theorem isSolvable_alternatingGroup_fin_four : IsSolvable (alternatingGroup (Fin 4)) := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  haveI : IsKleinFour (alternatingGroup.kleinFour (Fin 4)) :=
    alternatingGroup.kleinFour_isKleinFour h4
  haveI : IsSolvable (alternatingGroup.kleinFour (Fin 4)) :=
    isSolvable_of_comm IsKleinFour.isMulCommutative.is_comm.comm
  refine solvable_of_ker_le_range (alternatingGroup.kleinFour (Fin 4)).subtype
    (Abelianization.of (G := alternatingGroup (Fin 4))) ?_
  rw [Abelianization.ker_of, Subgroup.range_subtype, alternatingGroup.kleinFour_eq_commutator h4]

/-- **`S₄` is solvable** (`A₄` is the kernel of the sign). Proved. -/
theorem isSolvable_perm_fin_four : IsSolvable (Equiv.Perm (Fin 4)) := by
  haveI := isSolvable_alternatingGroup_fin_four
  refine solvable_of_ker_le_range (alternatingGroup (Fin 4)).subtype Equiv.Perm.sign ?_
  rw [Subgroup.range_subtype]
  rfl

/-- **The Galois group of a polynomial of degree `≤ 4` is solvable** (it embeds into the
permutations of at most 4 roots, hence into `S₄`). Proved. -/
theorem isSolvable_gal_of_natDegree_le_four {S : Type*} [Field S] (p : S[X])
    (hp : p.natDegree ≤ 4) : IsSolvable p.Gal := by
  haveI := isSolvable_perm_fin_four
  classical
  let R := p.rootSet p.SplittingField
  have hcard : Fintype.card R ≤ Fintype.card (Fin 4) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (ncard_rootSet_le p p.SplittingField).trans hp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let φ : Equiv.Perm R →* Equiv.Perm (Fin 4) :=
    Equiv.Perm.extendDomainHom (Equiv.ofInjective e e.injective)
  haveI : IsSolvable (Equiv.Perm R) :=
    solvable_of_solvable_injective (Equiv.Perm.extendDomainHom_injective _ : Function.Injective φ)
  haveI : Fact ((p.map (algebraMap S p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  exact solvable_of_solvable_injective (Polynomial.Gal.galActionHom_injective p p.SplittingField)

variable (S Lb : Type*) [Field S] [Field Lb] [Algebra S Lb]

/-- **`S` is solvably closed in `Lb`** ([GlSol], Def. 1 (i), as quoted in IUT I, Rem. 3.1.7 (ii):
"has no nontrivial abelian extensions"): every finite Galois subextension of `Lb / S` with
commutative Galois group is trivial. For `Lb` an algebraic closure of `S` this is the paper's
notion (every finite extension of `S` embeds in `Lb`). A definition. -/
def IsSolvablyClosed : Prop :=
  ∀ E : IntermediateField S Lb, FiniteDimensional S E → IsGalois S E →
    (∀ σ τ : E ≃ₐ[S] E, σ * τ = τ * σ) → E = ⊥

variable {S Lb}

/-- In a solvable group, the commutator subgroup of a nontrivial group is proper. -/
lemma commutator_ne_top {G : Type*} [Group G] [IsSolvable G] [Nontrivial G] :
    commutator G ≠ ⊤ := by
  intro h
  have hall : ∀ n, derivedSeries G n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [derivedSeries_succ, ih, ← commutator_def, h]
  obtain ⟨n, hn⟩ := (isSolvable_def G).1 inferInstance
  rw [hall n] at hn
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hx' := Subgroup.mem_top x
  rw [hn] at hx'
  exact hx (Subgroup.mem_bot.1 hx')

variable [CharZero S] [IsAlgClosed Lb]

/-- **A solvably closed field contains the roots of its polynomials of degree `≤ 4`.** Proved: the
splitting field `E ⊆ Lb` is Galois with solvable group (`isSolvable_gal_of_natDegree_le_four`);
if `E ≠ S`, the fixed field of the commutator subgroup is a nontrivial abelian extension. -/
theorem mem_range_of_isRoot (hS : IsSolvablyClosed S Lb) {p : S[X]} (hp0 : p ≠ 0)
    (hp : p.natDegree ≤ 4) {x : Lb} (hx : (p.map (algebraMap S Lb)).IsRoot x) :
    x ∈ Set.range (algebraMap S Lb) := by
  classical
  have hsplit : (p.map (algebraMap S Lb)).Splits := IsAlgClosed.splits _
  let E : IntermediateField S Lb := IntermediateField.adjoin S (p.rootSet Lb)
  haveI : IsSplittingField S E p := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  haveI : FiniteDimensional S E := IsSplittingField.finiteDimensional E p
  haveI : Normal S E := Normal.of_isSplittingField p
  haveI : IsGalois S E := ⟨⟩
  haveI : IsSolvable (E ≃ₐ[S] E) := by
    haveI : IsSolvable (p.SplittingField ≃ₐ[S] p.SplittingField) :=
      isSolvable_gal_of_natDegree_le_four p hp
    exact solvable_of_solvable_injective
      (f := (AlgEquiv.autCongr (IsSplittingField.algEquiv E p)).toMonoidHom) (MulEquiv.injective _)
  have hEbot : E = ⊥ := by
    by_contra hE
    haveI : Nontrivial (E ≃ₐ[S] E) := by
      rw [← Finite.one_lt_card_iff_nontrivial, IsGalois.card_aut_eq_finrank]
      have h1 : Module.finrank S E ≠ 1 := fun h => hE (IntermediateField.finrank_eq_one_iff.1 h)
      have h0 : 0 < Module.finrank S E := Module.finrank_pos
      omega
    let H : Subgroup (E ≃ₐ[S] E) := commutator (E ≃ₐ[S] E)
    have hH : H ≠ ⊤ := commutator_ne_top
    let F' : IntermediateField S E := IntermediateField.fixedField H
    haveI : IsGalois S F' := IsGalois.of_fixedField_normal_subgroup H
    let e := IsGalois.normalAutEquivQuotient H
    have hcomm : ∀ σ τ : F' ≃ₐ[S] F', σ * τ = τ * σ := by
      intro σ τ
      obtain ⟨a, rfl⟩ := e.surjective σ
      obtain ⟨b, rfl⟩ := e.surjective τ
      rw [← map_mul, ← map_mul]
      congr 1
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have := Subgroup.commutator_mem_commutator (Subgroup.mem_top h⁻¹) (Subgroup.mem_top g⁻¹)
      have e1 : (g * h)⁻¹ * (h * g) = ⁅h⁻¹, g⁻¹⁆ := by
        rw [commutatorElement_def]; group
      rw [e1]
      exact this
    have hF' : F' ≠ ⊥ := by
      intro h
      apply hH
      rw [← IntermediateField.fixingSubgroup_fixedField H]
      change F'.fixingSubgroup = ⊤
      rw [h, IntermediateField.fixingSubgroup_bot]
    let ψ := IntermediateField.liftAlgEquiv F'
    haveI : FiniteDimensional S (IntermediateField.lift F') :=
      LinearEquiv.finiteDimensional ψ.toLinearEquiv
    haveI : IsGalois S (IntermediateField.lift F') := IsGalois.of_algEquiv ψ
    have hcomm' : ∀ σ τ : IntermediateField.lift F' ≃ₐ[S] IntermediateField.lift F',
        σ * τ = τ * σ := by
      intro σ τ
      apply (AlgEquiv.autCongr ψ).symm.injective
      rw [map_mul, map_mul, hcomm]
    have hbot := hS _ inferInstance inferInstance hcomm'
    apply hF'
    rw [← IntermediateField.finrank_eq_one_iff, ψ.toLinearEquiv.finrank_eq,
      IntermediateField.finrank_eq_one_iff]
    exact hbot
  have hxE : x ∈ E := IntermediateField.subset_adjoin _ _
    (by rw [mem_rootSet]; exact ⟨hp0, by rwa [aeval_def, ← eval_map]⟩)
  rw [hEbot, IntermediateField.mem_bot] at hxE
  exact hxE

/-- **IUT I, Rem. 3.1.7 (ii), the case `L^□`** (generic): `ι : F₀ → Lb` (`Lb` algebraically closed
of characteristic `0`), `g ∈ F₀[x]` of degree `3` with coefficients algebraic over `ℚ`, and a
solvably closed subfield `S ⊆ Lb` containing `ι(F₀)`. Every `c ∈ S` is the value `f(b)` at a point
`b ∈ S`, not a root of `ι(g)`, of the image `f` of some `f₀ ∈ F₀(x)` which is κ-coric for `ι(g)`
and regular at `b`. Proved, as in the paper "from the existence of `f_sol` [together with the
well-known fact that the symmetric group on 4 letters is solvable]": `f₀ = f_sol` and `b` is a root
of the quartic `f_sol(x) = c`, which lies in `S` by `mem_range_of_isRoot`. -/
theorem exists_value_eq_solvablyClosed {F₀ Lb : Type*} [Field F₀] [Field Lb] [IsAlgClosed Lb]
    [CharZero Lb] (ι : F₀ →+* Lb) (gL : F₀[X]) (hg3 : gL.natDegree = 3)
    (halg : ∀ n, IsAlgebraic ℚ (ι (gL.coeff n))) (S : Subfield Lb) (hι : ∀ x, ι x ∈ S)
    (hS : IsSolvablyClosed S Lb) {c : Lb} (hc : c ∈ S) :
    ∃ f₀ : RatFunc F₀, ∃ b ∈ S, IsKappaCoric (gL.map ι) (mapL ι f₀) ∧
      ¬ (gL.map ι).IsRoot b ∧ 0 ≤ ordAt b (mapL ι f₀) ∧ value b (mapL ι f₀) = c := by
  haveI : CharZero F₀ := RingHom.charZero ι
  set g := gL.map ι with hg
  have hk3 : g.natDegree = 3 := by rw [hg, natDegree_map_eq_of_injective ι.injective, hg3]
  obtain ⟨n, -, α, hα12, hκ, hpole, -⟩ :=
    exists_fsol_of_coeff_isAlgebraic hk3 (fun m => by rw [hg, coeff_map]; exact halg m)
  -- `f_sol` is defined over `F₀`
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : F₀, ι α₀ = α := by
    rcases hα12 with rfl | rfl
    · exact ⟨1, map_one ι⟩
    · exact ⟨2, map_ofNat ι 2⟩
  have hmap : mapL ι (fsol gL n α₀) = fsol g n α := by
    rw [map_fsol, hα₀, map_natCast]
  have hα0 : α ≠ 0 := by rcases hα12 with rfl | rfl <;> norm_num
  have hgn : g.eval (n : Lb) ≠ 0 := by
    intro h
    have := hκ.avoid_root _ h
    rw [hpole] at this
    norm_num at this
  have hnS : ((n : ℕ) : Lb) ∈ S := natCast_mem S n
  by_cases hc1 : c = 1
  · subst hc1
    refine ⟨1, n, hnS, ?_, hgn, ?_, ?_⟩
    · rw [map_one, ← RatFunc.C.map_one]
      exact IsKappaCoric.C_of_isOfFinOrder IsOfFinOrder.one
    · rw [map_one, ordAt_one]
    · rw [map_one, value_one]
  -- the quartic `N(x) - c (x - n)⁴` over `S`
  let ιS : F₀ →+* S := ι.codRestrict S hι
  let cS : S := ⟨c, hc⟩
  let αS : S := ⟨α, by rw [← hα₀]; exact hι α₀⟩
  let Q : S[X] := fsolNum (gL.map ιS) (n : S) αS - C cS * (X - C (n : S)) ^ 4
  have hQmap : Q.map (algebraMap S Lb) = fsolNum g n α - C c * (X - C (n : Lb)) ^ 4 := by
    have hcomp : (algebraMap S Lb).comp ιS = ι := RingHom.ext fun _ => rfl
    have hαS : algebraMap S Lb αS = α := rfl
    have hcS : algebraMap S Lb cS = c := rfl
    simp only [Q, fsolNum, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, map_C, map_X, Polynomial.map_map, map_natCast, hcomp, hαS, hcS,
      Polynomial.map_natCast, hg]
  have hQ4 : (Q.map (algebraMap S Lb)).coeff 4 = 1 - c := by
    rw [hQmap, coeff_sub, coeff_C_mul]
    have h1 : (fsolNum g (n : Lb) α).coeff 4 = 1 := by
      have := fsolNum_monic (g := g) (n : Lb) α hk3
      rw [Monic, leadingCoeff, fsolNum_natDegree (n : Lb) α hk3] at this
      exact this
    have h2 : ((X - C (n : Lb)) ^ 4 : Lb[X]).coeff 4 = 1 := by
      have := (monic_X_sub_C (n : Lb)).pow 4
      rw [Monic, leadingCoeff, natDegree_pow, natDegree_X_sub_C] at this
      exact this
    rw [h1, h2, mul_one]
  have hc1' : (1 : Lb) - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc1)
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero, coeff_zero] at hQ4; exact hc1' hQ4.symm
  have hQdeg : Q.natDegree ≤ 4 := by
    rw [← natDegree_map_eq_of_injective (algebraMap S Lb).injective, hQmap]
    refine (natDegree_sub_le _ _).trans (max_le (fsolNum_natDegree (n : Lb) α hk3).le ?_)
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow, natDegree_X_sub_C])
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (Q.map (algebraMap S Lb)) (by
    intro h
    have h0 : (Q.map (algebraMap S Lb)).natDegree = 0 := natDegree_eq_of_degree_eq_some h
    have h4 : (Q.map (algebraMap S Lb)).coeff 4 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [h0]; norm_num)
    rw [hQ4] at h4
    exact hc1' h4)
  have hbS : b ∈ S := by
    obtain ⟨y, rfl⟩ := mem_range_of_isRoot hS hQ0 hQdeg hb
    exact y.2
  rw [hQmap, IsRoot.def, eval_sub, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C,
    fsolNum_eval, sub_eq_zero] at hb
  have hbn : b ≠ (n : Lb) := by
    intro h; rw [h, sub_self, zero_pow (by norm_num), mul_zero, zero_add] at hb
    exact mul_ne_zero hα0 hgn hb
  have hbn4 : (b - n) ^ 4 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hbn)
  have hgb : g.eval b ≠ 0 := by
    intro h
    rw [h, mul_zero, add_zero] at hb
    apply hc1'
    have : (1 - c) * (b - n) ^ 4 = 0 := by linear_combination hb
    exact (mul_eq_zero.1 this).resolve_right hbn4
  refine ⟨fsol gL n α₀, b, hbS, ?_, hgb, ?_, ?_⟩
  · rw [hmap]; exact hκ
  · rw [hmap, ordAt_fsol_of_ne hk3 hbn]; positivity
  · rw [hmap, value_fsol hbn, hb, mul_div_assoc, div_self hbn4, mul_one]

end Iut.Multiradial.Kappa.Sol

namespace Iut.Multiradial.Kappa.Genuine

open Sol

variable (D : InitialThetaData.{0})

/-- **IUT I, Rem. 3.1.7 (ii), `L = F_mod`, the case `L^□`**: for every solvably closed subfield
`L^□ ⊆ F̄` containing `F_mod`, every `c ∈ L^□` is the value at a non-critical `L^□`-point of a
κ-coric function (an element of `MKappa D` defined over `F_mod`). Proved, no named hypothesis. -/
theorem exists_value_eq_sol (S : Subfield D.Fbar) (hι : ∀ x : Fmod D, algebraMap _ _ x ∈ S)
    (hS : IsSolvablyClosed S D.Fbar) {c : D.Fbar} (hc : c ∈ S) :
    ∃ f₀ : RatFunc (Fmod D), ∃ b ∈ S, mapL (algebraMap (Fmod D) D.Fbar) f₀ ∈ MKappa D ∧
      ¬ (gMod D).IsRoot b ∧ 0 ≤ ordAt b (mapL (algebraMap (Fmod D) D.Fbar) f₀) ∧
      value b (mapL (algebraMap (Fmod D) D.Fbar) f₀) = c :=
  exists_value_eq_solvablyClosed (algebraMap (Fmod D) D.Fbar) (gL D) (natDegree_gL D)
    (fun _ => Algebra.IsAlgebraic.isAlgebraic _) S hι hS hc

variable (v : NumberField.FinitePlace (Fmod D))

/-- **IUT I, Rem. 3.1.7 (ii), `L = (F_mod)_v`, the case `L^□`**: for every solvably closed subfield
`L^□ ⊆ \bar{(F_mod)_v}` containing `(F_mod)_v`, every `c ∈ L^□` is the value at a non-critical
`L^□`-point of an element of `M^κ_v = MKappaV D v` defined over `F_mod`. Proved, no named
hypothesis. -/
theorem exists_value_eq_solV (S : Subfield (FmodVbar D v))
    (hL : ∀ x : FmodV D v, algebraMap (FmodV D v) (FmodVbar D v) x ∈ S)
    (hS : IsSolvablyClosed S (FmodVbar D v)) {c : FmodVbar D v} (hc : c ∈ S) :
    ∃ f₀ : RatFunc (Fmod D), ∃ b ∈ S, mapL (ιV D v) f₀ ∈ MKappaV D v ∧
      ¬ (gModV D v).IsRoot b ∧ 0 ≤ ordAt b (mapL (ιV D v) f₀) ∧
      value b (mapL (ιV D v) f₀) = c :=
  exists_value_eq_solvablyClosed (ιV D v) (gL D) (natDegree_gL D)
    (fun n => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) ((gL D).coeff n)).algHom
      (ιV D v).toRatAlgHom) S (fun _ => hL _) hS hc

end Iut.Multiradial.Kappa.Genuine
