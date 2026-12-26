/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.Genuine

/-!
# Localization of κ- and ∞κ-coric functions (IUT II, Cor. 4.8 (iii)) (WP-KAPPA)

**Paper.** IUT II, Corollary 4.8 (iii) (`references/iut2.txt` l.9190–9205): "there is a
functorial algorithm in the NF-bridge [...] for constructing mutually [1-]compatible collections
of "localization" functors/poly-morphisms [up to isomorphism] [...]
`{π₁^{κ-sol}(†D^⊛) ↷ †M^⊛_{∞κ}}_j → (†M^{∞κ}_{v_j} ⊆ †M^{∞κ×}_{v_j})_{v ∈ V}` as in the
discussion of [IUTchI], Example 5.4, (iv), (vi)". IUT III, Thm 3.11 (iii)(d) (`references/iut3.txt`
l.9268–9282) refers to these data.

At the level of rational functions, the localization at `v` is the base change along an
embedding `ι : F̄ ↪ \bar{(F_mod)_v}` over `F_mod`. It is a *poly*-morphism because `ι` is
determined only up to `Gal(F̄/F_mod)`.

## Results (all **proved**; no named hypothesis)

* `IsKappaCoric.map` (generic): for an injective `ι : k → k'` of algebraically closed fields of
  characteristic `0`, base change along `ι` sends κ-coric functions for `g` to κ-coric functions
  for `ι(g)`. The orders are transported (`ordAt_map`, `ordInf_map`), there are no new zeroes or
  poles (`ordAt_map_of_not_mem_range`, since `k` is algebraically closed), and values commute with
  `ι` (`value_map`).
* `IsInfKappaCoric.map` (generic): every field homomorphism `Φ : M → M'` extending the base change
  `k(x) → k'(x)` (e.g. an extension to the algebraic closures) sends ∞κ-coric elements to
  ∞κ-coric elements.
* **`Genuine.mapKappa_mem`**: for every `F_mod`-embedding `ι : F̄ → \bar{(F_mod)_v}`, base change
  maps `MKappa D` into `MKappaV D v` (the κ-part of the localization poly-morphism), and such
  embeddings exist (`Genuine.nonempty_locEmb`).

**Not done.** The compatibility of the localization with the Kummer isomorphisms (IUT II,
Cor. 4.8 (iii), "compatible, relative to the various [Kummer/"Kummer-theoretic"] isomorphisms of
(i), (ii)") needs the group-theoretic side (not constructed); its field-side form (Kummer maps of
`F̄(x)` and `\bar{(F_mod)_v}(x)`) is `Kappa/KummerLocGenuine.lean` (WP-KAPPA2). The labelled
copies (`j`) and the `F^⋇_l`-symmetry are not formalised.
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Kappa

variable {k k' : Type*} [Field k] [Field k'] (ι : k →+* k')

/-- `k[X] → k'[X]` preserves non-zero-divisors. -/
theorem le_comap_mapRingHom' :
    nonZeroDivisors k[X] ≤ (nonZeroDivisors k'[X]).comap (Polynomial.mapRingHom ι) := by
  intro p hp
  exact mem_nonZeroDivisors_of_ne_zero (Polynomial.map_ne_zero (nonZeroDivisors.ne_zero hp))

/-- **Base change `k(x) → k'(x)` along `ι`** (Mathlib's `RatFunc.map`). -/
abbrev mapRat : RatFunc k →* RatFunc k' :=
  RatFunc.map (Polynomial.mapRingHom ι) (le_comap_mapRingHom' ι)

lemma mapRat_div (p q : k[X]) :
    mapRat ι (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) =
      algebraMap k'[X] (RatFunc k') (p.map ι) / algebraMap k'[X] (RatFunc k') (q.map ι) := by
  rw [mapRat, RatFunc.map_apply_div]
  rfl

lemma mapRat_eq (f : RatFunc k) :
    mapRat ι f = algebraMap k'[X] (RatFunc k') (f.num.map ι) /
      algebraMap k'[X] (RatFunc k') (f.denom.map ι) := by
  conv_lhs => rw [eq_num_div_denom f]
  exact mapRat_div ι _ _

lemma mapRat_ne_zero {f : RatFunc k} (hf : f ≠ 0) : mapRat ι f ≠ 0 := by
  rw [mapRat_eq]
  exact div_ne_zero (algebraMap_ne_zero (Polynomial.map_ne_zero (RatFunc.num_ne_zero hf)))
    (algebraMap_ne_zero (Polynomial.map_ne_zero f.denom_ne_zero))

/-- **The orders are transported**: `ord_{ι b}(ι f) = ord_b f`. -/
theorem ordAt_map {f : RatFunc k} (hf : f ≠ 0) (b : k) :
    ordAt (ι b) (mapRat ι f) = ordAt b f := by
  rw [mapRat_eq, ordAt_div _ (Polynomial.map_ne_zero (RatFunc.num_ne_zero hf))
    (Polynomial.map_ne_zero f.denom_ne_zero), ← eq_rootMultiplicity_map ι.injective,
    ← eq_rootMultiplicity_map ι.injective]
  rfl

/-- Over an algebraically closed `k`, a polynomial base-changed along `ι` has no roots outside
`ι(k)`. -/
theorem eval_map_ne_zero_of_not_mem_range [IsAlgClosed k] {p : k[X]} (hp : p ≠ 0) {c : k'}
    (hc : c ∉ Set.range ι) : (p.map ι).eval c ≠ 0 := by
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have e := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [← e, Polynomial.map_mul, map_C, Polynomial.map_multiset_prod, Multiset.map_map, eval_mul,
    eval_C, eval_multiset_prod, Multiset.map_map]
  refine mul_ne_zero ((_root_.map_ne_zero ι).2 (leadingCoeff_ne_zero.2 hp)) ?_
  apply Multiset.prod_ne_zero
  simp only [Multiset.mem_map, Function.comp_apply, Polynomial.map_sub, map_X, map_C, eval_sub,
    eval_X, eval_C, not_exists, not_and]
  intro b _ h
  exact hc ⟨b, (sub_eq_zero.1 h).symm⟩

/-- **No new zeroes or poles**: `ord_c(ι f) = 0` for `c ∉ ι(k)` (`k` algebraically closed). -/
theorem ordAt_map_of_not_mem_range [IsAlgClosed k] {f : RatFunc k} (hf : f ≠ 0) {c : k'}
    (hc : c ∉ Set.range ι) : ordAt c (mapRat ι f) = 0 := by
  rw [mapRat_eq, ordAt_div _ (Polynomial.map_ne_zero (RatFunc.num_ne_zero hf))
    (Polynomial.map_ne_zero f.denom_ne_zero),
    rootMultiplicity_eq_zero (eval_map_ne_zero_of_not_mem_range ι (RatFunc.num_ne_zero hf) hc),
    rootMultiplicity_eq_zero (eval_map_ne_zero_of_not_mem_range ι f.denom_ne_zero hc)]
  rfl

/-- The order at `∞` is transported. -/
theorem ordInf_map {f : RatFunc k} (hf : f ≠ 0) : ordInf (mapRat ι f) = ordInf f := by
  have hn := RatFunc.num_ne_zero hf
  have hd := f.denom_ne_zero
  have key : ∀ (p q : k[X]), p ≠ 0 → q ≠ 0 →
      ordInf (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) =
        (q.natDegree : ℤ) - p.natDegree := by
    intro p q hp hq
    unfold ordInf
    rw [div_eq_mul_inv, RatFunc.intDegree_mul (algebraMap_ne_zero hp)
      (inv_ne_zero (algebraMap_ne_zero hq)), RatFunc.intDegree_inv,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    ring
  have key' : ∀ (p q : k'[X]), p ≠ 0 → q ≠ 0 →
      ordInf (algebraMap k'[X] (RatFunc k') p / algebraMap k'[X] (RatFunc k') q) =
        (q.natDegree : ℤ) - p.natDegree := by
    intro p q hp hq
    unfold ordInf
    rw [div_eq_mul_inv, RatFunc.intDegree_mul (algebraMap_ne_zero hp)
      (inv_ne_zero (algebraMap_ne_zero hq)), RatFunc.intDegree_inv,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    ring
  rw [mapRat_eq, key' _ _ (Polynomial.map_ne_zero hn) (Polynomial.map_ne_zero hd),
    natDegree_map, natDegree_map]
  conv_rhs => rw [eq_num_div_denom f]
  rw [key _ _ hn hd]

/-- **Values commute with `ι`** at points without a pole. -/
theorem value_map {f : RatFunc k} {b : k} (hf : f ≠ 0) (hb : 0 ≤ ordAt b f) :
    value (ι b) (mapRat ι f) = ι (value b f) := by
  have hd := denom_eval_ne_zero hf hb
  rw [mapRat_eq, value_div _ (by rw [eval_map, eval₂_at_apply]; exact (_root_.map_ne_zero ι).2 hd),
    eval_map, eval₂_at_apply, eval_map, eval₂_at_apply, value_def, map_div₀]

/-- The orders at the points of `ℙ¹`, transported along `Option.map ι`. -/
theorem ord_map {f : RatFunc k} (hf : f ≠ 0) (P : Option k) :
    ord (P.map ι) (mapRat ι f) = ord P f := by
  cases P with
  | none => exact ordInf_map ι hf
  | some b => exact ordAt_map ι hf b

/-- **Base change of κ-coric functions (the κ-part of the localization of IUT II, Cor. 4.8
(iii))**: for `ι : k → k'` (`k`, `k'` algebraically closed of characteristic `0`), if `f` is
κ-coric for `g`, then `ι f` is κ-coric for `ι g`. Proved. -/
theorem IsKappaCoric.map [CharZero k] [CharZero k'] [IsAlgClosed k] [IsAlgClosed k'] {g : k[X]}
    (hg : g ≠ 0) {f : RatFunc k} (hf : IsKappaCoric g f) :
    IsKappaCoric (g.map ι) (mapRat ι f) := by
  have hF := mapRat_ne_zero ι hf.ne_zero
  -- every point with nonzero order is in the image
  have himg : ∀ c : k', ordAt c (mapRat ι f) ≠ 0 → ∃ b, ι b = c := by
    intro c hc
    by_contra h
    exact hc (ordAt_map_of_not_mem_range ι hf.ne_zero (by rintro ⟨b, hb⟩; exact h ⟨b, hb⟩))
  -- the roots of `ι g` are the images of the roots of `g`
  have hroot : ∀ e' : k', (g.map ι).IsRoot e' → ∃ e, g.IsRoot e ∧ ι e = e' := by
    intro e' he'
    by_cases hmem : e' ∈ Set.range ι
    · obtain ⟨e, rfl⟩ := hmem
      refine ⟨e, ?_, rfl⟩
      rw [IsRoot.def, eval_map, eval₂_at_apply] at he'
      exact (_root_.map_eq_zero ι).1 he'
    · exact absurd he' (eval_map_ne_zero_of_not_mem_range ι hg hmem)
  refine
    { ne_zero := hF
      poles := fun hc => ?_
      algebraic := fun c hc => ?_
      avoid_inf := by rw [ordInf_map ι hf.ne_zero]; exact hf.avoid_inf
      avoid_root := fun e' he' => ?_
      root_of_unity := fun e' he' => ?_ }
  · -- `f` is not a scalar, else `ι f` would have no zeroes or poles
    have hfc : f ∉ Set.range RatFunc.C := by
      intro hfc
      apply hc
      apply mem_range_C_of_ordAt_eq_zero hF
      intro c
      by_contra hne
      obtain ⟨b, rfl⟩ := himg c hne
      rw [ordAt_map ι hf.ne_zero] at hne
      exact hne (by simpa using IsKappaCoric.ord_eq_zero_of_mem_range hf.ne_zero hfc (some b))
    obtain ⟨⟨P, hP, hu⟩, Q, R, hQR, hQ, hR⟩ := hf.poles hfc
    refine ⟨⟨P.map ι, by change ord (P.map ι) (mapRat ι f) < 0; rw [ord_map ι hf.ne_zero]; exact hP,
      fun P' hP' => ?_⟩, Q.map ι, R.map ι,
      fun h => hQR (Option.map_injective ι.injective h), by rw [ord_map ι hf.ne_zero]; exact hQ,
      by rw [ord_map ι hf.ne_zero]; exact hR⟩
    cases P' with
    | none =>
      have : ord none f < 0 := by rw [← ord_map ι hf.ne_zero]; simpa using hP'
      have e := hu none this
      subst e; rfl
    | some c =>
      obtain ⟨b, rfl⟩ := himg c (by simp only [ord_some] at hP'; omega)
      have : ord (some b) f < 0 := by rw [← ord_map ι hf.ne_zero]; simpa using hP'
      have e := hu (some b) this
      subst e; rfl
  · obtain ⟨b, rfl⟩ := himg c hc
    rw [ordAt_map ι hf.ne_zero] at hc
    exact (hf.algebraic b hc).algHom ι.toRatAlgHom
  · obtain ⟨e, he, rfl⟩ := hroot e' he'
    rw [ordAt_map ι hf.ne_zero]; exact hf.avoid_root e he
  · obtain ⟨e, he, rfl⟩ := hroot e' he'
    rw [value_map ι hf.ne_zero (hf.avoid_root e he).ge]
    exact ι.toMonoidHom.isOfFinOrder (hf.root_of_unity e he)

/-- **Base change of ∞κ-coric elements**: every field homomorphism `Φ : M → M'` extending the
base change `k(x) → k'(x)` maps ∞κ-coric elements to ∞κ-coric elements. Proved. -/
theorem IsInfKappaCoric.map [CharZero k] [CharZero k'] [IsAlgClosed k] [IsAlgClosed k']
    {g : k[X]} (hg : g ≠ 0) {M M' : Type*} [Field M] [Field M'] [Algebra (RatFunc k) M]
    [Algebra (RatFunc k') M'] (Φ : M →+* M')
    (hΦ : ∀ h : RatFunc k, Φ (algebraMap (RatFunc k) M h) =
      algebraMap (RatFunc k') M' (mapRat ι h)) {f : M} (hf : IsInfKappaCoric g f) :
    IsInfKappaCoric (g.map ι) (Φ f) := by
  obtain ⟨n, hn, h, hh, he⟩ := hf
  exact ⟨n, hn, mapRat ι h, hh.map ι hg, by rw [← hΦ, he, map_pow]⟩

namespace Genuine

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace (Fmod D))

/-- **The `F_mod`-embeddings `F̄ ↪ \bar{(F_mod)_v}`** (the indeterminacy of the localization at
`v`). -/
def LocEmb : Type :=
  {ι : D.Fbar →+* FmodVbar D v // ι.comp (algebraMap (Fmod D) D.Fbar) = ιV D v}

set_option synthInstance.maxHeartbeats 400000 in
-- the torsion-freeness instances go through the `IntermediateField` and `AlgebraicClosure` algebras
/-- **Such embeddings exist** (`IsAlgClosed.lift`; `F̄` is algebraic over `F_mod`). Proved. -/
theorem nonempty_locEmb : Nonempty (LocEmb D v) := by
  haveI : Algebra.IsAlgebraic (Fmod D) D.Fbar :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (Fmod D)
  let φ : D.Fbar →ₐ[Fmod D] FmodVbar D v := IsAlgClosed.lift
  refine ⟨⟨φ.toRingHom, ?_⟩⟩
  ext x
  change φ (algebraMap (Fmod D) D.Fbar x) = _
  rw [φ.commutes]
  rfl

/-- `ι(gMod) = gModV` for `ι ∈ LocEmb`. -/
lemma map_gMod (ι : LocEmb D v) : (gMod D).map ι.1 = gModV D v := by
  rw [gMod, Polynomial.map_map, ι.2, gModV]

/-- **The κ-part of the localization poly-morphism at `v` (IUT II, Cor. 4.8 (iii))**: for every
`F_mod`-embedding `ι : F̄ → \bar{(F_mod)_v}`, base change along `ι` maps `M^κ` into `M^κ_v`.
Proved. -/
theorem mapKappa_mem (ι : LocEmb D v) {f : RatFunc D.Fbar} (hf : f ∈ MKappa D) :
    mapRat ι.1 f ∈ MKappaV D v := by
  have hg : gMod D ≠ 0 := by
    intro h; have := natDegree_gMod D; rw [h, natDegree_zero] at this; omega
  have := IsKappaCoric.map ι.1 hg hf
  rwa [map_gMod] at this

end Genuine

end Iut.Multiradial.Kappa
