/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.Localize
import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# κ-solvable functions and `Gal(\bar{L}_C / L_C(κ-sol))` (IUT I, Rem. 3.1.7 (iii), (iv)) (WP-KAPPA2)

Generic part; the genuine instance is `Kappa/KappaSolGenuine.lean`.
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Kappa

namespace KSol

variable (L k : Type*) [Field L] [Field k] [Algebra L k]

/-- **The base change `L(x) → k(x)`** as an algebra structure (a local instance below). -/
@[reducible] def ratAlg : Algebra (RatFunc L) (RatFunc k) :=
  (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap L k))
    (le_comap_mapRingHom' (algebraMap L k))).toAlgebra

attribute [local instance] ratAlg

/-- **`\bar{L}_C`**: an algebraic closure of `k(x)` (for `k = \bar{L}`, also of `L_C = L(x)`). -/
abbrev Om : Type _ := AlgebraicClosure (RatFunc k)

/-- **`Gal(\bar{L}_C / L_C)`**, `L_C = L(x)`, with Mathlib's Krull topology. -/
abbrev GalLC : Type _ := Om k ≃ₐ[RatFunc L] Om k

variable {L k}

lemma ratAlg_apply (f : RatFunc L) :
    algebraMap (RatFunc L) (RatFunc k) f = mapRat (algebraMap L k) f := by
  change RatFunc.mapRingHom _ _ f = _
  rw [RatFunc.coe_mapRingHom_eq_coe_map]

lemma ratAlg_X : algebraMap (RatFunc L) (RatFunc k) RatFunc.X = RatFunc.X := by
  have e : (RatFunc.X : RatFunc L) =
      algebraMap L[X] (RatFunc L) X / algebraMap L[X] (RatFunc L) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  rw [ratAlg_apply, e, mapRat_div, Polynomial.map_X, Polynomial.map_one, map_one, div_one,
    RatFunc.algebraMap_X]

instance : IsScalarTower L (RatFunc L) (RatFunc k) := by
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  have e : algebraMap L (RatFunc L) c =
      algebraMap L[X] (RatFunc L) (C c) / algebraMap L[X] (RatFunc L) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  rw [ratAlg_apply, e, mapRat_div, Polynomial.map_C, Polynomial.map_one, map_one, div_one,
    RatFunc.algebraMap_C, IsScalarTower.algebraMap_apply L k (RatFunc k), RatFunc.algebraMap_eq_C]

/-! ### `Gal(\bar{L}_C / L_C)` acts on `k(x)` through its action on the coefficients -/

lemma mapRat_X {k' : Type*} [Field k'] (ι : k →+* k') : mapRat ι RatFunc.X = RatFunc.X := by
  have e : (RatFunc.X : RatFunc k) =
      algebraMap k[X] (RatFunc k) X / algebraMap k[X] (RatFunc k) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  rw [e, mapRat_div, Polynomial.map_X, Polynomial.map_one, map_one, div_one,
    RatFunc.algebraMap_X]

lemma mapRat_algebraMap_C {k' : Type*} [Field k'] (ι : k →+* k') (a : k) :
    mapRat ι (algebraMap k[X] (RatFunc k) (C a)) = algebraMap k'[X] (RatFunc k') (C (ι a)) := by
  have e : algebraMap k[X] (RatFunc k) (C a) =
      algebraMap k[X] (RatFunc k) (C a) / algebraMap k[X] (RatFunc k) 1 := by
    rw [map_one, div_one]
  rw [e, mapRat_div, Polynomial.map_C, Polynomial.map_one, map_one, div_one]

variable [CharZero L] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic L k]

instance : Normal L k := by
  haveI : IsAlgClosure L k := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.normal L k

/-- **The action of `σ ∈ Gal(\bar{L}_C / L_C)` on the coefficients**: `σ` maps `k = \bar{L}` (the
algebraic closure of `L` in `\bar{L}_C`) to itself; `coef σ ∈ Gal(k/L)` is the restriction
(Mathlib's `AlgEquiv.restrictNormal`). -/
def coef (σ : GalLC L k) : k ≃ₐ[L] k := (σ.restrictScalars L).restrictNormal k

lemma coef_commutes (σ : GalLC L k) (c : k) :
    algebraMap k (Om k) (coef σ c) = σ (algebraMap k (Om k) c) :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars L) k c

/-- **`σ` acts on `k(x) ⊆ \bar{L}_C` by acting on the coefficients**:
`σ(h) = (coef σ)_* h` for `h ∈ k(x)`. Proved (both sides are ring homomorphisms `k(x) → \bar{L}_C`
that agree on `k` and on `x`, and `σ` fixes `x ∈ L_C`). -/
theorem apply_algebraMap (σ : GalLC L k) (h : RatFunc k) :
    σ (algebraMap (RatFunc k) (Om k) h) =
      algebraMap (RatFunc k) (Om k) (mapRat (coef σ : k →+* k) h) := by
  let φ₁ : RatFunc k →+* Om k := (σ : Om k →+* Om k).comp (algebraMap (RatFunc k) (Om k))
  let φ₂ : RatFunc k →+* Om k := (algebraMap (RatFunc k) (Om k)).comp
    (RatFunc.mapRingHom (Polynomial.mapRingHom (coef σ : k →+* k))
      (le_comap_mapRingHom' (coef σ : k →+* k)))
  have key : φ₁ = φ₂ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
    apply Polynomial.ringHom_ext
    · intro a
      simp only [φ₁, φ₂, RingHom.comp_apply, RatFunc.coe_mapRingHom_eq_coe_map]
      rw [show (RatFunc.map (Polynomial.mapRingHom (coef σ : k →+* k)) _) =
        mapRat (coef σ : k →+* k) from rfl, mapRat_algebraMap_C, RatFunc.algebraMap_C,
        RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact (coef_commutes σ a).symm
    · simp only [φ₁, φ₂, RingHom.comp_apply, RatFunc.coe_mapRingHom_eq_coe_map]
      rw [show (RatFunc.map (Polynomial.mapRingHom (coef σ : k →+* k)) _) =
        mapRat (coef σ : k →+* k) from rfl, RatFunc.algebraMap_X, mapRat_X, ← ratAlg_X (L := L),
        ← IsScalarTower.algebraMap_apply]
      exact σ.commutes _
  have := congrArg (fun φ : RatFunc k →+* Om k => φ h) key
  simpa [φ₁, φ₂, RatFunc.coe_mapRingHom_eq_coe_map] using this

/-- **`Gal(\bar{L}_C / L_C)` preserves the ∞κ-coric elements** (for `g` defined over `L`): the
action `π₁ ↷ M^{∞κ}` underlying `π₁^{κ-sol} ↷ M^⊛_{∞κ}` of IUT I, Ex. 5.1 (v), Rem. 3.1.7 (iv).
Proved (from `IsInfKappaCoric.map`, `Kappa/Localize.lean`). -/
theorem isInfKappaCoric_apply {gL : L[X]} (hg : gL ≠ 0) (σ : GalLC L k) {f : Om k}
    (hf : IsInfKappaCoric (gL.map (algebraMap L k)) f) :
    IsInfKappaCoric (gL.map (algebraMap L k)) (σ f) := by
  have hg' : gL.map (algebraMap L k) ≠ 0 :=
    Polynomial.map_ne_zero hg
  have := IsInfKappaCoric.map (coef σ : k →+* k) hg' (σ : Om k →+* Om k)
    (fun h => apply_algebraMap σ h) hf
  have e : (gL.map (algebraMap L k)).map (coef σ : k →+* k) = gL.map (algebraMap L k) := by
    rw [Polynomial.map_map]
    congr 1
    ext c
    exact (coef σ).commutes c
  rwa [e] at this

/-! ### `\bar{L}_C` is an algebraic closure of `L_C = L(x)` -/

/-- **`k(x)` is algebraic over `L(x)`** (`k` algebraic over `L`). Proved: the algebraic elements
form a subfield containing `k` and `x`. -/
instance isAlgebraic_ratFunc : Algebra.IsAlgebraic (RatFunc L) (RatFunc k) := by
  rw [← algebraicClosure.eq_top_iff, eq_top_iff]
  intro f _
  have hC : ∀ a : k,
      algebraMap k[X] (RatFunc k) (C a) ∈ algebraicClosure (RatFunc L) (RatFunc k) := by
    intro a
    have e : algebraMap k[X] (RatFunc k) (C a) = algebraMap k (RatFunc k) a := by
      rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    rw [mem_algebraicClosure_iff, e]
    have ha : IsAlgebraic L (algebraMap k (RatFunc k) a) :=
      (Algebra.IsAlgebraic.isAlgebraic a).algHom (IsScalarTower.toAlgHom L k (RatFunc k))
    exact ha.tower_top (RatFunc L)
  have hX : algebraMap k[X] (RatFunc k) X ∈ algebraicClosure (RatFunc L) (RatFunc k) := by
    rw [RatFunc.algebraMap_X, ← ratAlg_X (L := L)]
    exact IntermediateField.algebraMap_mem _ _
  have hpoly : ∀ p : k[X],
      algebraMap k[X] (RatFunc k) p ∈ algebraicClosure (RatFunc L) (RatFunc k) := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => rw [map_add]; exact IntermediateField.add_mem _ hp hq
    | monomial n a _ =>
      rw [map_mul, map_pow]
      exact IntermediateField.mul_mem _ (hC a) (pow_mem hX _)
  rw [eq_num_div_denom f]
  exact IntermediateField.div_mem _ (hpoly _) (hpoly _)

instance isAlgebraic_Om : Algebra.IsAlgebraic (RatFunc L) (Om k) :=
  Algebra.IsAlgebraic.trans (RatFunc L) (RatFunc k) (Om k)

instance isAlgClosure_Om : IsAlgClosure (RatFunc L) (Om k) := ⟨inferInstance, inferInstance⟩

instance normal_Om : Normal (RatFunc L) (Om k) := IsAlgClosure.normal (RatFunc L) (Om k)

/-! ### κ-solvable elements and `L_C(κ-sol)` (IUT I, Rem. 3.1.7 (iii)) -/

variable (g : k[X]) (S : IntermediateField L k)

/-- **κ-solvable** (IUT I, Rem. 3.1.7 (iii)): "an `F_sol^×`-multiple of a ∞κ-coric element of
`\bar{L}_C`", with `S` in the role of `F_sol` (a definition). -/
def IsKSolvable (f : Om k) : Prop :=
  ∃ c : k, c ∈ S ∧ c ≠ 0 ∧ ∃ h : Om k, IsInfKappaCoric g h ∧ f = algebraMap k (Om k) c * h

/-- The set of κ-solvable elements. -/
def kSolSet : Set (Om k) := {f | IsKSolvable g S f}

variable (L) in
/-- **`L_C(κ-sol)`** (IUT I, Rem. 3.1.7 (iii)): "the subfield of `\bar{L}_C` generated by the
κ-solvable elements". It is taken **over `L_C`**, i.e. as the intermediate field of
`\bar{L}_C / L_C` they generate; the paper's exact sequence
`1 → Gal(\bar{L}_C/L_C(κ-sol)) → Gal(\bar{L}_C/L_C) → Gal(L_C(κ-sol)/L_C) → 1` (Rem. 3.1.7 (iv))
presupposes `L_C ⊆ L_C(κ-sol)`. -/
def LCksol : IntermediateField (RatFunc L) (Om k) :=
  IntermediateField.adjoin (RatFunc L) (kSolSet g S)

variable {g S}

/-- **`Gal(\bar{L}_C / L_C)` preserves the κ-solvable elements** (for `g` defined over `L` and `S`
normal over `L`, e.g. `F_sol`). Proved. -/
theorem isKSolvable_apply [Normal L S] {gL : L[X]} (hg : gL ≠ 0) (σ : GalLC L k) {f : Om k}
    (hf : IsKSolvable (gL.map (algebraMap L k)) S f) :
    IsKSolvable (gL.map (algebraMap L k)) S (σ f) := by
  obtain ⟨c, hcS, hc0, h, hh, rfl⟩ := hf
  have hcS' : coef σ c ∈ S :=
    (IntermediateField.normal_iff_forall_map_le'.1 inferInstance (coef σ)) ⟨c, hcS, rfl⟩
  refine ⟨coef σ c, hcS', (_root_.map_ne_zero _).2 hc0, σ h, isInfKappaCoric_apply hg σ hh, ?_⟩
  rw [map_mul, coef_commutes]

/-- **`σ(L_C(κ-sol)) = L_C(κ-sol)`** for every `σ ∈ Gal(\bar{L}_C / L_C)`. Proved. -/
theorem map_LCksol [Normal L S] {gL : L[X]} (hg : gL ≠ 0) (σ : GalLC L k) :
    (LCksol L (gL.map (algebraMap L k)) S).map (σ : Om k →ₐ[RatFunc L] Om k) =
      LCksol L (gL.map (algebraMap L k)) S := by
  rw [LCksol, IntermediateField.adjoin_map]
  congr 1
  ext f
  constructor
  · rintro ⟨f', hf', rfl⟩
    exact isKSolvable_apply hg σ hf'
  · intro hf
    refine ⟨σ.symm f, isKSolvable_apply hg σ.symm hf, ?_⟩
    change σ (σ.symm f) = f
    exact σ.apply_symm_apply f

/-- **`L_C(κ-sol)` is normal over `L_C`** (it is stable under `Gal(\bar{L}_C / L_C)`). Proved. -/
theorem normal_LCksol [Normal L S] {gL : L[X]} (hg : gL ≠ 0) :
    Normal (RatFunc L) (LCksol L (gL.map (algebraMap L k)) S) :=
  IntermediateField.normal_iff_forall_map_le'.2 fun σ => (map_LCksol hg σ).le

variable (L g S) in
/-- **`Π^{κ-sol} = Gal(\bar{L}_C / L_C(κ-sol))`** (IUT I, Rem. 3.1.7 (iv)), as a subgroup of
`Gal(\bar{L}_C / L_C)`. -/
abbrev PiKSol : Subgroup (GalLC L k) := (LCksol L g S).fixingSubgroup

/-- **The tautological exact sequence of IUT I, Rem. 3.1.7 (iv)**:
`1 → Gal(\bar{L}_C/L_C(κ-sol)) → Gal(\bar{L}_C/L_C) → Gal(L_C(κ-sol)/L_C) → 1`. The restriction
(Mathlib's `AlgEquiv.restrictNormalHom`) is surjective and its kernel is `Π^{κ-sol}`. Proved
(Mathlib's Galois theory, given `normal_LCksol`). -/
theorem exact_sequence [Normal L S] {gL : L[X]} (hg : gL ≠ 0) :
    letI := normal_LCksol (S := S) hg
    (AlgEquiv.restrictNormalHom (F := RatFunc L) (K₁ := Om k)
        (LCksol L (gL.map (algebraMap L k)) S)).ker = PiKSol L (gL.map (algebraMap L k)) S ∧
      Function.Surjective (AlgEquiv.restrictNormalHom (F := RatFunc L) (K₁ := Om k)
        (LCksol L (gL.map (algebraMap L k)) S)) := by
  letI := normal_LCksol (S := S) hg
  exact ⟨IntermediateField.restrictNormalHom_ker _, AlgEquiv.restrictNormalHom_surjective _⟩

/-- `Π^{κ-sol}` is normal in `Gal(\bar{L}_C / L_C)`. Proved. -/
instance piKSol_normal [Normal L S] {gL : L[X]} [Fact (gL ≠ 0)] :
    (PiKSol L (gL.map (algebraMap L k)) S).Normal := by
  letI := normal_LCksol (S := S) (Fact.out : gL ≠ 0)
  rw [← (exact_sequence (S := S) (Fact.out : gL ≠ 0)).1]
  exact MonoidHom.normal_ker _

end KSol

end Iut.Multiradial.Kappa
