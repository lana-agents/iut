/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import ContinuousKummerTheory.ContH1.Basic

/-!
# The conjugation action on `H¹_cont(G, M)` is trivial (MR30 WP-C2)

Let `G` be a topological group acting continuously on a commutative topological group `M`. An
element `γ ∈ G` acts on the pair `G ↷ M` by the "inner automorphism of the pair"
`(g, m) ↦ (γ g γ⁻¹, γ • m)`, hence on the continuous first cohomology: on cocycles,
`(γ • c)(g) = γ • c(γ⁻¹ g γ)` (`ContH1.conjSMul`, via `ContH1.map`). This file:

* `ContH1.conjSMul γ : ContH1 G M →* ContH1 G M`, the action **`ContH1.conjAction`** of `G`
  on `ContH1 G M` and the instance `ContH1.conjActionOf` for subgroups `N ≤ G` (the action
  axioms are deduced from `conjSMul_eq`);
* **`ContH1.conjSMul_eq`**: this action is **trivial**. On cocycles,
  `γ • c(γ⁻¹ g γ) = c(g) · (g • c(γ) / c(γ))`, by the cocycle identity applied to
  `γ · (γ⁻¹ g γ) = g · γ`, so `γ • c` and `c` differ by the coboundary of `c(γ)`
  (Serre, *Galois Cohomology*, I.2.4, or [NSW] Prop. 1.6.3: inner automorphisms act
  trivially on cohomology);
* `ContH1.map_surjective_injective`: for a surjection `π : G ↠ Γ` and an action of `G` on `M`
  through `π`, pull-back `H¹(Γ, M) → H¹(G, M)` is injective (the inflation-restriction argument
  of `ContH1.inflation_injective`, for a surjection instead of a quotient map).

**Use in IUT** (`Global/KummerMod.lean`): IUT I, Example 5.1 (i), (v) constructs `M^⊛_mod(†D^⊚)`
from the pair `π₁(†D^⊛) ↷ μ_Ẑ` (Kummer classes in `H¹`), and an automorphism of `†D^⊚` acts on
`π₁(†D^⊛)` through an inner automorphism (every automorphism of `π₁(C̲_K)` is conjugation by an
element of its normaliser in `π₁(C_{F_mod})`, `Theater.exists_normCK_eq`). The triviality proved
here is the reason why such data are *coric*.
-/

open groupCohomology

namespace Iut.Multiradial.Global

namespace ContH1

open _root_.ContH1

set_option linter.unusedSectionVars false

section Conj

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup M]
  [TopologicalSpace M] [IsTopologicalGroup M] [MulDistribMulAction G M] [ContinuousConstSMul G M]

/-- `g ↦ γ⁻¹ g γ`, as a monoid homomorphism. -/
def conjInv (γ : G) : G →* G := (MulAut.conj γ⁻¹).toMonoidHom

@[simp] lemma conjInv_apply (γ g : G) : conjInv γ g = γ⁻¹ * g * γ := by
  simp [conjInv]

lemma continuous_conjInv (γ : G) : Continuous (conjInv γ) := by
  have : (conjInv γ : G → G) = fun g => γ⁻¹ * g * γ := funext (conjInv_apply γ)
  rw [this]
  fun_prop

/-- `m ↦ γ • m`, as a monoid homomorphism. -/
def smulHom (γ : G) : M →* M := (MulDistribMulAction.toMulAut G M γ).toMonoidHom

@[simp] lemma smulHom_apply (γ : G) (m : M) : smulHom γ m = γ • m := rfl

lemma continuous_smulHom (γ : G) : Continuous (smulHom (M := M) γ) :=
  continuous_const_smul γ

lemma smulHom_comp (γ g : G) (m : M) : smulHom γ (conjInv γ g • m) = g • smulHom γ m := by
  rw [conjInv_apply, smulHom_apply, smulHom_apply, ← mul_smul, ← mul_smul]
  congr 1
  group

/-- **The action of `γ ∈ G` on `H¹_cont(G, M)`** through the inner automorphism
`(g, m) ↦ (γ g γ⁻¹, γ • m)` of the pair: `(γ • c)(g) = γ • c(γ⁻¹ g γ)`. -/
def conjSMul (γ : G) : ContH1 G M →* ContH1 G M :=
  map (conjInv γ) (continuous_conjInv γ) (smulHom γ) (continuous_smulHom γ) (smulHom_comp γ)

lemma conjSMul_mk_apply (γ : G) (c : cocycles G M) (g : G) :
    (cocyclesMap (conjInv γ) (continuous_conjInv γ) (smulHom γ) (continuous_smulHom γ)
      (smulHom_comp γ) c : G → M) g = γ • c (γ⁻¹ * g * γ) := by
  rw [cocyclesMap_apply, conjInv_apply, smulHom_apply]

/-- **Inner automorphisms act trivially on `H¹`**: `γ • c(γ⁻¹ g γ) = c(g) · (g • c(γ) / c(γ))`,
so `γ • c` is cohomologous to `c` (the coboundary of `c(γ)`). -/
theorem conjSMul_eq (γ : G) (x : ContH1 G M) : conjSMul γ x = x := by
  induction x using ContH1.induction_on with
  | h c =>
    rw [conjSMul, map_mk, mk_eq_mk_iff]
    refine ⟨c γ, fun g => ?_⟩
    dsimp only
    rw [conjSMul_mk_apply]
    have hc := isMulCocycle₁ c
    -- `c (γ * (γ⁻¹ g γ)) = c (g * γ)`
    have h1 : (c : G → M) (γ * (γ⁻¹ * g * γ)) = γ • c (γ⁻¹ * g * γ) * c γ := hc _ _
    have h2 : (c : G → M) (g * γ) = g • c γ * c g := hc _ _
    have h3 : γ * (γ⁻¹ * g * γ) = g * γ := by group
    rw [h3, h2] at h1
    have h4 : γ • (c : G → M) (γ⁻¹ * g * γ) = g • c γ * c g / c γ := by
      rw [eq_div_iff_mul_eq']
      exact h1.symm
    rw [h4, mul_div_right_comm, mul_div_cancel_right]

/-- `1` acts trivially (a special case of `conjSMul_eq`). -/
lemma conjSMul_one (x : ContH1 G M) : conjSMul (1 : G) x = x := conjSMul_eq 1 x

lemma conjSMul_mul (γ δ : G) (x : ContH1 G M) :
    conjSMul (γ * δ) x = conjSMul γ (conjSMul δ x) := by
  rw [conjSMul_eq, conjSMul_eq, conjSMul_eq]

/-- **The conjugation action of `G` on `H¹_cont(G, M)`** (by inner automorphisms of the pair
`G ↷ M`). It is trivial (`conjSMul_eq`), but it is *defined* as the transport of cocycles. -/
abbrev conjAction : MulAction G (ContH1 G M) where
  smul γ x := conjSMul γ x
  one_smul := conjSMul_one
  mul_smul := conjSMul_mul

/-- The conjugation action of a subgroup `N ≤ G` on `H¹_cont(G, M)`. -/
instance conjActionOf (N : Subgroup G) : MulAction N (ContH1 G M) where
  smul γ x := conjSMul (γ : G) x
  one_smul := conjSMul_one
  mul_smul γ δ := conjSMul_mul (γ : G) (δ : G)

lemma conjActionOf_smul (N : Subgroup G) (γ : N) (x : ContH1 G M) :
    (conjActionOf N).smul γ x = conjSMul (γ : G) x := rfl

end Conj

section Pullback

variable {G Γ M : Type*} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ]
  [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M] [MulDistribMulAction Γ M]

/-- **Pull-back along a surjection is injective on `H¹`**: for `π : G ↠ Γ`, with `G` acting on
`M` through `π`, `H¹_cont(Γ, M) → H¹_cont(G, M)` is injective (inflation-restriction). -/
theorem map_injective_of_surjective [MulDistribMulAction G M] (π : G →* Γ) (hπ : Continuous π)
    (hsurj : Function.Surjective π) (hcomp : ∀ g (m : M), π g • m = g • m) :
    Function.Injective (map π hπ (MonoidHom.id M) continuous_id hcomp) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using ContH1.induction_on with
  | h c =>
    rw [map_mk, mk_eq_one_iff] at hx
    obtain ⟨m, hm⟩ := hx
    rw [mk_eq_one_iff]
    refine ⟨m, fun q => ?_⟩
    obtain ⟨g, rfl⟩ := hsurj q
    rw [hcomp]
    exact hm g

end Pullback

end ContH1

end Iut.Multiradial.Global
