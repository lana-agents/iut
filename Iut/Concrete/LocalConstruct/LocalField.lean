/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Concrete.LocalConstruct.LogShell

/-!
# The completions of a number field are non-archimedean local fields

For a number field `K` and a finite place `w`, the completion `K_w = completionAt K w` (Mathlib's
`adicCompletion`, a `Valued` field with values in `ℤᵐ⁰`) is a non-archimedean local field in the
sense of Mathlib's `IsNonarchimedeanLocalField`:

* `instValuativeRelCompletionAt`: the valuative relation of the `w`-adic valuation `Valued.v`;
* `instIsValuativeTopologyCompletionAt`: the topology of `K_w` is the valuation topology;
* `instIsNontrivialCompletionAt`: the valuation is nontrivial (a uniformizer of `w`);
* **`instIsNonarchimedeanLocalFieldCompletionAt`**, using that `K_w` is a proper space
  (`instProperSpaceCompletionAt`), hence locally compact.
-/

noncomputable section

namespace Iut

namespace LocalConstruct

universe u

open NumberField IsDedekindDomain ValuativeRel

variable {K : Type u} [Field K] [NumberField K] (w : FinitePlace K)

/-- The valuative relation on `K_w` induced by the `w`-adic valuation. -/
instance instValuativeRelCompletionAt : ValuativeRel (completionAt K w) :=
  .ofValuation (Valued.v : Valuation (completionAt K w) _)

instance instCompatibleCompletionAt :
    (Valued.v : Valuation (completionAt K w) _).Compatible :=
  .ofValuation _

/-- The topology of `K_w` is the topology of its valuation. -/
instance instIsValuativeTopologyCompletionAt : IsValuativeTopology (completionAt K w) where
  mem_nhds_iff {s x} := by
    simp only [Set.image_add_left, Set.preimage_setOf_eq, Valued.mem_nhds]
    let e := ValueGroupWithZero.orderMonoidIso (Valued.v : Valuation (completionAt K w) _)
    apply e.unitsCongr.symm.exists_congr fun a ↦ ?_
    simp [-OrderMonoidIso.val_unitsCongr_symm_apply, OrderMonoidIso.unitsCongr_symm_apply,
      e.lt_symm_apply, e, ← Valuation.restrict_def, sub_eq_neg_add]

/-- The valuation of `K_w` is nontrivial. -/
instance instIsNontrivialCompletionAt : ValuativeRel.IsNontrivial (completionAt K w) := by
  rw [isNontrivial_iff_isNontrivial (Valued.v : Valuation (completionAt K w) _)]
  obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer K
  refine ⟨(π : completionAt K w), ?_, ?_⟩ <;>
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ] <;> decide

/-- **The completion `K_w` of a number field at a finite place is a non-archimedean local
field.** -/
instance instIsNonarchimedeanLocalFieldCompletionAt :
    IsNonarchimedeanLocalField (completionAt K w) where

end LocalConstruct

end Iut

end
