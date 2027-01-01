/-
Copyright (c) 2027 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.TempProfCompletion
import Iut.Multiradial.MonoTheta.TempAutExtendsV
import Iut.NonVacuity.Phase1Hyp

/-!
# `ModelTempAutExtends` from the profinite-completion property (WP-TAE)

WP-NV's `D`-independent statement `ModelTempAutExtends` (PR #171:
`TempAutExtends X` for every model curve `X` over a completion `K_w` of a number field with
`0 < ℓ`, `M ⊆ E[ℓ]`, `± = false` and split multiplicative reduction) is proved here from the
uniform form of the published statement

> "the profinite completion of `π₁^{tp}(X)` […] is naturally isomorphic to the usual étale
> fundamental group `π₁(X)`"

([AbsTopI] §4, before Prop. 4.10, `references/abstop1.txt` l.3228–3241, for `X` a hyperbolic
orbicurve over an MLF; `K_w` is a finite extension of `ℚ_p` and `X` is `E` minus the non-empty
set `E[ℓ] + M`, a hyperbolic curve), in the form `IsProfiniteCompletionMap X.tempToEtale`:
density of `tempToEtale` (its surjectivity half) and `TempFinIndexOpen X` (its injectivity half;
continuity is proved).

* `ModelTempProfCompletion` — **named statement** (debt line in `scripts/debts.txt`), with the
  **model caveat** of `Orbicurve.TempFinIndexOpen`: published for André's `π₁^{tp}`; tfg's group is
  identified with tfg's André group (`Orbicurve.temperedEquivAndre`), the compatibility of that
  identification with `tempToEtale` is not formalised. Believed true; not proved.
* **`modelTempAutExtends_of_modelTempProfCompletion`** (proved, by
  `PrimeStrip.tempAutExtends_of_denseRange`).

This file does not change WP-NV's file; replacing the hypothesis `ModelTempAutExtends` of
`phase1Hyp_of_published` by `ModelTempProfCompletion` is left to the WP-NV wiring task. At `X̲_v`
alone, the density half is already proved from `PivCountable`, `PivGalSurj`
(`MonoTheta.tempAutExtends_Xv`).
-/

namespace Iut.NonVacuity

open NumberField Iut.Anabelian Iut.Multiradial Iut.Multiradial.PrimeStrip

/-- **The tempered-to-étale comparison is the profinite completion map (named statement,
`D`-independent)**: for every model curve `X` over the completion `K_w` of a number field
(`0 < ℓ`, `M ⊆ E[ℓ]`, `± = false`) with split multiplicative reduction, `X.tempToEtale` has dense
range and `TempFinIndexOpen X` holds. [AbsTopI] §4, `references/abstop1.txt` l.3228–3241 (both
halves of "the profinite completion of `π₁^{tp}(X)` […] is naturally isomorphic to […] `π₁(X)`");
**model caveat** as for `Orbicurve.TempFinIndexOpen` (stated for tfg's model). Not proved. -/
def ModelTempProfCompletion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlace K) (X : Orbicurve (completionAt K w)),
    0 < X.level → X.M ≤ X.torsion → X.pm = false → Nonempty (TateStructure X.E) →
      DenseRange X.tempToEtale ∧ X.TempFinIndexOpen

/-- **`ModelTempAutExtends` from `ModelTempProfCompletion`** (proved; automorphisms extend along a
profinite completion map, `IsProfiniteCompletionMap.exists_extend`). -/
theorem modelTempAutExtends_of_modelTempProfCompletion (h : ModelTempProfCompletion) :
    ModelTempAutExtends := fun K _ _ w X h1 h2 h3 h4 =>
  tempAutExtends_of_denseRange X (h K w X h1 h2 h3 h4).1 (h K w X h1 h2 h3 h4).2

end Iut.NonVacuity
