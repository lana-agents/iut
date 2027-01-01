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

`Phase1Hyp.lean` cannot import this file (this file imports it), so the wiring (WP-NVW) is here:
`phase1Hyp_of_profCompletion` and `exists_phase1Hyp'` are `phase1Hyp_of_published` and
`exists_phase1Hyp` with `ModelTempProfCompletion` in place of `ModelTempAutExtends`. The old
theorems are kept. At `X̲_v` alone, the density half is already proved from `PivCountable`,
`PivGalSurj` (`MonoTheta.tempAutExtends_Xv`).
-/

namespace Iut.NonVacuity

open NumberField Iut.Anabelian Iut.HodgeTheater Iut.Multiradial Iut.Multiradial.PrimeStrip
  Belyi.Anabelian TemperedFundamentalGroups Iut.Frobenioid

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

/-- **`Phase1Hyp D` for every `D` from `D`-independent statements, with `ModelTempProfCompletion`**
(WP-NVW): `phase1Hyp_of_published` with `ModelTempAutExtends` replaced by
`ModelTempProfCompletion` ([AbsTopI] §4; model caveat). None of the twelve hypotheses is proved. -/
theorem phase1Hyp_of_profCompletion (D : InitialThetaData.{0}) (hΔ : ModelAbsAnab138)
    (hT : ModelTempProfCompletion)
    (hG : CompletionAbsGaloisTFG) (hR : ModelRegularModel) (hI : ModelResolveIndet)
    (hC : SmoothCurvePi1TFG.{0}) (hS : SteinFactorisationAffine.{0})
    (hEI : BlowUp.ElimIndetBlowUp.{0}) (hBU : BlowUp.PointBlowUpModel.{0})
    (hEl : NFGaloisVeryElastic) (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hCL : CanLift27ArithNonCMAlgClosed) : Phase1Hyp D :=
  phase1Hyp_of_published D hΔ (modelTempAutExtends_of_modelTempProfCompletion hT) hG hR hI hC hS
    hEI hBU hEl hDGC hCL

/-- **Non-vacuity of `thm311`, with `ModelTempProfCompletion`** (WP-NVW): `∃ D, Phase1Hyp D`
modulo twelve `D`-independent statements, none proved; `exists_phase1Hyp` with
`ModelTempAutExtends` replaced by `ModelTempProfCompletion`. -/
theorem exists_phase1Hyp' (hΔ : ModelAbsAnab138) (hT : ModelTempProfCompletion)
    (hG : CompletionAbsGaloisTFG) (hR : ModelRegularModel) (hI : ModelResolveIndet)
    (hC : SmoothCurvePi1TFG.{0}) (hS : SteinFactorisationAffine.{0})
    (hEI : BlowUp.ElimIndetBlowUp.{0}) (hBU : BlowUp.PointBlowUpModel.{0})
    (hEl : NFGaloisVeryElastic) (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hCL : CanLift27ArithNonCMAlgClosed) : ∃ D : InitialThetaData.{0}, Phase1Hyp D :=
  exists_phase1Hyp hΔ (modelTempAutExtends_of_modelTempProfCompletion hT) hG hR hI hC hS hEI hBU
    hEl hDGC hCL

end Iut.NonVacuity
