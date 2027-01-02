/-
Copyright (c) 2027 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.AdicCompletion
import Iut.Anabelian.AndreProfCompletion
import Iut.NonVacuity.ModelTempProfCompletion

/-!
# `ModelTempProfCompletion` from the statement for André's group (WP-TFI)

WP-TAE's `ModelTempProfCompletion` (both halves of [AbsTopI] §4, "the profinite completion of
`π₁^{tp}(X)` […] is naturally isomorphic to […] `π₁(X)`", `references/abstop1.txt`
l.3228–3241, for every model curve with split multiplicative reduction over a completion `K_w`
of a number field) was stated for tfg's tempered group and `tempToEtale`, with the model caveat
that the compatibility of `Orbicurve.temperedEquivAndre` with `tempToEtale` was not formalised.

* `ModelAndreProfCompletion` — **named statement** (debt line in `scripts/debts.txt`): the same
  two halves for André's group `X.andrePi1` and André's natural map `X.andreToEtale`; equivalent
  to `ModelTempProfCompletion` (`modelAndreProfCompletion_iff`). The map is proved to be
  restriction to finite étale coverings (`Orbicurve.isAndreComparison_andreToEtale`, unique:
  `Orbicurve.eq_andreToEtale_of_isAndreComparison`). Remaining model caveat: `andrePi1` is
  tfg's formalisation of André's group (semistable-model presentation, André III.2.1.5); its
  identification with the definition through Berkovich étale coverings is cited in tfg's
  Blueprint, not formalised. Not proved.
* **`modelTempProfCompletion_of_modelAndreProfCompletion`** (proved;
  `Orbicurve.denseRange_andreToEtale_iff`, `Orbicurve.tempFinIndexOpen_of_andre`). The hypotheses
  of Theorem A at `K_w` (characteristic `0`, complete DVR with perfect residue field of mixed
  characteristic) are `Iut.Anabelian.AdicCompletion`.
* **`modelAndreProfCompletion_iff`**: `ModelAndreProfCompletion ↔ ModelTempProfCompletion`
  (proved, transport along `Orbicurve.temperedEquivAndre`, since
  `andreToEtale := tempToEtale ∘ temperedEquivAndre⁻¹`). The swap changes no logical strength; it
  only rephrases the input for André's group. Any reduction of the "false as formalised" risk
  comes from the proved compatibility and applies equally to `ModelTempProfCompletion`.
* What holds by construction: `andreToEtale` being restriction to finite étale coverings follows
  from the definitions (tfg's `temperedToEtale` is `FibreAut.restrict` along `etaleToTemp`;
  `andreEquiv'` is restriction, `rfl`) plus naturality. The only non-definitional content is
  uniqueness (`eq_of_isAndreComparison`, via tfg's `andreInput`).
* `exists_phase1Hyp_andre`: WP-NVW's `exists_phase1Hyp'` with `ModelAndreProfCompletion` in
  place of `ModelTempProfCompletion` (proved, by the previous theorem). The other eleven
  hypotheses are unchanged.
-/

namespace Iut.NonVacuity

open NumberField Iut.Anabelian Iut.HodgeTheater Iut.Multiradial Iut.Multiradial.PrimeStrip
  Belyi.Anabelian TemperedFundamentalGroups Iut.Frobenioid

/-- **The comparison of André's tempered group is the profinite completion map (named
statement, `D`-independent)**: for every model curve `X` over the completion `K_w` of a number
field (`0 < ℓ`, `M ⊆ E[ℓ]`, `± = false`) with split multiplicative reduction, André's natural map
`X.andreToEtale` has dense range and `AndreFinIndexOpen` holds. [AbsTopI] §4,
`references/abstop1.txt` l.3228–3241 (both halves); **model caveat:** `X.andrePi1` is tfg's
formalisation of André's group. Not proved. **Equivalent** to `ModelTempProfCompletion`
(`modelAndreProfCompletion_iff`): a rephrasing with the same logical strength. -/
def ModelAndreProfCompletion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlace K) (X : Orbicurve (completionAt K w)),
    0 < X.level → X.M ≤ X.torsion → X.pm = false → Nonempty (TateStructure X.E) →
      DenseRange (X.andreToEtale (AdicCompletion.exists_prime_canonical _)) ∧
        X.AndreFinIndexOpen (AdicCompletion.exists_prime_canonical _)

/-- **`ModelTempProfCompletion` from `ModelAndreProfCompletion`** (proved: transport along
`Orbicurve.temperedEquivAndre`, whose compatibility with the comparison maps is
`Orbicurve.andreToEtale_apply`). -/
theorem modelTempProfCompletion_of_modelAndreProfCompletion (h : ModelAndreProfCompletion) :
    ModelTempProfCompletion := fun K _ _ w X h1 h2 h3 h4 =>
  ⟨(X.denseRange_andreToEtale_iff _).1 (h K w X h1 h2 h3 h4).1,
    X.tempFinIndexOpen_of_andre _ (h K w X h1 h2 h3 h4).2⟩

/-- **`ModelAndreProfCompletion` from `ModelTempProfCompletion`** (proved): the converse of
`modelTempProfCompletion_of_modelAndreProfCompletion`, by the same transport. -/
theorem modelAndreProfCompletion_of_modelTempProfCompletion (h : ModelTempProfCompletion) :
    ModelAndreProfCompletion := fun K _ _ w X h1 h2 h3 h4 =>
  ⟨(X.denseRange_andreToEtale_iff _).2 (h K w X h1 h2 h3 h4).1,
    X.andreFinIndexOpen_of_temp _ (h K w X h1 h2 h3 h4).2⟩

/-- **`ModelAndreProfCompletion ↔ ModelTempProfCompletion`** (proved). The two statements are the
same statement transported along `Orbicurve.temperedEquivAndre`, since
`X.andreToEtale = X.tempToEtale ∘ (X.temperedEquivAndre _)⁻¹` by definition. The swap changes no
logical strength. -/
theorem modelAndreProfCompletion_iff :
    ModelAndreProfCompletion ↔ ModelTempProfCompletion :=
  ⟨modelTempProfCompletion_of_modelAndreProfCompletion,
    modelAndreProfCompletion_of_modelTempProfCompletion⟩

/-- **`∃ D, Phase1Hyp D` from the statement for André's group** (proved): `exists_phase1Hyp'` with
`ModelAndreProfCompletion` in place of `ModelTempProfCompletion`. None of the twelve hypotheses is
proved. -/
theorem exists_phase1Hyp_andre (hΔ : ModelAbsAnab138) (hT : ModelAndreProfCompletion)
    (hG : CompletionAbsGaloisTFG) (hR : ModelRegularModel) (hI : ModelResolveIndet)
    (hC : SmoothCurvePi1TFG.{0}) (hS : SteinFactorisationAffine.{0})
    (hEI : BlowUp.ElimIndetBlowUp.{0}) (hBU : BlowUp.PointBlowUpHProj.{0})
    (hEl : NFGaloisVeryElastic) (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hCL : CanLift27ArithNonCMAlgClosed) : ∃ D : InitialThetaData.{0}, Phase1Hyp D :=
  exists_phase1Hyp' hΔ (modelTempProfCompletion_of_modelAndreProfCompletion hT) hG hR hI hC hS hEI
    hBU hEl hDGC hCL

end Iut.NonVacuity
