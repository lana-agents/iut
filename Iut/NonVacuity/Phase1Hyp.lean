/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.BlowUpHProj
import Iut.Multiradial.PrimeStrip.GoodModelHProj
import Iut.Multiradial.PrimeStrip.Phase1Switch
import Iut.Multiradial.Thm311
import Iut.NonVacuity.ThetaData

/-!
# Non-vacuity of `thm311` modulo `D`-independent inputs (WP-NV)

`thm311 : Phase1Hyp D → …` (`Multiradial/Thm311.lean`) is non-vacuous only if some `D` satisfies
`Phase1Hyp D`. This file proves `∃ D, Phase1Hyp D` (`exists_phase1Hyp`), in fact `Phase1Hyp D` for
**every** `D : InitialThetaData.{0}` (`phase1Hyp_of_published`), from hypotheses that do **not**
mention `D`. None of these hypotheses is proved here.

## Which conjuncts of `Phase1Hyp D` depend on `D`

`Phase1Hyp D = Phase1StripHyp D ∧ hEl ∧ hDGC ∧ CanLift27ArithNonCMAlgClosed`, and
`Phase1StripHyp D` is `∀ v, DeltaCharacteristic D v` and, at `v ∈ V^bad`, `PivAbsGaloisTFG D v ∧
PivRegularModel D v ∧ PivResolveIndet D v` together with four statements that do not mention `D`.

* Independent of `D` (passed through unchanged): `hDGC` (`∀ k, RelIsomDGC.Exists k`),
  `CanLift27ArithNonCMAlgClosed`, `SmoothCurvePi1TFG.{0}`, `SteinFactorisationAffine.{0}`,
  `BlowUp.ElimIndetBlowUp.{0}`. Also `BlowUp.PointBlowUpModel.{0}`, which since WP-RMV is
  obtained from the input `BlowUp.PointBlowUpHProj.{0}` (the same statement for H-projective
  `O`-schemes instead of tfg's `ModelCode`; **proved equivalent**, `PrimeStrip/BlowUpHProj.lean`).
* Dependent on `D`, each replaced by a `D`-independent statement of which it is an instance:
  * `hEl : IsVeryElastic (GalG (Fmod D) D.Fbar)` depends on `D` only through the number field
    `F_mod` and the algebraic closure `F̄`. Instance of `NFGaloisVeryElastic` (all number fields,
    all algebraic closures): [AbsTopI] Thm. 1.7 (iii), **published**, verbatim up to the
    formalisation of "very elastic" (`Elastic.IsVeryElastic`, [AbsTopI] Def. 1.1 (ii)).
  * `PivAbsGaloisTFG D v = AbsGaloisTFG (K_v)` depends on `D` only through the field `K_v`, the
    completion of the number field `K` at a finite place. Instance of `CompletionAbsGaloisTFG`
    (every completion of every number field at a finite place): Jannsen–Wingberg 1982 (`p ≠ 2`),
    Diekert 1984 (`p = 2`), **published** (for finite extensions of `ℚ_p`, which these fields
    are).
  * `PivRegularModel D v`, `PivResolveIndet D v` depend on `D` only through `K_v` and the model
    orbicurve `X̲_v = (E_v, ℓ, M, false)` (through the ring `R` of its Galois data `DGv D v`).
    Instances of `ModelRegularModel`, `ModelResolveIndet` (every completion `K_w` of every number
    field, every model curve `X` over `K_w` with `0 < ℓ`, `M ⊆ E[ℓ]`, `± = false`), up to the
    proved equivalences `regularModelExists_iff`, `resolveIndeterminacy_iff` (since WP-RMV they
    are stated for H-projective `O`-schemes, without tfg's `ModelCode`). These have
    the status of the `D`-dependent statements they replace: **assembled from published
    theorems, not verbatim** (Lipman, Lichtenbaum, Zariski; [Liu] Thm. 9.2.7; see
    `PivRegularModel`, `PivResolveIndet`), and now stated in a generality (all such `X`, not only
    the `X̲_v` at `V^bad`, i.e. also good reduction) that the sources cover. The identification
    of tfg's `ModelCode` with H-projective `O`-schemes is proved (WP-RMV); the identification of
    a good model with a regular proper model of the smooth compactification of `Spec B` is not
    formalised (`Plans/NonVacuity.md` §7.3).
  * `DeltaCharacteristic D v` (every `v ∈ V^non`) depends on `D` through `Π_v → G_v`. Proved here
    (by the existing `deltaCharacteristic_of_deltaCharacteristicEt`, MR13/MR2) from two
    `D`-independent statements about model curves over `K_w` (same class of `X` as above):
    `ModelAbsAnab138` ([AbsAnab] Lemma 1.3.8 with `X₁ = X₂`, for the profinite `π₁(X)` of the model
    curve: every automorphism of `π₁(X)` preserves `Δ_X = ker(π₁(X) → G_k)`; **published**, modulo
    the identification of the genuine `π₁` of the model with `π₁ᵉᵗ`, which the library does not
    formalise, as for `DeltaCharacteristic` itself), and, used only at `v ∈ V^bad`,
    `ModelTempAutExtends` (automorphisms of tfg's tempered `π₁^{tp}(X)` extend along
    `tempToEtale` to `π₁(X)`, for the model curves `X` as above whose `E` has split multiplicative
    reduction, i.e. carries a Tate structure (`Nonempty (TateStructure X.E)`); `X̲_v` at
    `v ∈ V^bad` does, by `D.localData.tateX`). It is "immediate" in the proof of [SemiAnbd]
    Thm. 6.6 once `π₁(X)` is the profinite completion of `π₁^{tp}(X)` ([André] Ch. III). tfg's
    tempered group is identified with André's (`Orbicurve.temperedEquivAndre`,
    `Anabelian/TemperedAndre.lean`); what is **not formalised** is that `tempToEtale` is the
    profinite-completion map, i.e. that `genuinePi1` is the profinite completion of
    `temperedPi1` compatibly with `tempToEtale`. **Not a verbatim published statement.** Since
    WP-NVW this input is replaced, in `Iut/NonVacuity/ModelTempProfCompletion.lean` (which
    imports this file, so the new versions `phase1Hyp_of_profCompletion` and `exists_phase1Hyp'`
    are there), by `ModelTempProfCompletion` ([AbsTopI] §4, [SemiAnbd] §6; WP-TAE derives
    `ModelTempAutExtends` from it). `ModelTempProfCompletion` is a verbatim published statement
    ([AbsTopI] §4) for André's `π₁^{tp}`, believed true; as formalised it is false iff tfg's
    `tempToEtale` is not the profinite-completion map (the model caveat: the compatibility of
    `temperedEquivAndre` with `tempToEtale` is not formalised, and "finite tempered coverings are
    finite étale" is not in tfg). This is the same risk as before, now isolated in a published
    statement; since it implies `ModelTempAutExtends`, it is not less likely to be false as
    formalised.

So the proof of `phase1Hyp_of_published` is pure instantiation plus the existing reduction of
`DeltaCharacteristic`; it uses nothing about `D` beyond `piToOnce_cond_Xv` (the conditions
`0 < ℓ`, `M ⊆ E[ℓ]`, `± = false` for `X̲_v`, proved, IUT I Def. 3.1 (d)) and the definitional
unfolding `K_v = completionAt K (sectFin v)`. It is **not** a proof of any of the paper
statements: each `D`-dependent conjunct is obtained **by instantiation** of the corresponding
`D`-independent hypothesis (by definition for `hEl`, `PivAbsGaloisTFG`; for `PivRegularModel`,
`PivResolveIndet` followed by the proved `ModelCode` bridges of WP-RMV).

## The remaining vacuity risk

`thm311` is non-vacuous if the twelve hypotheses of `exists_phase1Hyp` hold. Of these, published
verbatim (up to formalisation): `hDGC`, `NFGaloisVeryElastic`, `CompletionAbsGaloisTFG`,
`ElimIndetBlowUp` ((verify) on "agree"), `SteinFactorisationAffine`, `ModelAbsAnab138` (modulo the
`π₁` identification); published with an identification **(verify)**: `CanLift27ArithNonCMAlgClosed`
(Sijsling's table); not verbatim: `SmoothCurvePi1TFG`, `PointBlowUpHProj` (an assembly of five
verbatim Stacks statements), `ModelRegularModel`, `ModelResolveIndet`, `ModelTempAutExtends` (the
last is implied by `ModelTempProfCompletion`, published with a model caveat, see above; it is
possibly false as formalised only via that caveat).
-/

noncomputable section

namespace Iut.NonVacuity

open NumberField Iut.Anabelian Iut.HodgeTheater Iut.Multiradial Iut.Multiradial.PrimeStrip
  Belyi.Anabelian TemperedFundamentalGroups Iut.Frobenioid

/-! ### The `D`-independent statements -/

/-- **[AbsTopI] Theorem 1.7 (iii) (named published statement, `D`-independent)**: for every
number field `k` and every algebraic closure `Ω` of `k`, `G_k = Gal(Ω/k)` (Krull topology) is very
elastic. `references/abstop1.txt` l.714: "If k is an NF, then Gk is very elastic and slim." (only
the first half is stated). Not proved. `hEl` of `Phase1Hyp D` is its instance at `k = F_mod`,
`Ω = F̄` (`isVeryElastic_Fmod`). -/
def NFGaloisVeryElastic : Prop :=
  ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω],
    Elastic.IsVeryElastic (Ω ≃ₐ[k] Ω)

/-- **Jannsen–Wingberg, Diekert (named published statement, `D`-independent)**: the absolute
Galois group of the completion `K_w` of a number field `K` at a finite place `w` (a finite
extension of `ℚ_p`) is topologically finitely generated (`AbsGaloisTFG`; Jannsen–Wingberg,
*Die Struktur der absoluten Galoisgruppe p-adischer Zahlkörper*, Invent. Math. 70 (1982),
`p ≠ 2`; Diekert, J. reine angew. Math. 350 (1984), `p = 2`; numbering not checked). Not proved.
`PivAbsGaloisTFG D v` is its instance at `K = K`, `w = sectFin v` (by definition). -/
def CompletionAbsGaloisTFG : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlace K), AbsGaloisTFG (completionAt K w)

/-- **[AbsAnab] Lemma 1.3.8 for model curves (named statement, `D`-independent)**: for a model
curve `X = (E, ℓ, M, false)` over the completion `K_w` of a number field (`0 < ℓ`, `M ⊆ E[ℓ]`;
a hyperbolic curve over a finite extension of `ℚ_p`), every automorphism of the profinite
`π₁(X)` preserves `Δ_X = ker(π₁(X) → G_{K_w})` (`piConstX`). `references/absanab.txt` l.942–943:
"Lemma 1.3.8. (Group-Theoreticity of Arithmetic Quotients) The isomorphism αX is necessarily
compatible with the quotients Π(Xi)Ki ↠ GKi", applied with `X₁ = X₂`. Published, modulo the
identification of the genuine `π₁` of the model with `π₁ᵉᵗ` (not formalised; the same caveat as
`DeltaCharacteristic`). Not proved. `DeltaCharacteristicEt D v` is its instance at `X̲_v`. -/
def ModelAbsAnab138 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlace K) (X : Orbicurve (completionAt K w)),
    0 < X.level → X.M ≤ X.torsion → X.pm = false →
    ∀ (α : X.genuinePi1 ≃ₜ* X.genuinePi1) (g : X.genuinePi1),
      piConstX X (α g) = 1 ↔ piConstX X g = 1

/-- **Automorphisms of the tempered `π₁` extend to the profinite `π₁` (named statement,
`D`-independent; not verbatim published, possibly false as formalised only via the model
caveat, see `ModelTempProfCompletion`)**: `TempAutExtends X` for
every model curve `X` over the completion `K_w` of a number field (`0 < ℓ`, `M ⊆ E[ℓ]`,
`± = false`) whose `E` has split multiplicative reduction, i.e. carries a Tate structure
(`Nonempty (TateStructure X.E)`: `C • E = E_q` with `‖q‖ < 1`, so `j(E) ∉ O_{K_w}`). Mathematically
immediate once `π₁(X)` is the profinite completion of `π₁^{tp}(X)` ([André] Ch. III; used as "it
is immediate that every outer isomorphism Πtemp → Πtemp determines an outer isomorphism Π → Π" in
the proof of [SemiAnbd] Thm. 6.6, `references/semianbd.txt` l.3634–3636). tfg's tempered group is
identified with André's (`Orbicurve.temperedEquivAndre`, `Anabelian/TemperedAndre.lean`); it is
**not formalised** that `tempToEtale` is the profinite-completion map, i.e. that `genuinePi1` is
the profinite completion of `temperedPi1` compatibly with `tempToEtale`. Not proved. Used only at
`v ∈ V^bad`, where `X̲_v` carries the Tate structure `D.localData.tateX v hv`. -/
def ModelTempAutExtends : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlace K) (X : Orbicurve (completionAt K w)),
    0 < X.level → X.M ≤ X.torsion → X.pm = false → Nonempty (TateStructure X.E) →
      TempAutExtends X

/-- **Good models (named statement, `D`-independent; assembled from published theorems, not
verbatim)**: `RegularModelExistsH` (the form of `RegularModelExists` without tfg's `ModelCode`:
good models are H-projective `O`-schemes, WP-RMV, `PrimeStrip/GoodModelHProj.lean`) over
`O_{K_w}` for the ring of the Galois data of every model curve `X` over the completion `K_w` of a
number field (`0 < ℓ`, `M ⊆ E[ℓ]`, `± = false`). Proved equivalent to the statement of
`PivRegularModel` for all such `X` (`regularModelExists_iff`). Sources: [Stacks, Tag 0C2W]
(Proposition 55.8.6, existence of a minimal (in particular regular, proper) model of a smooth
projective curve), [Stacks, Tag 0C5P] (Lemma 54.16.11, projectivity) and Zariski's connectedness
theorem; the dimension clause is implied by the other conditions (the dimension formula
[Stacks, Tag 02JU]; `Plans/NonVacuity.md` §7.3). The identification of a good model with a
regular proper model of the smooth compactification of `Spec B` is **not formalised**. Not
proved. `PivRegularModel D v` follows from its instance at `X̲_v` (`pivRegularModel_of`). -/
def ModelRegularModel : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlace K) (X : Orbicurve (completionAt K w)),
    0 < X.level → X.M ≤ X.torsion → X.pm = false →
    RegularModelExistsH (canonicalValuationSubring (completionAt K w))
      (Genuine.galoisData X.E X.level X.M false).R

/-- **Resolution of indeterminacy (named statement, `D`-independent; assembled from published
theorems, not verbatim)**: `ResolveIndeterminacyH` (the form of `ResolveIndeterminacy` without
tfg's `ModelCode`, WP-RMV, `PrimeStrip/GoodModelHProj.lean`) over `O_{K_w}` for the ring of the
Galois data of every model curve `X` over the completion `K_w` of a number field (`0 < ℓ`,
`M ⊆ E[ℓ]`, `± = false`). Proved equivalent to the statement of `PivResolveIndet` for all such `X`
(`resolveIndeterminacy_iff`). Sources ([Liu] Cor. 4.1.17, Thm. 9.2.7, Thm. 8.1.19, numbering not
checked; or [Stacks, Tags 0C5H, 0AGR] with the blow-up statements) in `Plans/NonVacuity.md` §7.3.
Not proved. `PivResolveIndet D v` follows from its instance at `X̲_v`
(`pivResolveIndet_of`). -/
def ModelResolveIndet : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlace K) (X : Orbicurve (completionAt K w)),
    0 < X.level → X.M ≤ X.torsion → X.pm = false →
    ResolveIndeterminacyH (canonicalValuationSubring (completionAt K w))
      (Genuine.galoisData X.E X.level X.M false).R

/-! ### Instantiation at `D` -/

variable (D : InitialThetaData.{0})

/-- `hEl` for `D` from `NFGaloisVeryElastic` (instantiation at `F_mod`, `F̄`; by definition). -/
theorem isVeryElastic_Fmod (h : NFGaloisVeryElastic) :
    Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar) :=
  h (Fmod D) D.Fbar

/-- `PivAbsGaloisTFG D v` from `CompletionAbsGaloisTFG` (instantiation; by definition). -/
theorem pivAbsGaloisTFG_of (h : CompletionAbsGaloisTFG) (v : Vnon D) : PivAbsGaloisTFG D v :=
  h D.Kt (D.V.sectFin v)

/-- `PivRegularModel D v` from `ModelRegularModel` (instantiation at `X̲_v`, with the proved
`piToOnce_cond_Xv`, and the proved equivalence `regularModelExists_iff`). -/
theorem pivRegularModel_of (h : ModelRegularModel) (v : Vnon D) : PivRegularModel D v :=
  let hc := piToOnce_cond_Xv D v
  regularModelExists_iff.2 (h D.Kt (D.V.sectFin v) (Xv D v) hc.1 hc.2.1 hc.2.2)

/-- `PivResolveIndet D v` from `ModelResolveIndet` (instantiation at `X̲_v`, with the proved
`piToOnce_cond_Xv`, and the proved equivalence `resolveIndeterminacy_iff`). -/
theorem pivResolveIndet_of (h : ModelResolveIndet) (v : Vnon D) : PivResolveIndet D v :=
  let hc := piToOnce_cond_Xv D v
  resolveIndeterminacy_iff.2 (h D.Kt (D.V.sectFin v) (Xv D v) hc.1 hc.2.1 hc.2.2)

/-- `DeltaCharacteristic D v` at every `v ∈ V^non` from `ModelAbsAnab138` and
`ModelTempAutExtends` (the latter used only at `v ∈ V^bad`, with the Tate structure
`D.localData.tateX v hv` of `X̲_v`): instantiation at `X̲_v` and the existing reduction
`deltaCharacteristic_of_deltaCharacteristicEt` (`PrimeStrip/Phase1Switch.lean`). -/
theorem deltaCharacteristic_of (hΔ : ModelAbsAnab138) (hT : ModelTempAutExtends) (v : Vnon D) :
    DeltaCharacteristic D v :=
  let hc := piToOnce_cond_Xv D v
  deltaCharacteristic_of_deltaCharacteristicEt D v
    (fun hv => hT D.Kt (D.V.sectFin v) (Xv D v) hc.1 hc.2.1 hc.2.2
      ⟨D.localData.tateX v hv⟩)
    (hΔ D.Kt (D.V.sectFin v) (Xv D v) hc.1 hc.2.1 hc.2.2)

/-- **`Phase1StripHyp D` for every `D` from `D`-independent statements** (instantiation; see the
module docstring for the status of each hypothesis). -/
theorem phase1StripHyp_of_published (hΔ : ModelAbsAnab138) (hT : ModelTempAutExtends)
    (hG : CompletionAbsGaloisTFG) (hR : ModelRegularModel) (hI : ModelResolveIndet)
    (hC : SmoothCurvePi1TFG.{0}) (hS : SteinFactorisationAffine.{0})
    (hEI : BlowUp.ElimIndetBlowUp.{0}) (hBU : BlowUp.PointBlowUpHProj.{0}) :
    Phase1StripHyp D :=
  ⟨deltaCharacteristic_of D hΔ hT, fun v _ =>
    ⟨⟨pivAbsGaloisTFG_of D hG v, pivRegularModel_of D hR v, pivResolveIndet_of D hI v⟩,
      hC, hS, hEI, BlowUp.pointBlowUpModel_of_hProj hBU⟩⟩

/-- **`Phase1Hyp D` for every `D : InitialThetaData.{0}` from `D`-independent statements**
(instantiation; none of the twelve hypotheses is proved; status of each in the module docstring).
-/
theorem phase1Hyp_of_published (hΔ : ModelAbsAnab138) (hT : ModelTempAutExtends)
    (hG : CompletionAbsGaloisTFG) (hR : ModelRegularModel) (hI : ModelResolveIndet)
    (hC : SmoothCurvePi1TFG.{0}) (hS : SteinFactorisationAffine.{0})
    (hEI : BlowUp.ElimIndetBlowUp.{0}) (hBU : BlowUp.PointBlowUpHProj.{0})
    (hEl : NFGaloisVeryElastic) (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hCL : CanLift27ArithNonCMAlgClosed) : Phase1Hyp D :=
  ⟨phase1StripHyp_of_published D hΔ hT hG hR hI hC hS hEI hBU, isVeryElastic_Fmod D hEl, hDGC,
    hCL⟩

/-- **Non-vacuity of `thm311` modulo `D`-independent statements** (WP-NV): `∃ D, Phase1Hyp D`,
with `D` from `exists_initialThetaData` (`λ = 3`, `j = 21952/9`, a large prime `ℓ`; proved).
Conditional on the twelve `D`-independent hypotheses, none proved (module docstring). -/
theorem exists_phase1Hyp (hΔ : ModelAbsAnab138) (hT : ModelTempAutExtends)
    (hG : CompletionAbsGaloisTFG) (hR : ModelRegularModel) (hI : ModelResolveIndet)
    (hC : SmoothCurvePi1TFG.{0}) (hS : SteinFactorisationAffine.{0})
    (hEI : BlowUp.ElimIndetBlowUp.{0}) (hBU : BlowUp.PointBlowUpHProj.{0})
    (hEl : NFGaloisVeryElastic) (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hCL : CanLift27ArithNonCMAlgClosed) : ∃ D : InitialThetaData.{0}, Phase1Hyp D :=
  let ⟨D, _⟩ := exists_initialThetaData
  ⟨D, phase1Hyp_of_published D hΔ hT hG hR hI hC hS hEI hBU hEl hDGC hCL⟩

end Iut.NonVacuity

end

skip_premise_index
