/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogLink.Prop12
import Iut.Multiradial.PrimeStrip.ArcRigid
import Iut.Multiradial.PrimeStrip.Kummer
import Iut.Multiradial.PrimeStrip.PiToGGood
import Iut.Multiradial.PrimeStrip.PivBadH3
import Iut.Multiradial.PrimeStrip.PivEtaleCountable
import Iut.Multiradial.PrimeStrip.PivLevelCofinalModels
import Iut.Multiradial.PrimeStrip.PivModelFibreTrans
import Iut.Multiradial.PrimeStrip.RlfClass
import Iut.Multiradial.PrimeStrip.SteinGaloisProof
import Iut.Multiradial.PrimeStrip.VdashGroupoid
import Iut.Multiradial.Spec

/-!
# The input of the multiradial algorithm of IUT III, Theorem 3.11 (MR30 Phase I)

The input side of `Iut/Multiradial/Main.lean`, split off so that the constructions of the raw
output (`LogShell/`, `MonoTheta/GaussSS.lean`, `Multiradial/Raw.lean`), which are functors on the
input groupoid, can be imported by `Main.lean`. All objects here are computed from
`D : InitialThetaData.{0}` alone (moved verbatim from `Main.lean`, WP-RAW; the imports are those
of the former `Main.lean`, so that the downstream files see the same declarations):

* `Input D`: the processions of `D⊢`-prime-strips (IUT I, Definition 4.10; Proposition 6.9 (ii));
* `coricProc D n`: the procession `Prc(n,∘D⊢_T)`;
* `etalePicture D n n'`: the étale-picture permutation symmetries (full poly-isomorphism);
* `Ind2 D`: the fixed (Ind2)-group `∏_{j ≤ ℓ*} ∏_{i ≤ j} ∏_{v ∈ V} Ism v` with the field-side
  `IsmV D v` at `V^non`. **The raw output of `Main.lean` does not use it**: a fixed group cannot act
  naturally on the genuine log-shells (`LogShell/Packet.lean`, module docstring); the raw output
  uses the input-dependent `LogShell.Ind2At P` instead. `Ind2 D` is kept as the paper's
  description of the group for the tautological input.

Caveat H5 (WP-ARC): the `D⊢`-strips only see `TM^⊢`-objects at `V^arc`, so the input groupoid
does not depend on the archimedean `D_v`. The `D`- and `F`-strips at `v ∈ V^arc` are modelled on
`E_{Λ_v}` (`PrimeStrip.lamV`), whose lattice has the invariants of `E_v` under the named
hypothesis `LatticeUniformization`; the comparison with the orbispace of `E_v` is not formalised
(`PrimeStrip/ArcLoc.lean`).
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory NumberField

open PrimeStrip

variable (D : InitialThetaData.{0})

/-! ### The input of the algorithm (genuine) -/

/-- `ℓ* = (ℓ - 1)/2` (IUT I, §4). The capsules of the processions have `1, …, ℓ* + 1 = ℓ^±`
components (labels `0, …, ℓ*`). -/
def lstar : ℕ := (D.ℓ - 1) / 2

/-- **The input groupoid of the multiradial algorithm** (IUT III, Theorem 3.11 (i)): the
`ℓ^±`-processions of `D⊢`-prime-strips (IUT I, Definition 4.10; Proposition 6.9 (ii)) and their
isomorphisms (`Procession.groupoid`). Genuine: the `D⊢`-strips are those of `PrimeStrip/Full.lean`
with the isomorphisms of `PrimeStrip.DVdashStrip.groupoid`, at `V^arc` the constituents are
`TM^⊢`-objects (caveat H5 does not enter). -/
abbrev Input : Type 1 := Procession (DVdashStrip D) (lstar D + 1)

/-- **The procession `Prc(n,∘D⊢_T)`** of the vertical line `n` of the log-theta-lattice (IUT III,
Theorem 3.11 (i); IUT I, Proposition 6.9 (ii)): every component is the tautological
`D⊢`-prime-strip `DVdashStrip.ofThetaData D` (`∘D⊢_t` for the label `t`). The `D⊢`-strips are
vertically and horizontally coric (IUT III, Theorem 1.5 (i), (ii)), so the procession is the same
for every `n`; the labels are the naked index sets of the capsules (Remark 3.11.2 (ii)). -/
def coricProc (_n : ℤ) : Input D :=
  ⟨fun _ _ => DVdashStrip.ofThetaData D⟩

/-- **The étale-picture permutation symmetries** `Prc(n,∘D⊢_T) ⥲ Prc(n',∘D⊢_T)` (IUT III,
Theorem 3.11 (i); IUT II, Corollary 4.11; IUT I, Corollary 6.10): the full poly-isomorphism. -/
def etalePicture (n n' : ℤ) : Set (coricProc D n ⟶ coricProc D n') :=
  Set.univ

/-! ### The (Ind2)-group (genuine) -/

/-- All places `V = V^non ⊔ V^arc` of `F_mod`. -/
abbrev Vall : Type := Vnon D ⊕ Varc D

/-- **The local indeterminacy groups of (Ind2)**: `Ism(G_v) ⊆ Aut(O^{×μ}_{\bar{ℚ}_p})` at
`v ∈ V^non` (IUT III, Proposition 1.2 (vi); `PrimeStrip.IsmV`), the group `ℤ/2` of the
automorphism of order 2 at `v ∈ V^arc` (Proposition 1.2 (vii)). -/
def IsmAll : Vall D → Type
  | Sum.inl v => ↥(IsmV D v)
  | Sum.inr _ => Multiplicative (ZMod 2)

instance IsmAll.group : ∀ v, Group (IsmAll D v)
  | Sum.inl v => inferInstanceAs (Group ↥(IsmV D v))
  | Sum.inr _ => inferInstanceAs (Group (Multiplicative (ZMod 2)))

/-- **The (Ind2)-group** of IUT III, Theorem 3.11 (i), computed from `D`
(`Iut.Multiradial.Ind2Group`). -/
abbrev Ind2 : Type := Ind2Group (lstar D) (Vall D) (IsmAll D)

/-! ### Named hypotheses of Phase I (moved from `Main.lean`, WP-Λ2) -/

/-- **Phase I hypotheses for the Kummer theory of prime-strips** (named debts of
`scripts/debts.txt`): `DeltaCharacteristic` ([AbsAnab] Lemma 1.3.8) at `V^non`, and at `V^bad` two
of the four statements on finite étale covers and regular models of `X̲_v` of WP-PLC
(`PrimeStrip/PivLevelCofinalModels.lean`): `PivRegularModel` (Lipman, Lichtenbaum, Zariski; since
WP-PMC2 with a model of dimension `2`), `PivResolveIndet` ([Liu] Thm. 9.2.7). In place of the
third, `PivModelsCountable` (**not published in this form**; removed), since WP-PMC2 the two
named **published** statements of `PrimeStrip/BlowUpPoint.lean`, independent of `D` and `v`:
`ElimIndetBlowUp.{0}` ([Stacks, Tag 0C5H], Lemma 54.4.3, verbatim; "agree" read as equality on the
inverse image of `U`) and `PointBlowUpModel.{0}` (blow-ups of `ModelCode` schemes at closed points
are `ModelCode` schemes; **not verbatim**, assembled from [Stacks, Tags 01OG, 0806, 0C4P, 087S]
and Lemma 31.33.13). In place of the fourth, `PivEtaleCountable` (**not published in this form**),
since WP-PMC the two published
inputs from which WP-ETC **proves** it (`pivEtaleCountable_of_published`,
`PrimeStrip/PivEtaleCountable.lean`; accessor `Phase1StripHyp.pivEtaleCountable`): `PivAbsGaloisTFG
D v` (`Gal(K̄_v/K_v)` topologically finitely generated; Jannsen–Wingberg 1982, Diekert 1984) and
`SmoothCurvePi1TFG.{0}` (`π₁ᵉᵗ` of a smooth affine curve over an algebraically closed field of
characteristic `0` is topologically finitely generated; [SGA1] Exp. XIII Cor. 2.12, **not
verbatim**: needs the smooth compactification and tameness in characteristic `0`; independent of `D`
and `v`); and (since WP-SGF) the named **published** statement `SteinFactorisationAffine` (the Stein
factorisation of a proper morphism to the spectrum of a noetherian ring: finiteness of `R → Γ(X,
𝒪_X)` and connectedness of the fibres of `X → Spec Γ(X, 𝒪_X)`; [Stacks, Tag 03H0] read over an
affine base with [Stacks, Tag 01LY], [EGA III₁] (4.3.3), (4.3.1)), `PrimeStrip/SteinGalois.lean`. It
replaces the conjunct `SteinGaloisFibreTrans` of WP-MFT (not a verbatim published statement), which
is now **proved** from it (`SteinGaloisProof.steinGaloisFibreTrans_of_stein`,
`PrimeStrip/SteinGaloisProof.lean`, with Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq` for
[Bourbaki AC] V §2 no. 2 Thm. 2; accessor `Phase1StripHyp.steinGaloisFibreTrans`). With the second
WP-MFT statement `SemistableNormal` (semistable models are normal; **proved** since WP-SSN,
`semistableNormal`, `PrimeStrip/SemistableNormalProof.lean`) `SteinGaloisFibreTrans` gives the
former conjunct `PivModelFibreTrans` (WP-GFSOI), which is therefore **proved**
(`pivModelFibreTrans_of_stein`, `Phase1StripHyp.pivModelFibreTrans`); `PivModelFibreTrans` had
replaced the conjunct `PivGalSurj` (tempered Galois theory for `galOI`, WP-GALOI), which is
**proved** from it (`pivGalSurj_of_pivModelFibreTrans`, `Phase1StripHyp.pivGalSurj`); the `galO`
form `PivGalSurjO` is refuted modulo `TateLevelGalV`, `FourGonCoverV`
(`PrimeStrip/PivGalSurjFalse.lean`). Since WP-CTBL the countability input `PivCountable` is proved
from `PivLevelCofinal`; since WP-PLC `PivLevelCofinal` is proved from the statements above
(`pivLevelCofinal_of_classical`, `Phase1StripHyp.pivLevelCofinal`; WP-PMC2) and is no longer a
conjunct. -/
def Phase1StripHyp : Prop :=
  (∀ v : Vnon D, DeltaCharacteristic D v) ∧
    ∀ v : Vnon D, v ∈ D.VBad → (PivAbsGaloisTFG D v ∧ PivRegularModel D v ∧
      PivResolveIndet D v) ∧
        SmoothCurvePi1TFG.{0} ∧ SteinFactorisationAffine.{0} ∧ BlowUp.ElimIndetBlowUp.{0} ∧
          BlowUp.PointBlowUpModel.{0}

variable {D} in
/-- `PivEtaleCountable D v` at `v ∈ V^bad` from `Phase1StripHyp` (proved from the conjuncts
`PivAbsGaloisTFG D v` and `SmoothCurvePi1TFG.{0}`, `pivEtaleCountable_of_published`; WP-ETC,
WP-PMC). Since WP-PMC `PivEtaleCountable` is no longer a conjunct. -/
theorem Phase1StripHyp.pivEtaleCountable (h : Phase1StripHyp D) (v : Vnon D) (hv : v ∈ D.VBad) :
    PivEtaleCountable D v :=
  pivEtaleCountable_of_published D v (h.2 v hv).1.1 (h.2 v hv).2.1

variable {D} in
/-- `PivLevelCofinal D v` at `v ∈ V^bad` from `Phase1StripHyp` (proved,
`pivLevelCofinal_of_classical`, with `Phase1StripHyp.pivEtaleCountable` and, since WP-PMC2, the
conjuncts `ElimIndetBlowUp.{0}`, `PointBlowUpModel.{0}`). -/
theorem Phase1StripHyp.pivLevelCofinal (h : Phase1StripHyp D) (v : Vnon D) (hv : v ∈ D.VBad) :
    PivLevelCofinal D v :=
  pivLevelCofinal_of_classical D v (h.pivEtaleCountable v hv) (h.2 v hv).1.2.1
    (h.2 v hv).1.2.2 (h.2 v hv).2.2.2.1 (h.2 v hv).2.2.2.2

variable {D} in
/-- `SteinGaloisFibreTrans.{0}` from `Phase1StripHyp` at any `v ∈ V^bad` (proved from the
conjunct `SteinFactorisationAffine.{0}`, `SteinGaloisProof.steinGaloisFibreTrans_of_stein`;
WP-SGF). The statement does not depend on `D` or `v`; `v ∈ V^bad` is only needed to read off the
conjunct. -/
theorem Phase1StripHyp.steinGaloisFibreTrans (h : Phase1StripHyp D) (v : Vnon D)
    (hv : v ∈ D.VBad) : SteinGaloisFibreTrans.{0} :=
  SteinGaloisProof.steinGaloisFibreTrans_of_stein (h.2 v hv).2.2.1

variable {D} in
/-- `PivModelFibreTrans D v` at `v ∈ V^bad` from `Phase1StripHyp` (proved from
`SteinGaloisFibreTrans`, itself proved from the conjunct `SteinFactorisationAffine` (WP-SGF), and
the proved `semistableNormal`, `pivModelFibreTrans_of_stein`; WP-MFT, WP-SSN). -/
theorem Phase1StripHyp.pivModelFibreTrans (h : Phase1StripHyp D) (v : Vnon D) (hv : v ∈ D.VBad) :
    PivModelFibreTrans D v :=
  pivModelFibreTrans_of_stein D v (h.steinGaloisFibreTrans v hv)

variable {D} in
/-- `PivGalSurj D v` at `v ∈ V^bad` from `Phase1StripHyp` (proved from `PivModelFibreTrans`,
`pivGalSurj_of_pivModelFibreTrans`; WP-GFSOI; `PivModelFibreTrans` proved, WP-MFT). -/
theorem Phase1StripHyp.pivGalSurj (h : Phase1StripHyp D) (v : Vnon D) (hv : v ∈ D.VBad) :
    PivGalSurj D v :=
  pivGalSurj_of_pivModelFibreTrans D v (h.pivModelFibreTrans v hv)

variable {D} in
/-- `PivCountable D v` at `v ∈ V^bad` from `Phase1StripHyp` (proved from `PivLevelCofinal`,
`pivCountable_of_levelCofinal`). -/
theorem Phase1StripHyp.pivCountable (h : Phase1StripHyp D) (v : Vnon D) (hv : v ∈ D.VBad) :
    PivCountable D v :=
  pivCountable_of_levelCofinal D v (h.pivLevelCofinal v hv)

variable {D} in
/-- The quotient `Π_v ↠ G_v` (debt H3) at every `v ∈ V^non`, from `Phase1StripHyp`. -/
theorem Phase1StripHyp.piToGQuotient (h : Phase1StripHyp D) (v : Vnon D) :
    PiToGQuotient D v := by
  by_cases hv : v ∈ D.VBad
  · exact piToGQuotient_of_pivCountable D v hv (h.pivCountable v hv) (h.pivGalSurj v hv)
  · exact piToGQuotient_of_not_mem_VBad D v hv

end Iut.Multiradial

end
