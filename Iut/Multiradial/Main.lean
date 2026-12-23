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
import Iut.Multiradial.PrimeStrip.RlfClass
import Iut.Multiradial.PrimeStrip.VdashGroupoid
import Iut.Multiradial.Spec

/-!
# IUT III, Theorem 3.11 over the genuine objects: skeleton (MR30 Phase I)

This is the **skeleton** of the target file of the multiradial roadmap (`ROADMAP.md` §1.2,
`Plans/MultiradialTarget.md` §2, `Plans/MR30Phase1.md`). It states as much of IUT III,
Theorem 3.11 as the genuine definitions in the library support today, with only
`D : InitialThetaData.{0}` as free variable. It does **not** contain the real Theorem 3.11 yet.
Part by part:

* **Genuine, computed from `D`** (no input data):
  * the groupoid of `D⊢`-prime-strips (IUT I, Definition 4.1 (iii), (iv), with isomorphisms in
    the sense of IUT I, §0: classes of equivalences at `V^non`, isomorphisms in `TM^⊢` at
    `V^arc`), `PrimeStrip.DVdashStrip.groupoid`. **Caveat H5:** at `v ∈ V^arc` the `D_v` is the
    fixed torus `E_{Λ₀}`, not the Aut-holomorphic orbispace of `E_v` (temporary lead decision,
    to be lifted in MR10), so at `V^arc` the strips are not yet computed from `D`;
  * the input groupoid of the algorithm, the processions of `D⊢`-prime-strips (`Input`), and the
    procession `Prc(n,∘D⊢_T)` of the vertical line `n` (`coricProc`, built from the tautological
    `D⊢`-strip, IUT I, Proposition 6.9 (ii));
  * the étale-picture permutation symmetries, the full poly-isomorphisms
    `Prc(n,∘D⊢_T) ⥲ Prc(n',∘D⊢_T)` (`etalePicture`);
  * the (Ind2)-group `∏_{j ≤ ℓ*} ∏_{i ≤ j} ∏_{v ∈ V} Ism v`, with the genuine
    `Ism(G_v) ⊆ Aut(O^{×μ}_{\bar{ℚ}_p})` at `V^non` (`PrimeStrip.IsmV`) and `ℤ/2` at `V^arc`
    (`Ind2`).
* **Not yet constructed** and collected in the structure `Pending`, with one data field per
  missing object and no `Prop` field:
  * the raw output `R` (the data (a)–(c) of Theorem 3.11 (i), built from the input procession);
  * the construction `run`, natural in the input.

  These are the content of MR22–MR29 (`Plans/MR30Phase1.md`, work packages). `Pending` is an
  explicit violation of the no-shell criterion (L2) of `ROADMAP.md` §1.3 and must disappear:
  at MR30 it becomes a `def` computed from `D`.
* **Theorem 3.11 (i)** for every `Pending` (`Pending.thm311_i`). This part is *formal*: the
  functoriality and the étale-picture symmetries follow from the naturality of the
  construction ("follow immediately from the definitions", proof of Theorem 3.11). All the
  mathematical content of (i) is in the construction of `Pending.raw`, which does not exist yet.
* **Proved pieces of Theorem 3.11 (ii)** about genuine objects:
  * the field-level ingredient of IUT III, Proposition 3.5 (ii)(a) at one place `v ∈ V^non`:
    the iterated `log` of the units stays in `ι(𝓘_{K_v}) ⊆ \bar{ℚ}_p`
    (`thm311_ii_a_upperSemi_non`, unconditional). This is `LogLink.logIterSet_subset_logShell`
    at the tautological `F`-strip. Since WP-L the log-links are built from the strip (over its
    bases `†D_v`), but their field `k∼` is read through the Kummer identifications, so this
    statement does not depend on the strip; the (Ind3) clause of
    Theorem 3.11 (ii)(a), about the output region through the Kummer isomorphisms, is not
    stated yet;
  * the Kummer theory between the Frobenius-like `F`-prime-strips and the étale-like
    `D`-prime-strips (IUT I, Corollary 5.3 (ii) over all of `V`), conditional on the named
    hypothesis `Phase1StripHyp` (`kummer_isoClassToD_bijective`).
* **Not stated yet:** Theorem 3.11 (ii) in full (it needs the log-theta-lattice and its Kummer
  isomorphisms, MR27) and Theorem 3.11 (iii) (it needs the Θ×μ_LGP-links, MR25, MR29). Their
  intended Lean form is in `Plans/MR30Phase1.md` §1.

## Named hypotheses (Phase I)

`Phase1StripHyp D` bundles classical inputs that are already named debts of `scripts/debts.txt`:
`DeltaCharacteristic` ([AbsAnab] Lemma 1.3.8), `PivCountable` (countability in [SemiAnbd]
Prop 3.2) and `PivGalSurj` (tempered Galois theory, [André]). It has a line of its own in
`scripts/debts.txt`. (The former conjunct `PivRatPoint`, a place over a rational point of `X̲_v`,
is proved: `PrimeStrip.pivRatPoint`, see `Plans/MR30Phase1.md` §3.2.)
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
with the isomorphisms of `PrimeStrip.DVdashStrip.groupoid`, up to the caveat H5 (at `V^arc` the
`D_v` is the fixed torus `E_{Λ₀}`, not the orbispace of `E_v`). -/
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

/-! ### The objects that are not constructed yet -/

/-- **The objects of IUT III, Theorem 3.11 (i) that are not constructed yet** (skeleton; this
structure must be replaced by a `def` computed from `D` at MR30, see `Plans/MR30Phase1.md`).

* `raw`: the data (a)–(c) of Theorem 3.11 (i) built from an input procession (tensor packets of
  mono-analytic log-shells with their log-volumes, splitting monoids, `M_MOD`/`M_mod` and their
  Frobenioids), with the action of the (Ind2)-group; MR29.
* `run`: the algorithm, a construction applied to every input, natural in isomorphisms of
  processions.

No `Prop` field. -/
structure Pending where
  /-- The raw output (data (a)–(c) of Theorem 3.11 (i)) with its (Ind2)-action. -/
  raw : RawOutput.{1, 0, 0, 0} (Input D) (Ind2 D)
  /-- The algorithm: the construction of the raw output from the input procession. -/
  run : raw.F.sections

variable {D}

/-- **The multiradial representation** `n,∘R^LGP = alg (Prc(n,∘D⊢_T))` of IUT III,
Theorem 3.11 (i): the output of `run`, up to the indeterminacies (Ind1), (Ind2). -/
def Pending.alg (M : Pending D) (P : Input D) : MRRep M.raw P :=
  MRRep.mk (M.run.val P)

/-- **IUT III, Theorem 3.11 (i)**, functoriality part, on the genuine input groupoid with the
genuine processions `Prc(n,∘D⊢_T)`, étale-picture symmetries and (Ind2)-group. This is formal
for every `Pending`: the content of (i) is the construction of `Pending.raw`. -/
theorem Pending.thm311_i (M : Pending D) :
    Thm311iShape M.raw M.alg (coricProc D) (etalePicture D) :=
  thm311iShape_of_isFunctorial (IsFunctorialAlg.of_section M.run) _ _

/-! ### Proved pieces of Theorem 3.11 (ii) -/

/-- **The field-level ingredient of IUT III, Proposition 3.5 (ii)(a), at one place `v ∈ V^non`**:
the units `O^×_{K_v}` and all their images under the iterated `log` lie in the log-shell
`ι(𝓘_{K_v})`, i.e. are upper semi-compatible with it; sets in `\bar{ℚ}_p`. Unconditional.

This is `LogLink.logIterSet_subset_logShell` at the tautological `F`-prime-strip, restated. It
is **not** the (Ind3) clause of Theorem 3.11 (ii)(a): that clause is about the output region,
through the Kummer isomorphisms, which do not exist yet (work package WP-K). The log-links are
built from the strip (WP-L), but the field `k∼` of each level is the model's, read through the
Kummer identifications, so the statement does not depend on the strip. -/
theorem thm311_ii_a_upperSemi_non (v : Vnon D) (m : ℕ) :
    UpperSemi (LogLink.iotaV v '' Iut.logShell (Kv D v) (pv D v))
      (LogLink.logIterSet (FStrip.ofThetaData D) v m) :=
  LogLink.logIterSet_subset_logShell _ v m

variable (D) in
/-- **Phase I hypotheses for the Kummer theory of prime-strips** (named debts of
`scripts/debts.txt`): `DeltaCharacteristic` ([AbsAnab] Lemma 1.3.8) at `V^non`, and at `V^bad`
`PivCountable` ([SemiAnbd] Prop 3.2) and `PivGalSurj` (tempered Galois theory). -/
def Phase1StripHyp : Prop :=
  (∀ v : Vnon D, DeltaCharacteristic D v) ∧
    ∀ v : Vnon D, v ∈ D.VBad → PivCountable D v ∧ PivGalSurj D v

/-- The quotient `Π_v ↠ G_v` (debt H3) at every `v ∈ V^non`, from `Phase1StripHyp`. -/
theorem Phase1StripHyp.piToGQuotient (h : Phase1StripHyp D) (v : Vnon D) :
    PiToGQuotient D v := by
  by_cases hv : v ∈ D.VBad
  · obtain ⟨hc, hs⟩ := h.2 v hv
    exact piToGQuotient_of_pivCountable D v hv hc hs
  · exact piToGQuotient_of_not_mem_VBad D v hv

/-- **Kummer theory of prime-strips** (IUT I, Corollary 5.3 (ii) over all of `V`; used in IUT III,
Theorem 3.11 (ii) to relate the Frobenius-like data to the étale-like data): for genuine
`F`-prime-strips, `Isom(F, F') → Isom(D, D')` is bijective. Conditional on `Phase1StripHyp`. -/
theorem kummer_isoClassToD_bijective (h : Phase1StripHyp D) (P Q : FStrip D) :
    Function.Bijective (FStrip.isoClassToD : P.IsoClass Q → P.toD.IsoClass Q.toD) :=
  FStrip.isoClassToD_bijective h.1 h.piToGQuotient (fun v hv => (h.2 v hv).1) P Q

end Iut.Multiradial

end
