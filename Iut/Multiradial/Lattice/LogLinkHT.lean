/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogLink.Local
import Iut.Multiradial.Theater.HT

/-!
# Log-links of `Θ^{±ell}NF`-Hodge theaters (MR30 Phase I, WP-Λ; IUT III, Proposition 1.3)

IUT III, Proposition 1.3 (i) (`references/iut3.txt`, l.2402–2445; (ii) l.2448–2455): "Fix an
isomorphism `Ξ : †HT^{D-Θ±ellNF} ⥲ ‡HT^{D-Θ±ellNF}` of `D-Θ±ellNF`-Hodge theaters. Let `†F_□` be
one of the
`F`-prime-strips that appear in the Θ- and Θ±-bridges that constitute `†HT^{Θ±ellNF}` — i.e.,
either one of the `F`-prime-strips `†F_>`, `†F_≻` or one of the constituent `F`-prime-strips of the
capsules `†F_J`, `†F_T` […]. Then the poly-isomorphism determined by `Ξ` between the
`D`-prime-strips associated to `†F_□`, `‡F_□` uniquely determines a poly-isomorphism
`log(†F_□) ⥲ ‡F_□` [cf. Definition 1.1, (iii); [IUTchI], Corollary 5.3, (ii)], hence a log-link
`†F_□ →log ‡F_□` […]. We shall […] refer to as a log-link from `†HT^{Θ±ellNF}` to `‡HT^{Θ±ellNF}`
the collection of data consisting of `Ξ`, together with the collection of log-links
`†F_□ →log ‡F_□` […]. When `Ξ` is the full poly-isomorphism, we shall refer to the resulting
log-link as the full log-link." (ii) (Coricity): "Any log-link […] induces [and may be thought of
as 'lying over'] a [poly-]isomorphism `†HT^{D-Θ±ellNF} ⥲ ‡HT^{D-Θ±ellNF}` […] [and indeed
coincides with the log-link constructed in (i) from this [poly-]isomorphism […]]."

## What is constructed, and from which inputs

* **`HTLogLink A B`** (Prop. 1.3 (i)) for object-level Hodge theaters `A B : HT D`
  (`Theater/HT.lean`): a pair `Ξ` (an isomorphism class of the associated `D`-prime-strips `†D_>`
  of the Θ-Hodge theaters, and an isomorphism class `DHT.IsoClass` of the associated
  `D-Θ^{±ell}NF`-Hodge theaters; this is the codomain of `HT.Iso.toD`, IUT I Cor. 5.6 (i),
  Cor. 6.12 (i)), together with isomorphism classes `log(†F_□) ≅ ‡F_□` (IUT I, §0) of the
  `F`-prime-strips recorded in `HT`, namely `†F_>` (`theta.F`) and the constituents of the
  capsules `†F_T`, `†F_J`, each lying over the class of `D`-prime-strip isomorphisms that `Ξ`
  determines (`over_F`, `over_FT`, `over_FJ`). Here `log(−)` is WP-L's `logLink`
  (`Multiradial/LogLink/Local.lean`), which depends on the `F`-prime-strip only through its
  `D`-prime-strip and the *chosen* Kummer identifications `kummerIdNon`, `kummerIdArc`. The fields
  `over_*` are the defining condition "lies over `Ξ`" of Prop. 1.3 (i), not theorems.
  `†F_≻` is not recorded in `HT` (the Θ^±-bridge of an `HT` with `F`-prime-strips is not
  formalised; WP-H2e has only the `D`-part), so it does not occur here.
* **`HTLogLink.toD`**: the induced `Ξ` (Prop. 1.3 (ii), "lying over"); **a projection, by
  definition**.
* **`fullLogLink A B`**: the full log-link, i.e. the set of **all** `HTLogLink A B` (`Set.univ`;
  data-free, no isomorphism is chosen).

## Results

* **`HTLogLink.toD_injective`**, **`toD_surjective`**, **`toD_bijective`** (Prop. 1.3 (i)
  "uniquely determines" and (ii) "coincides with the log-link constructed in (i)"): a log-link is
  determined by `Ξ`, and every `Ξ` underlies one. **Proved** from IUT I, Corollary 5.3 (ii) for
  genuine `F`-prime-strips, `FStrip.isoClassToD_bijective` (`PrimeStrip/ArcRigid.lean`), whose
  inputs at `V^non` are Phase I hypotheses (`Plans/MR30Phase1.md` §3.1: [AbsAnab] Lemma 1.3.8
  for `Δ_v ⊆ Π_v`, the quotient `Π_v ↠ G_v`, and countability of `Π_v` at `V^bad`, [SemiAnbd]);
  nothing else is assumed. The proof applies Cor. 5.3 (ii) to the strips
  `log(†F_□)`, whose `D`-prime-strip is that of `†F_□` by construction (`logLink_toD`, `rfl`).
* **`fullLogLink_toD_image`** (the full log-link lies over the full poly-isomorphism of the
  associated `D`-data), **`fullLogLink_nonempty`**: corollaries of `toD_surjective` with
  `DStrip.nonempty_iso`, `DHT.nonempty_iso`.

## Not done here

* Prop. 1.3 (iii) (the properties of Prop. 1.2 (ii)–(ix) for each `†F_□`): WP-L proves them only
  at the level of the model field `k∼` (`Multiradial/LogLink/Prop12.lean`, `P` is a dummy argument
  there), so nothing is restated here.
* The log-link of the Θ-Hodge theater beyond `†F_>` (the tempered Frobenioids and `†F^⊩_mod`) and
  of the global part `†F^⊚ ⇢ †F^⊛`: IUT III, Remark 1.3.3 (ii) says the global Θ^ell part carries
  no Frobenioid data; the other data are not linked here.
* Compatibility with the `F^{⋊±}_l`-symmetries (Remark 1.3.2), and Prop. 1.3 (iv) as a statement
  about chains (the `ℤ`-translation symmetry of the graph is combinatorial and appears in
  `Lattice/Lattice.lean`).
-/

noncomputable section

namespace Iut.Multiradial.Theater

open PrimeStrip Iut.Multiradial.LogLink

variable {D : InitialThetaData.{0}}

/-- **A log-link `†HT →log ‡HT` of `Θ^{±ell}NF`-Hodge theaters** (IUT III, Proposition 1.3 (i)):
an isomorphism `Ξ` of the associated `D`-data (`†D_>` and the associated `D-Θ^{±ell}NF`-Hodge
theater, classes in the sense of IUT I, §0), and for each `F`-prime-strip `†F_□` recorded in `HT`
(`†F_>`, the constituents of `†F_T`, `†F_J`) a class of isomorphisms `log(†F_□) ≅ ‡F_□` lying over
the class of `D`-prime-strip isomorphisms determined by `Ξ` (the defining condition, fields
`over_*`). The two components of `Ξ` are not tied by the `D`-Θ-bridge compatibility. See the
module docstring for the strips that are not recorded. -/
structure HTLogLink (A B : HT D) where
  /-- The isomorphism `Ξ` of the associated `D`-data: `†D_> ≅ ‡D_>` and
  `†HT^{D-Θ^{±ell}NF} ≅ ‡HT^{D-Θ^{±ell}NF}`. -/
  Ξ : A.theta.toD.IsoClass B.theta.toD × DHT.IsoClass A.toDHT B.toDHT
  /-- The log-link `†F_> →log ‡F_>`: a class `log(†F_>) ≅ ‡F_>`. -/
  F : (logLink A.theta.F).IsoClass B.theta.F
  /-- The log-links `†F_t →log ‡F_{σ(t)}` of the capsule `†F_T`. -/
  FT : ∀ t, (logLink (A.FT t)).IsoClass (B.FT (Ξ.2.σ.1 t))
  /-- The log-links `†F_j →log ‡F_j` of the capsule `†F_J`. -/
  FJ : ∀ j, (logLink (A.FJ j)).IsoClass (B.FJ j)
  /-- `†F_> →log ‡F_>` lies over `†D_> ≅ ‡D_>` (defining condition). -/
  over_F : FStrip.isoClassToD F = Ξ.1
  /-- `†F_t →log ‡F_{σ(t)}` lies over `†D_t ≅ ‡D_{σ(t)}` (defining condition). -/
  over_FT : ∀ t, FStrip.isoClassToD (FT t) = Ξ.2.DT t
  /-- `†F_j →log ‡F_j` lies over `†D_j ≅ ‡D_j` (defining condition). -/
  over_FJ : ∀ j, FStrip.isoClassToD (FJ j) = Ξ.2.DJ j

namespace HTLogLink

variable {A B : HT D}

/-- **The isomorphism of `D`-data a log-link lies over** (IUT III, Proposition 1.3 (ii)); a
projection, by definition. -/
def toD (L : HTLogLink A B) : A.theta.toD.IsoClass B.theta.toD × DHT.IsoClass A.toDHT B.toDHT :=
  L.Ξ

/-- **A log-link of Hodge theaters is determined by the isomorphism of `D`-data it lies over**
(IUT III, Proposition 1.3 (i), "uniquely determines"), given that the Kummer map of IUT I,
Corollary 5.3 (ii) is injective for all `F`-prime-strips. -/
theorem toD_injective
    (hK : ∀ P Q : FStrip D,
      Function.Injective (FStrip.isoClassToD : P.IsoClass Q → P.toD.IsoClass Q.toD)) :
    Function.Injective (toD : HTLogLink A B → _) := by
  rintro ⟨Ξ, F, FT, FJ, hF, hFT, hFJ⟩ ⟨Ξ', F', FT', FJ', hF', hFT', hFJ'⟩ h
  change Ξ = Ξ' at h
  subst h
  have e1 : F = F' := hK _ _ (hF.trans hF'.symm)
  have e2 : FT = FT' := funext fun t => hK _ _ ((hFT t).trans (hFT' t).symm)
  have e3 : FJ = FJ' := funext fun j => hK _ _ ((hFJ j).trans (hFJ' j).symm)
  subst e1 e2 e3
  rfl

/-- **Every isomorphism of `D`-data underlies a log-link** (IUT III, Proposition 1.3 (i): `Ξ`
determines the log-links of the `F`-prime-strips), given that the Kummer map of IUT I,
Corollary 5.3 (ii) is surjective for all `F`-prime-strips. -/
theorem toD_surjective
    (hK : ∀ P Q : FStrip D,
      Function.Surjective (FStrip.isoClassToD : P.IsoClass Q → P.toD.IsoClass Q.toD)) :
    Function.Surjective (toD : HTLogLink A B → _) := by
  intro Ξ
  obtain ⟨F, hF⟩ := hK (logLink A.theta.F) B.theta.F Ξ.1
  choose FT hFT using fun t => hK (logLink (A.FT t)) (B.FT (Ξ.2.σ.1 t)) (Ξ.2.DT t)
  choose FJ hFJ using fun j => hK (logLink (A.FJ j)) (B.FJ j) (Ξ.2.DJ j)
  exact ⟨⟨Ξ, F, FT, FJ, hF, hFT, hFJ⟩, rfl⟩

/-- **IUT III, Proposition 1.3 (i), (ii) for object-level Hodge theaters**: log-links
`†HT →log ‡HT` correspond bijectively, via `toD`, to isomorphisms of the associated `D`-data
(`†D_>` and the `D-Θ^{±ell}NF`-Hodge theater). Proved from IUT I, Corollary 5.3 (ii) for genuine
`F`-prime-strips (`FStrip.isoClassToD_bijective`), with its Phase I inputs. -/
theorem toD_bijective (hΔ : ∀ v : Vnon D, DeltaCharacteristic D v)
    (h3 : ∀ v : Vnon D, PiToGQuotient D v) (hc : ∀ v : Vnon D, v ∈ D.VBad → PivCountable D v) :
    Function.Bijective (toD : HTLogLink A B → _) :=
  ⟨toD_injective fun P Q => (FStrip.isoClassToD_bijective hΔ h3 hc P Q).1,
    toD_surjective fun P Q => (FStrip.isoClassToD_bijective hΔ h3 hc P Q).2⟩

end HTLogLink

/-- **The full log-link** `†HT →log ‡HT` (IUT III, Proposition 1.3 (i), last sentence): the set
of all log-links, i.e. those lying over all the isomorphisms of the associated `D`-data. -/
def fullLogLink (A B : HT D) : Set (HTLogLink A B) := Set.univ

/-- **The full log-link lies over the full poly-isomorphism of the associated `D`-data**
(IUT III, Proposition 1.3 (ii) for the full log-link): every isomorphism of `D`-data is induced
by an element of the full log-link. From `HTLogLink.toD_bijective`. -/
theorem fullLogLink_toD_image (hΔ : ∀ v : Vnon D, DeltaCharacteristic D v)
    (h3 : ∀ v : Vnon D, PiToGQuotient D v) (hc : ∀ v : Vnon D, v ∈ D.VBad → PivCountable D v)
    (A B : HT D) : HTLogLink.toD '' fullLogLink A B = Set.univ :=
  Set.eq_univ_of_forall fun Ξ =>
    let ⟨L, hL⟩ := (HTLogLink.toD_bijective hΔ h3 hc).2 Ξ
    ⟨L, Set.mem_univ _, hL⟩

/-- **There are isomorphisms of the associated `D`-data** between any two Hodge theaters
(`DStrip.nonempty_iso`, `DHT.nonempty_iso`; all `D`-prime-strips are isomorphic). -/
theorem nonempty_toD (A B : HT D) :
    Nonempty (A.theta.toD.IsoClass B.theta.toD × DHT.IsoClass A.toDHT B.toDHT) :=
  let ⟨f⟩ := DStrip.nonempty_iso A.theta.toD B.theta.toD
  let ⟨g⟩ := DHT.nonempty_iso A.toDHT B.toDHT
  ⟨((DStripNon.Iso.cls f.1, f.2), g.toClass)⟩

/-- **The full log-link is nonempty** (from `fullLogLink_toD_image` and `nonempty_toD`). -/
theorem fullLogLink_nonempty (hΔ : ∀ v : Vnon D, DeltaCharacteristic D v)
    (h3 : ∀ v : Vnon D, PiToGQuotient D v) (hc : ∀ v : Vnon D, v ∈ D.VBad → PivCountable D v)
    (A B : HT D) : (fullLogLink A B).Nonempty :=
  let ⟨L, _⟩ := (HTLogLink.toD_bijective hΔ h3 hc).2 (nonempty_toD A B).some
  ⟨L, Set.mem_univ _⟩

end Iut.Multiradial.Theater
