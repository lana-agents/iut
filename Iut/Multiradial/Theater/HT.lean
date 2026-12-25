/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.HodgeTheater.TempSlotModel
import Iut.Multiradial.PrimeStrip.FaithfulTempFrob
import Iut.Multiradial.PrimeStrip.Phase1Switch
import Iut.Multiradial.PrimeStrip.PivTateFrob
import Iut.Multiradial.PrimeStrip.TempDeckAut
import Iut.Multiradial.Theater.DHT
import Iut.Multiradial.Theater.NFBridgeLift

/-!
# Object-level `Θ^{±ell}NF`-Hodge theaters with `F`-prime-strips (MR30 Phase I, WP-H2)

IUT I, Definition 3.6 (Θ-Hodge theaters), Definition 5.5 (i) (NF-bridges), Definition 6.11 (ii)
(Θ^ell-bridges), Corollary 5.6 (i), Corollary 6.12 (i) (`references/iut1.txt`, l.9384–9433,
l.10509–10614). A Θ^ell-bridge `†F_T → †D^⊚±` is a capsule of `F`-prime-strips together with a
`D-Θ^ell`-bridge on the capsule of the *associated* `D`-prime-strips (Remark 5.2.1 (i)). An
NF-bridge of Definition 5.5 (i), `‡F_J →ψ^NF ‡F^⊚ ⇢ ‡F^⊛`, has more data: categories `F^⊚`, `F^⊛`
equivalent to the global Frobenioids of Example 5.1 (iii), the arrow `⇢` (a morphism `D^⊚ → D^⊛`
and an isomorphism `F^⊚ ≅ F^⊛|_{D^⊚}`) and a poly-morphism `ψ^NF` lifting the `D-NF`-bridge. `HT`
records the capsule `†F_J`, the global part `†F^⊚ ⇢ †F^⊛` (`NFGlobal`, `Theater/NFBridge.lean`)
and the `D-NF`-bridge from the associated `D`-prime-strips to `†D^⊚`, the base category of
`†F^⊚`. The lift `ψ^NF` is missing (see "Not done here"); IUT I says it is uniquely determined
by the `D-NF`-bridge (Example 5.4 (v)).
Isomorphisms are pairs of poly-isomorphisms of the capsules of `F`-prime-strips and of the global
categories that induce an isomorphism of the associated `D`-bridges.

## Contents

* **`tempSlotV D`**: the tempered slot of `ThetaHT` (`HodgeTheater.TempSlot`) at the genuine
  tempered data `tempDataV D v hv = PrimeStrip.tempFrobVF hv` (WP-H2d,
  `PrimeStrip/FaithfulTempFrob.lean`): the function field of all finite étale coverings of `X̲_v`
  with the action of the genuine `Π_v` (faithful, given the Phase I input `TempToEtInjV`), and the
  `ℚ`-divisors on the cusps. It is still a model of `F_v` (no special-fibre components, no analytic
  functions of the infinite coverings; see that file).
* **`cor53iv_tempSlotV`**: IUT I, Corollary 5.3 (iv) for `tempSlotV D`, from `ResInputs` at
  `V^bad`, the rigidity `AutRigid` of `tempFrobVF` (injectivity) and `TempAutLift` (surjectivity,
  named debt). **`cor53iv_tempSlotV_of_kummer`**: the same with `AutRigid` reduced by the Kummer
  argument (`autRigid_tempFrobVF`) to the divisor part `CuspDivFixed` and the Kummer inputs
  `KummerGeomV`, `ConstNoDivV`. None of these inputs is proved. `CuspDivFixed` is IUT-internal, not
  analysed, and **possibly false for `tempFrobVF`** (it also presupposes that natural automorphisms
  of `𝟭_{D_v}` act trivially on `Φ`, i.e. a trivial centre). If it fails,
  `cor53iv_tempSlotV_of_kummer` and `isoToD_bijective_phase1` are vacuous for `tempSlotV`.
* **`not_cor53iv_tempSlotDeck`**, **`not_cor53iv_tempSlotDeck_of_center`** (PR #67): Corollary
  5.3 (iv) fails for the slot `tempSlotDeck D` of the *previous* model `tempFrobV` (`K_v`-rational
  functions on `𝔾_m^an`), given `IdNatTrivial Π_v` (resp. a trivial centre of `Π_v`) at one
  `v ∈ V^bad`. The refutation uses a deck translation that commutes with the image of `Π_v` in
  `Deck ⋊ Gal`; it does not apply to `tempFrobVF`, on which `Π_v` acts faithfully
  (`faithful_tempFrobVF`). So the theorems below are no longer known to be vacuous for `tempSlotV`;
  they are conditional on Corollary 5.3 (iv), which is still unproved.
* **`thetaHTOfThetaData D`**: the Θ-Hodge theater built from `D` (tautological `F`-prime-strip,
  tempered constituents `tempFrobVF`, `F^⊩_mod`).
* **`PolyMor.pullCls`**: transport of a poly-morphism along isomorphism classes of equivalences
  (`CatIsom`, IUT I, §0), well defined by `PolyMor.pull_congr`.
* **`DHT.IsoClass`**: isomorphisms of `D-Θ^{±ell}NF`-Hodge theaters (`D`-part) in the sense of
  IUT I, §0, i.e. with classes of equivalences (`DStrip.IsoClass`, `CatIsom`), compatible with the
  bridges; `DHT.Iso.toClass`.
* **`HT D`**: a Θ-Hodge theater `†HT^Θ` together with the capsules `†F_T`, `†F_J` of
  `F`-prime-strips, the global part `†F^⊚ ⇢ †F^⊛` of the NF-bridge (`HT.Dcirc`: the base
  category `†D^⊚` of `†F^⊚`), `†D^⊚±`, and the Θ^ell-bridge and the `D-NF`-bridge, i.e. the
  bridges of a `D-Θ^{±ell}NF`-Hodge theater on the associated `D`-prime-strips (`HT.toDHT`);
  `HT.ofThetaData D` (the same index group, model bridges as `DHT.ofThetaData D`, and
  `NFGlobal.ofThetaData D`).
* **`HT.Iso h A B`**: an isomorphism of the Θ-Hodge theaters, of the index groups, isomorphism
  classes of the `F`-prime-strips of the capsules, an isomorphism of the global parts
  `†F^⊚ ⇢ †F^⊛` (`NFGlobal.Iso`) and a class `†D^⊚± ≅ ‡D^⊚±`, compatible with the bridges through
  the associated `D`-prime-strips (relative to `ResInputs`, as `ThetaHT.Iso`).
* **`HT.isoToD_bijective`: IUT I, Corollary 5.6 (i) and Corollary 6.12 (i) for `HT`**, with the
  NF-bridge part of Corollary 5.6 (ii) for the data recorded (without `ψ^NF`; the isomorphisms
  of the global parts are compatible with `⇢` on the base categories and on the Frobenioids,
  `NFArrow.IsoCompat`, WP-H2c part 2):
  `Isom(†HT, ‡HT) → Isom(†D_>, ‡D_>) × Isom(†D-HT, ‡D-HT)` is bijective, from `ResInputs` (whose
  surjectivity part is `kummerLift`), Corollary 5.3 (iv) for `tempSlotV` (now at `tempFrobVF`;
  not proved, reduced to inputs that are possibly false, see above), and for the global part
  the named classical inputs `hEl`, `hS`, `hDGC`, `hj`
  (`NFGlobal.Iso.toDcirc_bijective`, `Theater/NFBridgeLift.lean`; `CmodSemiAbsConj` is no longer
  an input);
  `HT.isoToD_bijective_phase1`: the same with `ResInputs` from the Phase I assumption
  `AbsTopIIICor110h` (`resInputs_phase1_all`; at `V^bad` it still needs `TauLift`, IUT I,
  Example 3.2 (vi)(f), recorded as an input) and Corollary 5.3 (iv) reduced by
  `cor53iv_tempSlotV_of_kummer`;
  `HT.nonempty_iso`: any two `HT`s are isomorphic (same inputs).

## Not done here (WP-H2b, `Plans/MR30Phase1.md` §4)

* The lift `ψ^NF : †F_J → †F^⊚` of the `D-NF`-bridge (Definition 5.5 (i) (d)) is not a field of
  `HT`. WP-H2f defines it from the data of an `HT` (`HT.psiNF`, `Theater/NFBridgePsi.lean`) at
  `V^non`, with target the localisations `F^⊚|δ` (`Theater/FCircLoc.lean`; they need an
  equivariant embedding `ι ∈ LocEmb D v`; one exists, `decompEmbExists`).
  WP-H2g (`Theater/NFBridgePsiIso.lean`): `ψ^NF_j` is the full poly-isomorphism for a suitable
  `δ`, hence nonempty, and isomorphisms of `HT`s are compatible with `ψ^NF` (both proved).
  Not done: `V^arc`.
* The `Θ`-bridge `†F_J → †HT^Θ` and the `Θ^±`-bridge `†F_T → †F_≻` (Definitions 5.5 (ii),
  6.11 (i)), and the gluings of Corollaries 5.6 (iii), 6.12 (ii) and Proposition 6.7: they need the
  corresponding `D`-bridges. WP-H2e built them separately (`Theater/ThetaPmBridge.lean`,
  `Theater/ThetaBridge.lean`; the `D-Θ`-bridge only at `V^good`, the evaluation sections at
  `V^bad` are not constructed); they are not yet fields of `DHT`/`HT`. So `theta` and the
  capsules of an `HT` are not yet linked, and `HT.isoToD_bijective` is a product statement.
* Corollary 5.3 (iv) for `tempFrobVF`: the divisor part `CuspDivFixed`, the Kummer inputs
  `KummerGeomV`, `ConstNoDivV`, and the surjectivity input `TempAutLift` are not proved.
  `TauLift` at `V^bad` (IUT I, Example 3.2 (vi)(f), through the étale theta function; WP-B1).
* The procession of the `D⊢`-prime-strips of an `HT` and its comparison with `coricProc`: there is
  no object-level `D ↦ D⊢` for prime-strips yet (only the model functor `PrimeStrip.toVdash`).
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory NumberField Iut.HodgeTheater PmTorsor Iut.Frobenioid PrimeStrip Iut.Anabelian
  Iut.Reconstruction Iut.Reconstruction.Thm19 Belyi.Anabelian

variable (D : InitialThetaData.{0})

/-- The prime `ℓ` of initial Θ-data is an odd prime. -/
local instance oddPrimeEllHT : HodgeTheater.OddPrime D.ℓ :=
  ⟨D.prime.ℓ_prime, by have := D.prime.five_le; change 2 < D.prime.ℓ; omega⟩

/-! ### The genuine tempered slot -/

/-- **The tempered Frobenioid data of `X̲_v`, `v ∈ V^bad`**: the faithful model `tempFrobVF`
(`PrimeStrip/FaithfulTempFrob.lean`, WP-H2d): the function field of all finite étale coverings of
`X̲_v` with the action of the genuine `Π_v`, divisors on the cusps. -/
abbrev tempDataV : ∀ v : Vnon D, v ∈ D.VBad → TemperedFrobenioidData (Piv D v).carrier :=
  fun _ hv => tempFrobVF hv

/-- **The tempered slot at the genuine tempered Frobenioids** `F_v` of `X̲_v`, `v ∈ V^bad`
(IUT I, Example 3.2 (i), (iii); `tempSlot` at `tempFrobVF`). -/
abbrev tempSlotV : TempSlot D := tempSlot (tempDataV D)

/-- The previous model `tempFrobV` (`K_v`-rational functions on `𝔾_m^an`, PR #52), kept for the
refutation of PR #67. -/
abbrev tempDataDeck : ∀ v : Vnon D, v ∈ D.VBad → TemperedFrobenioidData (Piv D v).carrier :=
  fun _ hv => tempFrobV hv

/-- The tempered slot at the previous model `tempFrobV` (PR #52; refuted in PR #67). -/
abbrev tempSlotDeck : TempSlot D := tempSlot (tempDataDeck D)

variable {D}

/-- **IUT I, Corollary 5.3 (iv)** for the genuine tempered slot, from `ResInputs` at `V^bad`, the
rigidity of `tempFrobVF` and `TempAutLift` (see the module docstring). -/
theorem cor53iv_tempSlotV (h : ∀ v : Vnon D, v ∈ D.VBad → ResInputs D v)
    (hrig : ∀ (v : Vnon D) (hv : v ∈ D.VBad), (tempFrob (tempDataV D) v hv).AutRigid)
    (hlift : ∀ (v : Vnon D) (hv : v ∈ D.VBad), TempAutLift (tempDataV D) v hv) :
    (tempSlotV D).Cor53iv :=
  tempSlot_cor53iv h hrig hlift

/-- **IUT I, Corollary 5.3 (iv)** for the genuine tempered slot with the injectivity reduced by the
Kummer argument (`autRigid_tempFrobVF`): from `ResInputs` at `V^bad`, the divisor part
`CuspDivFixed`, the Kummer inputs `KummerGeomV`, `ConstNoDivV` (none of these is proved;
`roots` is proved, `kummerRootsV`) and `TempAutLift`.

`CuspDivFixed` is IUT-internal, not analysed, and possibly false for `tempFrobVF`: if it fails,
this theorem is vacuous for `tempSlotV`. -/
theorem cor53iv_tempSlotV_of_kummer (h : ∀ v : Vnon D, v ∈ D.VBad → ResInputs D v)
    (hdiv : ∀ (v : Vnon D) (hv : v ∈ D.VBad), CuspDivFixed hv)
    (hg : ∀ (v : Vnon D) (hv : v ∈ D.VBad), KummerGeomV hv)
    (hn : ∀ (v : Vnon D) (hv : v ∈ D.VBad), ConstNoDivV hv)
    (hlift : ∀ (v : Vnon D) (hv : v ∈ D.VBad), TempAutLift (tempDataV D) v hv) :
    (tempSlotV D).Cor53iv :=
  cor53iv_tempSlotV h (fun v hv => autRigid_tempFrobVF hv (hdiv v hv) (hg v hv) (hn v hv))
    hlift

/-- **Corollary 5.3 (iv) for the slot of the previous model `tempFrobV` is false**, given
`IdNatTrivial Π_v` at one `v ∈ V^bad` (`not_autRigid_tempFrobV`: the deck translation by `s_v` is
an automorphism of `tempFrobV` over the identity of `D_v` that is not 2-isomorphic to the
identity; `not_cor53iv_tempSlot_of_not_autRigid`). This is about `tempSlotDeck`, not about the
genuine slot `tempSlotV` (which now uses `tempFrobVF`). -/
theorem not_cor53iv_tempSlotDeck {v : Vnon D} (hv : v ∈ D.VBad)
    (hid : IdNatTrivial (Piv D v).carrier) : ¬ (tempSlotDeck D).Cor53iv :=
  not_cor53iv_tempSlot_of_not_autRigid hv (not_autRigid_tempFrobV hv hid)

/-- **Corollary 5.3 (iv) for the slot of the previous model `tempFrobV` is false if the centre of
`Π_v` is trivial** at one `v ∈ V^bad` (`idNatTrivial_piv`). The triviality of the centre is a
hypothesis here (expected from the temp-slimness of `π₁^temp(X̲_v)`, [SemiAnbd], Example 3.10; not
proved). -/
theorem not_cor53iv_tempSlotDeck_of_center {v : Vnon D} (hv : v ∈ D.VBad)
    (hz : Subgroup.center (Piv D v).carrier = ⊥) : ¬ (tempSlotDeck D).Cor53iv :=
  not_cor53iv_tempSlotDeck hv (idNatTrivial_piv hv hz)

variable (D) in
/-- **The Θ-Hodge theater built from `D`** (IUT I, Definition 3.6, Examples 3.2–3.5): the
tautological `F`-prime-strip, the tempered Frobenioids `tempFrobVF` at `V^bad` (with hull the
constituent `C_v` of the strip) and `F^⊩_mod`. -/
def thetaHTOfThetaData : ThetaHT D (tempSlotV D) where
  F := FStrip.ofThetaData D
  temp v _ := fun hv => ⟨tempFrob (tempDataV D) v hv, ⟨FrobCat.Iso.refl _⟩⟩
  hullCls _ _ := FrobCat.IsoClass.refl _
  rlf := FRlfStrip.ofThetaData D
  link := FRlfData.IsoClass.refl _

/-! ### Transport of poly-morphisms along classes of equivalences -/

section PullCls

universe u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂'

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₁' : Type u₁'} [Category.{v₁'} C₁'] {C₂' : Type u₂'} [Category.{v₂'} C₂']
  {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]

/-- **Transport of a poly-morphism along isomorphisms in the sense of IUT I, §0** (classes of
equivalences): well defined since `PolyMor.pull` only depends on the functors up to natural
isomorphism (`PolyMor.pull_congr`). -/
def PolyMor.pullCls (e₁ : CatIsom C₁' C₁) (e₂ : CatIsom C₂' C₂)
    (P : PolyMor C₁ C₂ G₁ G₂) : PolyMor C₁' C₂' G₁ G₂ :=
  Quotient.lift₂ (s₁ := equivSetoid C₁' C₁) (s₂ := equivSetoid C₂' C₂)
    (fun E₁ E₂ => P.pull E₁ E₂) (fun _ _ _ _ ⟨i₁⟩ ⟨i₂⟩ => PolyMor.pull_congr i₁ i₂ P) e₁ e₂

@[simp] lemma PolyMor.pullCls_mk (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) (P : PolyMor C₁ C₂ G₁ G₂) :
    PolyMor.pullCls (CatIsom.mk E₁) (CatIsom.mk E₂) P = P.pull E₁ E₂ := rfl

end PullCls

/-! ### Isomorphisms of `D-Θ^{±ell}NF`-Hodge theaters in the sense of IUT I, §0 -/

/-- **An isomorphism of `D-Θ^{±ell}NF`-Hodge theaters** (`D`-part) in the sense of IUT I, §0:
as `DHT.Iso`, with isomorphism classes of equivalences for the constituents of the strips and for
the global categories. -/
@[ext]
structure DHT.IsoClass (A B : DHT D) where
  /-- The isomorphism of `F_ℓ^±`-groups `T ≅ T'`. -/
  σ : GrpIso A.T B.T
  /-- The isomorphisms of the capsule `†D_T`. -/
  DT : ∀ t, (A.DT t).IsoClass (B.DT (σ.1 t))
  /-- The isomorphisms of the capsule `†D_J`. -/
  DJ : ∀ j, (A.DJ j).IsoClass (B.DJ j)
  /-- `†D^⊚ ≅ ‡D^⊚`. -/
  Dcirc : CatIsom A.Dcirc.C B.Dcirc.C
  /-- `†D^⊚± ≅ ‡D^⊚±`. -/
  DcircPm : CatIsom A.DcircPm.C B.DcircPm.C
  /-- Compatibility with the `D-NF`-bridges. -/
  compat_NF : ∀ j v, A.phiNF j v = (B.phiNF j v).pullCls ((DJ j).1 v) Dcirc
  /-- Compatibility with the `D-Θ^ell`-bridges. -/
  compat_Ell : ∀ t v, A.phiEll t v = (B.phiEll (σ.1 t) v).pullCls ((DT t).1 v) DcircPm

/-- The class of an isomorphism of `D-Θ^{±ell}NF`-Hodge theaters. -/
def DHT.Iso.toClass {A B : DHT D} (f : A.Iso B) : DHT.IsoClass A B where
  σ := f.σ
  DT t := (fun v => CatIsom.mk ((f.DT t).1 v), (f.DT t).2)
  DJ j := (fun v => CatIsom.mk ((f.DJ j).1 v), (f.DJ j).2)
  Dcirc := CatIsom.mk f.Dcirc
  DcircPm := CatIsom.mk f.DcircPm
  compat_NF := f.compat_NF
  compat_Ell := f.compat_Ell

/-! ### `Θ^{±ell}NF`-Hodge theaters with `F`-prime-strips -/

variable (D) in
/-- **A `Θ^{±ell}NF`-Hodge theater at the level of objects, with `F`-prime-strips** (IUT I,
Definitions 3.6, 6.11 (ii), 6.13 (i), and 5.5 (i) for the D-part of the NF-bridge only; see the
module docstring for what is not recorded yet): a Θ-Hodge theater, an `F_ℓ^±`-group `T`, the
capsules `†F_T`, `†F_J` of `F`-prime-strips, a `†D^⊚` and a `†D^⊚±`, and the Θ^ell-bridge and the
D-part of the NF-bridge: `D-Θ^ell`- and `D-NF`-bridges on the associated capsules of
`D`-prime-strips (defining conditions as in `DHT`). -/
structure HT : Type 1 where
  /-- The Θ-Hodge theater `†HT^Θ` (with the genuine tempered Frobenioids at `V^bad`). -/
  theta : ThetaHT D (tempSlotV D)
  /-- The index set `T`, an `F_ℓ^±`-group. -/
  T : PmGroup D.ℓ
  /-- The capsule `†F_T` of `F`-prime-strips of the Θ^ell-bridge. -/
  FT : T.carrier → FStrip D
  /-- The capsule `†F_J` of `F`-prime-strips of the NF-bridge, `J = |T| ∖ {0}`. -/
  FJ : JStar D → FStrip D
  /-- The global part `†F^⊚ ⇢ †F^⊛` of the NF-bridge (`Theater/NFBridge.lean`); `†D^⊚` is the
  base category of `†F^⊚`. -/
  nf : NFGlobal D
  /-- `†D^⊚±`, a category equivalent to `B(X̲_K)⁰`. -/
  DcircPm : DCircPmCat D
  /-- The D-part of the NF-bridge: a `D-NF`-bridge on the associated `D`-prime-strips,
  at `v ∈ V^non`, with target `†D^⊚`, the base category of `†F^⊚`. -/
  phiNF : ∀ (j : JStar D) (v : Vnon D),
    PolyMor (((FJ j).toD).non.comp v).C nf.Fcirc.toDCirc.C (Piv D v).carrier (PiCK D)
  /-- The Θ^ell-bridge: a `D-Θ^ell`-bridge on the associated `D`-prime-strips, at `v ∈ V^non`. -/
  phiEll : ∀ (t : T.carrier) (v : Vnon D),
    PolyMor (((FT t).toD).non.comp v).C DcircPm.C (Piv D v).carrier (PiXK D)
  /-- The defining condition of a `D-NF`-bridge (IUT I, Definition 4.6 (ii)). -/
  isNF : ∃ (f : ∀ j v, (((FJ j).toD).non.comp v).C ≌ Dv D v)
    (E : nf.Fcirc.toDCirc.C ≌ dCircModel D),
    ∀ j v, phiNF j v = (phiNFStarEps D (nonzeroAbsEquiv D.ℓ j) v).pull (f j v) E
  /-- The defining condition of a `D-Θ^ell`-bridge (IUT I, Definition 6.11 (ii)). -/
  isEll : ∃ (f : ∀ t v, (((FT t).toD).non.comp v).C ≌ Dv D v) (E : DcircPm.C ≌ dCircPmModel D),
    ∀ t v, phiEll t v = (phiEllT D (T.chart t) v).pull (f t v) E

namespace HT

/-- `†D^⊚`, the base category of `†F^⊚` (a `D^⊚`). -/
def Dcirc (A : HT D) : DCircCat D := A.nf.Fcirc.toDCirc

/-- **The associated `D-Θ^{±ell}NF`-Hodge theater** (`D`-part; IUT I, Remark 5.2.1 (i)): the
capsules of the associated `D`-prime-strips with the same bridges. -/
def toDHT (A : HT D) : DHT D where
  T := A.T
  DT t := (A.FT t).toD
  DJ j := (A.FJ j).toD
  Dcirc := A.Dcirc
  DcircPm := A.DcircPm
  phiNF := A.phiNF
  phiEll := A.phiEll
  isNF := A.isNF
  isEll := A.isEll

variable (D) in
/-- **The `Θ^{±ell}NF`-Hodge theater built from `D`**: the Θ-Hodge theater `thetaHTOfThetaData`,
the cusps of `X̲_K` as index group, the tautological `F`-prime-strips, `B(C̲_K)⁰`, `B(X̲_K)⁰` and
the model bridges. -/
def ofThetaData : HT D where
  theta := thetaHTOfThetaData D
  T := labCuspPmCirc D
  FT _ := FStrip.ofThetaData D
  FJ _ := FStrip.ofThetaData D
  nf := NFGlobal.ofThetaData D
  DcircPm := DCircPmCat.ofThetaData D
  phiNF j v := phiNFStarEps D (nonzeroAbsEquiv D.ℓ j) v
  phiEll t v := phiEllT D ((labCuspPmCirc D).chart t) v
  isNF := ⟨fun _ _ => CategoryTheory.Equivalence.refl, CategoryTheory.Equivalence.refl,
    fun _ _ => (PolyMor.pull_refl _).symm⟩
  isEll := ⟨fun _ _ => CategoryTheory.Equivalence.refl, CategoryTheory.Equivalence.refl,
    fun _ _ => (PolyMor.pull_refl _).symm⟩

/-- **An isomorphism of `Θ^{±ell}NF`-Hodge theaters** (IUT I, Remark 3.6.2, Definitions 6.11 (ii)
and, for the D-part only, 5.5 (i); classes in the sense of §0): an isomorphism of the Θ-Hodge
theaters, an isomorphism
of the index groups, isomorphisms of the `F`-prime-strips of both capsules along it and of the
global categories, inducing an isomorphism of the associated `D`-bridges. Relative to the inputs
`h` of `ThetaHT.Iso`. -/
@[ext]
structure Iso (h : ∀ v : Vnon D, ResInputs D v) (A B : HT D) where
  /-- The isomorphism of Θ-Hodge theaters. -/
  theta : ThetaHT.Iso h A.theta B.theta
  /-- The isomorphism of `F_ℓ^±`-groups `T ≅ T'`. -/
  σ : GrpIso A.T B.T
  /-- The isomorphisms of the capsule `†F_T`. -/
  FT : ∀ t, (A.FT t).IsoClass (B.FT (σ.1 t))
  /-- The isomorphisms of the capsule `†F_J`. -/
  FJ : ∀ j, (A.FJ j).IsoClass (B.FJ j)
  /-- `(†F^⊚ ⇢ †F^⊛) ≅ (‡F^⊚ ⇢ ‡F^⊛)`. -/
  nf : NFGlobal.Iso A.nf B.nf
  /-- `†D^⊚± ≅ ‡D^⊚±`. -/
  DcircPm : CatIsom A.DcircPm.C B.DcircPm.C
  /-- Compatibility with the NF-bridges, through the associated `D`-prime-strips and the induced
  isomorphism `†D^⊚ ≅ ‡D^⊚` of the base categories of `†F^⊚`, `‡F^⊚`. -/
  compat_NF : ∀ j v,
    A.phiNF j v = (B.phiNF j v).pullCls ((FStrip.isoClassToD (FJ j)).1 v) nf.Fcirc.toD
  /-- Compatibility with the Θ^ell-bridges, through the associated `D`-prime-strips. -/
  compat_Ell : ∀ t v,
    A.phiEll t v = (B.phiEll (σ.1 t) v).pullCls ((FStrip.isoClassToD (FT t)).1 v) DcircPm

variable {h : ∀ v : Vnon D, ResInputs D v}

/-- The isomorphism of the associated `D-Θ^{±ell}NF`-Hodge theaters. -/
def Iso.toDHT {A B : HT D} (x : A.Iso h B) : DHT.IsoClass A.toDHT B.toDHT where
  σ := x.σ
  DT t := FStrip.isoClassToD (x.FT t)
  DJ j := FStrip.isoClassToD (x.FJ j)
  Dcirc := x.nf.Fcirc.toD
  DcircPm := x.DcircPm
  compat_NF := x.compat_NF
  compat_Ell := x.compat_Ell

/-- **The map `Isom(†HT, ‡HT) → Isom(†D_>, ‡D_>) × Isom(†D-HT, ‡D-HT)`** (IUT I, Corollaries
5.6 (i), 6.12 (i)). -/
def Iso.toD {A B : HT D} (x : A.Iso h B) : A.theta.toD.IsoClass B.theta.toD × DHT.IsoClass
    A.toDHT B.toDHT :=
  (x.theta.toD, x.toDHT)

/-- **IUT I, Corollary 5.6 (i) and Corollary 6.12 (i)** for object-level `Θ^{±ell}NF`-Hodge
theaters (without `ψ^NF` and without the `Θ`- and `Θ^±`-bridges, see the module docstring; the
isomorphisms of the global parts are compatible with `⇢` on the base categories and on the
Frobenioids, `NFArrow.IsoCompat`): the map from isomorphisms of `HT`s to isomorphisms of the
associated `D`-prime-strip `†D_>` and of the associated `D-Θ^{±ell}NF`-Hodge theaters is
bijective. Inputs: `ResInputs` at `V^non` (`h`; they give Corollary 5.3 (ii), whose
surjectivity is `kummerLift`), Corollary 5.3 (iv) for the
genuine tempered slot (`hT`; at `tempFrobVF`, not proved, see `cor53iv_tempSlotV_of_kummer`), and
for the global
part `†F^⊚ ⇢ †F^⊛` of the NF-bridge the named classical inputs `hEl`, `hS`, `hDGC`, `hj`
(`NFGlobal.Iso.toDcirc_bijective`). -/
theorem isoToD_bijective (h : ∀ v : Vnon D, ResInputs D v) (hT : (tempSlotV D).Cor53iv)
    (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))
    (A B : HT D) : Function.Bijective (Iso.toD : A.Iso h B → _) := by
  have hTh := ThetaHT.isoToD_bijective h hT A.theta B.theta
  have hF : ∀ P Q : FStrip D, Function.Bijective
      (FStrip.isoClassToD : P.IsoClass Q → P.toD.IsoClass Q.toD) := fun P Q =>
    FStrip.isoClassToD_bijective (fun v => (h v).1) (fun v => (h v).2.1)
      (fun v hv => (h v).2.2.1 hv) P Q
  have hG := NFGlobal.Iso.toDcirc_bijective hEl hS hDGC hj A.nf B.nf
  constructor
  · rintro ⟨th, σ, FT, FJ, E, E', c1, c2⟩ ⟨th', σ', FT', FJ', F, F', c1', c2'⟩ hxy
    simp only [Iso.toD, Iso.toDHT, Prod.mk.injEq, DHT.IsoClass.mk.injEq] at hxy
    obtain ⟨hth, hσ, hFT, hFJ, hE, hE'⟩ := hxy
    have e1 : th = th' := hTh.1 hth
    have e0 : E = F := hG.1 hE
    subst e1 e0 hσ hE'
    have e2 : FT = FT' := funext fun t => (hF _ _).1 (congrFun (eq_of_heq hFT) t)
    have e3 : FJ = FJ' := funext fun j => (hF _ _).1 (congrFun hFJ j)
    subst e2 e3
    rfl
  · rintro ⟨d, c⟩
    obtain ⟨th, hth⟩ := hTh.2 d
    obtain ⟨n, hn⟩ := hG.2 c.Dcirc
    have hn' : n.Fcirc.toD = c.Dcirc := hn
    choose FT hFT using fun t => (hF (A.FT t) (B.FT (c.σ.1 t))).2 (c.DT t)
    choose FJ hFJ using fun j => (hF (A.FJ j) (B.FJ j)).2 (c.DJ j)
    refine ⟨⟨th, c.σ, FT, FJ, n, c.DcircPm, fun j v => ?_, fun t v => ?_⟩, ?_⟩
    · rw [hFJ j, hn']; exact c.compat_NF j v
    · rw [hFT t]; exact c.compat_Ell t v
    · change (th.toD, _) = (d, c)
      rw [hth]
      congr 1
      exact DHT.IsoClass.ext rfl (heq_of_eq (funext hFT)) (funext hFJ) hn' rfl

/-- **Any two `Θ^{±ell}NF`-Hodge theaters are isomorphic** (with the inputs of
`isoToD_bijective`): lift an isomorphism of the associated `D`-data (`DStrip.nonempty_iso`,
`DHT.nonempty_iso`) along `isoToD_bijective`. -/
theorem nonempty_iso (h : ∀ v : Vnon D, ResInputs D v) (hT : (tempSlotV D).Cor53iv)
    (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))
    (A B : HT D) : Nonempty (A.Iso h B) := by
  obtain ⟨f⟩ := DStrip.nonempty_iso A.theta.toD B.theta.toD
  obtain ⟨c⟩ := DHT.nonempty_iso A.toDHT B.toDHT
  obtain ⟨x, -⟩ :=
    (isoToD_bijective h hT hEl hS hDGC hj A B).2 ((fun v => CatIsom.mk (f.1 v), f.2), c.toClass)
  exact ⟨x⟩

/-- **IUT I, Corollaries 5.6 (i), 6.12 (i) for `HT` in Phase I form**: `ResInputs` from the
Phase I assumption `AbsTopIIICor110h` and [AbsAnab] Lemma 1.3.8 (`resInputs_phase1_all`; at
`V^bad` the tempered inputs and `TauLift`, IUT I, Example 3.2 (vi)(f), still an input),
Corollary 5.3 (iv) for `tempFrobVF` from the divisor part `CuspDivFixed`, the Kummer inputs and
`TempAutLift` (`cor53iv_tempSlotV_of_kummer`; none of these is proved), and the named classical
inputs of the global part of the NF-bridge (`hEl`, `hS`, `hDGC`, `hj`).

`hdiv : CuspDivFixed` is possibly false for `tempFrobVF`; if it fails, this theorem is vacuous
for `tempSlotV`. -/
theorem isoToD_bijective_phase1 (h : ∀ v : Vnon D, AbsTopIIICor110h D v)
    (hΔ : ∀ v : Vnon D, DeltaCharacteristicEt D v)
    (hbad : ∀ v : Vnon D, v ∈ D.VBad → TempAutExtends (Xv D v) ∧ PivCountable D v ∧
      PivGalSurj D v ∧ TauLift D v)
    (hdiv : ∀ (v : Vnon D) (hv : v ∈ D.VBad), CuspDivFixed hv)
    (hg : ∀ (v : Vnon D) (hv : v ∈ D.VBad), KummerGeomV hv)
    (hn : ∀ (v : Vnon D) (hv : v ∈ D.VBad), ConstNoDivV hv)
    (hlift : ∀ (v : Vnon D) (hv : v ∈ D.VBad), TempAutLift (tempDataV D) v hv)
    (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))
    (A B : HT D) :
    Function.Bijective (Iso.toD : A.Iso (resInputs_phase1_all D h hΔ hbad) B → _) :=
  isoToD_bijective _ (cor53iv_tempSlotV_of_kummer (fun v _ => resInputs_phase1_all D h hΔ hbad v)
    hdiv hg hn hlift) hEl hS hDGC hj A B

end HT

end Iut.Multiradial.Theater
