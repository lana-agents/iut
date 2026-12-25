/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.Cor53Bij
import Iut.Multiradial.Theater.FCircLoc
import Iut.Multiradial.Theater.HT

/-!
# The arrow `ψ^NF : ‡F_J → ‡F^⊚` of an NF-bridge (MR30 Phase I, WP-H2f)

IUT I, Example 5.4 (iv), (v) and Definition 5.5 (i) (d) (`references/iut1.txt`, l.9084–9142,
l.9294–9297). Example 5.4 (iv): "for an `F`-prime-strip `‡F` with underlying `D`-prime-strip `‡D`,
a poly-morphism `‡F → †F^⊚` [is] a full poly-isomorphism `‡F ⥲ †F^⊚|δ` for some
`δ ∈ LabCusp(†D^⊚)`. […] such a poly-morphism `‡F → †F^⊚` may be thought of as 'lying over' an
induced poly-morphism `‡D → †D^⊚`". Example 5.4 (v): "by Corollary 5.3, (ii), there exists a
unique poly-morphism `†ψ^NF_⋇ : †F_J → †F^⊚` that lies over `†φ^NF_⋇`". Definition 5.5 (i) (d):
"`‡ψ^NF_⋇` is a poly-morphism that lifts [uniquely! — cf. Corollary 5.3, (ii)] a poly-morphism
`‡φ^NF_⋇ : ‡D_J → ‡D^⊚` such that `‡φ^NF_⋇` forms a `D-NF`-bridge".

## Contents

* **`HT.psiNF A ι j E`**: for an `HT` `A` (`Theater/HT.lean`), equivariant embeddings
  `ι ∈ LocEmb D v` (`Theater/FCircLoc.lean`), `j ∈ J` and an equivalence `E : ‡D^⊚ ≌ D^⊚` (the
  choice of `δ`, see below), the set of isomorphism classes (IUT I, §0) of isomorphisms
  `‡F_j|_{V^non} ≅ F^⊚|δ|_{V^non}` whose induced `D`-morphisms `‡D_{j,v} ≅ D_v →^{φ_v} D^⊚ ≅ ‡D^⊚`
  (`φ_v = phiNFDot D v`, the decomposition map from which `F^⊚|_v` is built) lie in the
  `D-NF`-bridge `A.phiNF j v`. This is the poly-morphism `‡ψ^NF_j` of Example 5.4 (iv), (v),
  restricted to `V^non`.
* **`HT.psiNF_liesOver`**: every element lies over `‡φ^NF_j`. **This holds by definition** of
  `psiNF`; it is not a proof of a statement of IUT I.
* **`HT.psiNF_toD_injective`**: an element of `ψ^NF_j` is determined by its `D`-part (the
  uniqueness in Definition 5.5 (i) (d)), from Corollary 5.3 (ii), injectivity
  (`FStripNon.isoClassToD_injective_of_h3`, input H3 `PiToGQuotient`).
* **`HT.exists_psiNF_of_toD`**: every class of `D`-isomorphisms `‡D_j ≅ D(F^⊚|δ)` lying over
  `‡φ^NF_j` lifts to an element of `ψ^NF_j` (existence in Example 5.4 (v)), from Corollary 5.3 (ii),
  surjectivity (`FStripNon.isoClassToD_bijective`, inputs `DeltaCharacteristic`, H3,
  `PivCountable` at `V^bad`). With the previous item: `ψ^NF_j` is in bijection with the set of
  `D`-classes lying over `‡φ^NF_j` (`HT.psiNF_toD_bijOn`).

## The choice of `δ` and other deviations

* `δ ∈ LabCusp(‡D^⊚)` enters through `E : ‡D^⊚ ≌ D^⊚`: by Example 5.4 (iii), `δ` determines the
  `Aut_ϵ(‡D^⊚)`-orbit of isomorphisms `‡D^⊚ ≅ D^⊚` mapping `δ` to `[ϵ]`, and `A.phiNF j v` is
  stable under `Aut_ϵ(D^⊚)` (`phiNFEps_comp_subset`). The localisation is always the one of the
  model `F^⊚` at the model's `δ`-valuations (`fCircLocNon D ι`), transported along `E`: since
  `F^⊚|δ` is "well-defined up to isomorphism" (Example 5.4 (iv)) and every `‡F^⊚` is isomorphic
  to the model, `ψ^NF` depends on `‡F^⊚` only through `E`.
* Only `V^non`: `F^⊚|δ` is not constructed at `V^arc` (see `Theater/FCircLoc.lean`).
* `ψ^NF` is defined from the other data of `HT` (it is uniquely determined, Definition 5.5 (i)
  (d)); it is **not** a new field of `HT`, and `HT.Iso` is unchanged. The compatibility of
  isomorphisms of NF-bridges with the `ψ^NF` (Definition 5.5 (i)) is a theorem, proved in
  `Theater/NFBridgePsiIso.lean` from the compatibility with the `D-NF`-bridges.
* **Nonemptiness (WP-H2g, `Theater/NFBridgePsiIso.lean`).** For `E = E' ⋙ (conj γ)⁻¹_*`, with
  `E'` from `HT.isNF` and `γ ∈ Aut(C̲_K)` with `χ(γ) = j`, `ψ^NF_j` is the set of *all* classes
  of isomorphisms `‡F_j|_{V^non} ≅ F^⊚|δ|_{V^non}` (`HT.psiNF_twist_eq_univ`), hence nonempty
  (`HT.exists_psiNF_nonempty`, from the inputs of `chi_surjective`; for label `1` with no inputs,
  `HT.exists_psiNF_eq_univ_one`). `LiesOverNF` constrains only `E`: for every `E`, `ψ^NF_j(E)`
  is empty or everything (`HT.psiNF_eq_empty_or_univ`), and the uniqueness above is a statement
  about distinct classes inside this full poly-isomorphism. The compatibility of `HT.Iso` with
  `ψ^NF` is `HT.Iso.mem_psiNF_iff`,
  `HT.Iso.psiNF_bijOn` (from `HT.Iso.compat_NF`).
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory NumberField Iut.Frobenioid PrimeStrip Iut.HodgeTheater

variable {D : InitialThetaData.{0}}

namespace HT

/-- The `D`-condition of `ψ^NF`: a class `b` of isomorphisms `‡D_j|_{V^non} ≅ D(F^⊚|δ)|_{V^non}`
lies over the `D-NF`-bridge `‡φ^NF_j` (relative to `E : ‡D^⊚ ≌ D^⊚`) if, at every `v ∈ V^non`,
the composite `‡D_{j,v} ≅ D_v →^{φ_v} D^⊚ ≅ ‡D^⊚` lies in `A.phiNF j v`. -/
def LiesOverNF (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D)
    (E : A.Dcirc.C ≌ dCircModel D)
    (b : (A.FJ j).non.toD.IsoClass (fCircLocNon D ι).toD) : Prop :=
  ∀ v, PolyMor.pullCls (b v) (CatIsom.mk E)
    ({phiNFDot D v} : PolyMor (Dv D v) (dCircModel D) (Piv D v).carrier (PiCK D)) ⊆ A.phiNF j v

/-- **`‡ψ^NF_j : ‡F_j → ‡F^⊚`** (IUT I, Example 5.4 (iv), (v); Definition 5.5 (i) (d)),
non-archimedean part: the classes of isomorphisms `‡F_j ≅ F^⊚|δ` whose `D`-parts lie over the
`D-NF`-bridge (`LiesOverNF`). -/
def psiNF (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D)
    (E : A.Dcirc.C ≌ dCircModel D) : Set ((A.FJ j).non.IsoClass (fCircLocNon D ι)) :=
  {a | A.LiesOverNF ι j E (FStripNon.isoClassToD a)}

/-- **`ψ^NF` lies over `φ^NF`.** Holds by definition of `psiNF`. -/
theorem psiNF_liesOver (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D)
    (E : A.Dcirc.C ≌ dCircModel D) {a} (ha : a ∈ A.psiNF ι j E) :
    A.LiesOverNF ι j E (FStripNon.isoClassToD a) := ha

/-- **Uniqueness of the lift** (Definition 5.5 (i) (d), "lifts uniquely"): two elements of
`ψ^NF_j` with the same `D`-part are equal. IUT I, Corollary 5.3 (ii), injectivity, from H3. -/
theorem psiNF_toD_injective (h3 : ∀ v : Vnon D, PiToGQuotient D v) (A : HT D)
    (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D) (E : A.Dcirc.C ≌ dCircModel D) :
    Set.InjOn FStripNon.isoClassToD (A.psiNF ι j E) := fun _ _ _ _ h =>
  FStripNon.isoClassToD_injective_of_h3 h3 _ _ h

/-- **Existence of the lift** (Example 5.4 (v)): every class of `D`-isomorphisms lying over the
`D-NF`-bridge is the `D`-part of an element of `ψ^NF_j`. IUT I, Corollary 5.3 (ii), surjectivity
(`FStripNon.isoClassToD_bijective`). -/
theorem exists_psiNF_of_toD (hΔ : ∀ v : Vnon D, DeltaCharacteristic D v)
    (h3 : ∀ v : Vnon D, PiToGQuotient D v) (hc : ∀ v : Vnon D, v ∈ D.VBad → PivCountable D v)
    (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D) (E : A.Dcirc.C ≌ dCircModel D)
    (b : (A.FJ j).non.toD.IsoClass (fCircLocNon D ι).toD) (hb : A.LiesOverNF ι j E b) :
    ∃ a ∈ A.psiNF ι j E, FStripNon.isoClassToD a = b := by
  obtain ⟨a, rfl⟩ := (FStripNon.isoClassToD_bijective hΔ h3 hc _ _).2 b
  exact ⟨a, hb, rfl⟩

/-- **`ψ^NF_j` is in bijection with the `D`-classes lying over `‡φ^NF_j`** (Example 5.4 (v) via
Corollary 5.3 (ii)): `F ↦ D` maps `ψ^NF_j` bijectively onto `{b | LiesOverNF b}`. -/
theorem psiNF_toD_bijOn (hΔ : ∀ v : Vnon D, DeltaCharacteristic D v)
    (h3 : ∀ v : Vnon D, PiToGQuotient D v) (hc : ∀ v : Vnon D, v ∈ D.VBad → PivCountable D v)
    (A : HT D) (ι : ∀ v : Vnon D, LocEmb D v) (j : JStar D) (E : A.Dcirc.C ≌ dCircModel D) :
    Set.BijOn FStripNon.isoClassToD (A.psiNF ι j E) {b | A.LiesOverNF ι j E b} :=
  ⟨fun _ ha => ha, psiNF_toD_injective h3 A ι j E, fun b hb => by
    obtain ⟨a, ha, rfl⟩ := exists_psiNF_of_toD hΔ h3 hc A ι j E b hb
    exact ⟨a, ha, rfl⟩⟩

end HT

end Iut.Multiradial.Theater
