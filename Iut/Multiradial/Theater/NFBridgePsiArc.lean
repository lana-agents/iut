/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.ArcRigid
import Iut.Multiradial.Theater.FCircLocArc
import Iut.Multiradial.Theater.HT

/-!
# `ψ^NF` at `v ∈ V^arc` (MR30 Phase I, WP-ARC2)

IUT I, Example 5.4 (iv) (`references/iut1.txt` l.9084–9090): "for an `F`-prime-strip `‡F` with
underlying `D`-prime-strip `‡D`, a poly-morphism `‡F → †F^⊚` [is] a full poly-isomorphism
`‡F ⥲ †F^⊚|δ` for some `δ ∈ LabCusp(†D^⊚)`". `Theater/NFBridgePsi.lean` (WP-H2f) builds the
non-archimedean part `HT.psiNF`; this file adds the archimedean constituents, using the
localisations `F^⊚|_v` of `Theater/FCircLocArc.lean`.

## Contents

For an `HT` `A`, a label `j`, `v ∈ V^arc` and an embedding `ι ∈ ArcLocEmb D v`, under
`LatticeUniformization` (`hU`) and `WeierstrassAnalyticIso` (`hW`):

* **`HT.psiNFArc A hU hW ι j`**: the full poly-isomorphism `‡F_{j,v} ⥲ F^⊚|_v` (all isomorphism
  classes, IUT I §0). It is the full set **by definition**, as in the paper.
* **`HT.psiNFArc_nonempty`** (proved): it is nonempty; `‡F_{j,v}` and `F^⊚|_v` are both isomorphic
  to `F_v` (`equiv_model` and `fCircLocArcIso`).
* **`HT.psiNFArc_toD_bijective`** (proved): `F ↦ D` maps it bijectively onto the isomorphisms of
  Aut-holomorphic spaces `‡D_{j,v} ≅ E_v(ℂ) ∖ {O}` (`arcLocSpace`): IUT I, Corollary 5.3 (ii) at
  `V^arc` (`FArcComp.isoClassToD_bijective`, [AbsTopIII] Prop 4.2 (i), proved in `ArcRigid.lean`).
  So an element of `ψ^NF_{j,v}` is determined by, and exists over, every isomorphism of the
  underlying Aut-holomorphic spaces (the archimedean "lies over uniquely" of Definition 5.5 (i)
  (d)).

## Deviations

* `HT` records the `D-NF`-bridge `φ^NF_j` only at `V^non` (`HT.phiNF j v`, `v ∈ V^non`); at
  `V^arc` there is no `D`-arrow to lie over, so no condition is imposed (unlike `HT.LiesOverNF`).
  The arrow `D_v → D^⊚` at `V^arc` (IUT I, Ex 4.3 (iii)) is constructed in
  `Theater/NFBridgeArc.lean` (WP-ARC3, at the level of `X_v`, without `β ∈ Aut_ε(D^⊚)`), where
  `psiNFArc` is shown to lie over it uniquely.
* `F^⊚|_v` is the localisation of the model `F^⊚` at the model's archimedean place (`sectInf v`),
  as at `V^non`; it is not transported along `‡D^⊚ ≌ D^⊚` (there is nothing to transport at
  `V^arc`, the space being built from `E_F ⊗ F̄` and `ι`).
-/

noncomputable section

namespace Iut.Multiradial.Theater

open PrimeStrip NumberField

variable {D : InitialThetaData.{0}} (hU : LatticeUniformization) (hW : WeierstrassAnalyticIso)

namespace HT

/-- **`‡ψ^NF_{j,v} : ‡F_{j,v} ⥲ F^⊚|_v`** at `v ∈ V^arc` (IUT I, Example 5.4 (iv)): the full
poly-isomorphism (all isomorphism classes). **The full set by definition.** -/
def psiNFArc (A : HT D) {v : Varc D} (ι : ArcLocEmb D v) (j : JStar D) :
    Set (FArcData.IsoClass ((A.FJ j).arc v).X (fCircLocArc hU hW ι).X) :=
  Set.univ

/-- **`ψ^NF_{j,v}` is nonempty** (proved: both constituents are isomorphic to `F_v`). -/
theorem psiNFArc_nonempty (A : HT D) {v : Varc D} (ι : ArcLocEmb D v) (j : JStar D) :
    (A.psiNFArc hU hW ι j).Nonempty := by
  obtain ⟨f⟩ := ((A.FJ j).arc v).equiv_model
  exact ⟨FArcData.IsoClass.mk (f.trans (fCircLocArcIso hU hW ι).symm), Set.mem_univ _⟩

/-- **`F ↦ D` maps `ψ^NF_{j,v}` bijectively onto the isomorphisms `‡D_{j,v} ≅ E_v(ℂ) ∖ {O}`**
(IUT I, Corollary 5.3 (ii) at `V^arc`, `FArcComp.isoClassToD_bijective`; proved). -/
theorem psiNFArc_toD_bijective (A : HT D) {v : Varc D} (ι : ArcLocEmb D v) (j : JStar D) :
    Set.BijOn FArcData.IsoClass.toD (A.psiNFArc hU hW ι j)
      (Set.univ : Set (((A.FJ j).arc v).X.S.Iso (arcLocSpace hU hW ι))) := by
  have h := FArcComp.isoClassToD_bijective ((A.FJ j).arc v) (fCircLocArc hU hW ι)
  exact ⟨fun _ _ => Set.mem_univ _, h.1.injOn, fun b _ => by
    obtain ⟨a, rfl⟩ := h.2 b
    exact ⟨a, Set.mem_univ _, rfl⟩⟩

end HT

end Iut.Multiradial.Theater
