/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Theater.NFBridgePsiArc

/-!
# The archimedean `D-NF` arrow `D_v → D^⊚` and the lying-over of `ψ^NF` at `V^arc` (WP-ARC3)

IUT I, Example 4.3 (iii) (`references/iut1.txt` l.6053–6068): "Let `v ∈ V^arc`. Thus, [cf. Example
3.4, (i)] we have a tautological morphism `D_v = X_v → C(D^⊚, v)`, hence a morphism
`φ^NF_{•,v} : D_v → D^⊚` [cf. Definition 4.1, (v)]. Write `φ^NF_v : D_v → D^⊚` for the poly-morphism
given by the collection of morphisms `D_v → D^⊚` of the form `β ∘ φ^NF_{•,v} ∘ α` — where
`α ∈ Aut(D_v) ≅ Aut(X_v)` [cf. [AbsTopIII], Corollary 2.3]; `β ∈ Aut_ε(D^⊚) ≅ Aut_ε(C_K)`."
Definition 4.1 (v) (l.5894–5912): "if `U` is an arbitrary Aut-holomorphic orbispace, then let us
define a morphism `U → †D^⊚` to be a morphism of Aut-holomorphic orbispaces `U → C(†D^⊚, w)` for
some `w ∈ V(†D^⊚)^arc`". Definition 5.5 (i) (d) (l.9290–9293): "`‡ψ^NF_⋇` is a poly-morphism that
lifts [uniquely! — cf. Corollary 5.3, (ii)] a poly-morphism `‡φ^NF_⋇ : ‡D_J → ‡D^⊚` such that
`‡φ^NF_⋇` forms a `D-NF`-bridge".

`Theater/NFBridgePsiArc.lean` (WP-ARC2) has `ψ^NF` at `V^arc` (the full poly-isomorphism onto
`F^⊚|_v`) but no `D`-arrow for it to lie over. This file supplies the `D`-arrow.

## What is constructed, and from which inputs

Fix `v ∈ V^arc` and an embedding `ι ∈ ArcLocEmb D v` (`F̄ ↪ ℂ` over `σ_v`; it plays the role of the
archimedean valuation `w ∈ V(D^⊚)^arc` of Def 4.1 (v)). Under `LatticeUniformization` (`hU`) and
`WeierstrassAnalyticIso` (`hW`), WP-ARC2's `arcLocSpace hU hW ι` is the Aut-holomorphic space of
`F^⊚|_v`: the affine points of `(E_F ⊗ F̄) ⊗_ι ℂ` with the analytic structure of `ℂ²`.

* **`ArcNFMor X ι`**: a morphism `X → D^⊚` (Def 4.1 (v)) for an Aut-holomorphic space `X`, with
  target the localisation at `ι`: an isomorphism of Aut-holomorphic spaces
  `X ≅ arcLocSpace hU hW ι`.
  **Deviation:** the paper's target `C(D^⊚, w)` is the orbispace of `C_v = X_v / {±1}`, and the
  tautological morphism `X_v → C_v` has degree `2`; here the target is the `X_v`-level space (the
  orbispaces of `C_v` are not formalised; caveat H5), so the morphisms are isomorphisms.
* **`phiNFArcDot hU hW ι : D_v → D^⊚`**: the tautological morphism `φ^NF_{•,v}`, the inverse of
  WP-ARC2's `arcLocSpaceIso` (the Weierstrass map `E_{Λ_v} → E_v(ℂ) ∖ {O}`). **Uses** `hU`, `hW`
  (through `arcLocSpaceIso`), the curve `E_F ⊗ F̄` and `ι`; nothing else.
* **`phiNFArc hU hW ι`**: the poly-morphism `φ^NF_v = {φ^NF_{•,v} ∘ α | α ∈ Aut(D_v)}`. **Not
  done:**
  the post-composition with `β ∈ Aut_ε(D^⊚)`, which changes the valuation `w` (the localisations at
  the other `δ`-valuations of the `Aut_ε(C_K)`-orbit are not built). So `phiNFArc` is the part of
  `φ^NF_v` with target the localisation at `ι`.
* **`HT.phiNFArcJ A hU hW ι j`**: the `D-NF` arrow at `(j, v)` of an `HT` `A`: the composites
  `‡D_{j,v} ⥲ D_v → D^⊚` with all isomorphisms `‡D_{j,v} ≅ D_v` (the tautological strip `D_j` of
  IUT I, Ex 4.3 (iv), is a copy of `{D_v}`; any isomorphism `D_1 ≅ D_j` is allowed there). `HT`
  records `φ^NF_j` only at `V^non`; this is the archimedean part, built from the model, as
  `HT.ofThetaData`
  builds `φ^NF_j` at `V^non` from the model bridges.

## Results, and how they hold

* `phiNFArc_eq_univ`, `HT.phiNFArcJ_eq_univ`: both poly-morphisms are **full** (all isomorphisms
  onto `arcLocSpace hU hW ι`). Proved, but formal: `φ^NF_{•,v}` is an isomorphism, and `α`
  (resp. `γ`) ranges over all automorphisms (resp. isomorphisms).
* **`HT.psiNFArc_liesOver`** (Def 5.5 (i) (d) at `V^arc`, "lifts"): `F ↦ D` maps WP-ARC2's
  `ψ^NF_{j,v}`
  **onto** `φ^NF_{j,v}`. Proved from `HT.psiNFArc_toD_bijective` (IUT I, Cor. 5.3 (ii) at `V^arc`,
  proved in `ArcRigid.lean`, `ArcCor53.lean`) and `HT.phiNFArcJ_eq_univ`.
* **`HT.psiNFArc_liesOver_unique`** ("lifts uniquely"): over every member of `φ^NF_{j,v}` lies
  **exactly one** member of `ψ^NF_{j,v}` (proved, Cor. 5.3 (ii) at `V^arc`).
* **`HT.psiNFArc_eq_liesOver`**: the members of `ψ^NF_{j,v}` are exactly the classes whose `D`-part
  lies in `φ^NF_{j,v}`. Since `φ^NF_{j,v}` is full, this condition is **vacuous**: it says that the
  full
  `ψ^NF_{j,v}` of WP-ARC2 (full **by definition**) is the lift of `φ^NF_{j,v}`.

## Not done

* `β ∈ Aut_ε(D^⊚)` and the other archimedean valuations (see above); [AbsTopIII] Cor 2.8, 2.9 (the
  paper's route, from `π₁(D^⊚)`).
* `φ^NF_{j,v}` for `j ≠ 1` through the `F_ℓ^⋇`-poly-action on `D^⊚` (Ex 4.3 (iv)); here every label
  gets the same set (which is full, so the poly-action could only permute it).
* Recording `φ^NF_j` at `V^arc` in the structure `HT` (it would change `HT` and every file built on
  it).
-/

noncomputable section

namespace Iut.Multiradial.Theater

open PrimeStrip NumberField

variable {D : InitialThetaData.{0}} (hU : LatticeUniformization) (hW : WeierstrassAnalyticIso)

/-- **A morphism `X → D^⊚` at `v ∈ V^arc` with target the localisation at `ι`** (IUT I,
Definition 4.1 (v), at the level of `X_v`, see the module docstring): an isomorphism of
Aut-holomorphic spaces `X ≅ arcLocSpace hU hW ι`. -/
abbrev ArcNFMor (X : EllSp) {v : Varc D} (ι : ArcLocEmb D v) : Type :=
  X.Iso (arcLocSpace hU hW ι)

/-- **The tautological morphism `φ^NF_{•,v} : D_v → D^⊚`** at `v ∈ V^arc` (IUT I, Example 4.3
(iii)):
`D_v = E_{Λ_v} → E_v(ℂ) ∖ {O}`, the inverse of `arcLocSpaceIso` (the Weierstrass map). Uses `hU`,
`hW`. -/
def phiNFArcDot {v : Varc D} (ι : ArcLocEmb D v) : ArcNFMor hU hW (ellModel (lamV D v)) ι :=
  (arcLocSpaceIso hU hW ι).symm

/-- **The poly-morphism `φ^NF_v : D_v → D^⊚`** at `v ∈ V^arc`, target the localisation at `ι`
(IUT I, Example 4.3 (iii), without `β`): the composites `φ^NF_{•,v} ∘ α`, `α ∈ Aut(D_v)`. -/
def phiNFArc {v : Varc D} (ι : ArcLocEmb D v) : Set (ArcNFMor hU hW (ellModel (lamV D v)) ι) :=
  {f | ∃ α : (ellModel (lamV D v)).Iso (ellModel (lamV D v)), f = α.trans (phiNFArcDot hU hW ι)}

lemma EllSp.Iso.symm_trans_cancel {S T U : EllSp} (f : S.Iso U) (g : T.Iso U) :
    (f.trans g.symm).trans g = f :=
  EllSp.Iso.ext' (Homeomorph.ext fun x => g.e.apply_symm_apply (f.e x))

/-- **`φ^NF_v` is full** (all isomorphisms `D_v ≅ arcLocSpace`; proved, formal: `φ^NF_{•,v}` is an
isomorphism and `α` ranges over all automorphisms of `D_v`). -/
theorem phiNFArc_eq_univ {v : Varc D} (ι : ArcLocEmb D v) : phiNFArc hU hW ι = Set.univ :=
  Set.eq_univ_of_forall fun f =>
    ⟨f.trans (phiNFArcDot hU hW ι).symm, (EllSp.Iso.symm_trans_cancel _ _).symm⟩

namespace HT

/-- **The `D-NF` arrow `φ^NF_{j,v} : ‡D_{j,v} → D^⊚`** of an `HT` `A` at `v ∈ V^arc` (IUT I, Example
4.3 (iii), (iv), target the localisation at `ι`): the composites of an isomorphism
`‡D_{j,v} ≅ D_v` with a member of `φ^NF_v`. -/
def phiNFArcJ (A : HT D) {v : Varc D} (ι : ArcLocEmb D v) (j : JStar D) :
    Set (ArcNFMor hU hW ((A.FJ j).arc v).X.S ι) :=
  {f | ∃ γ : ((A.FJ j).arc v).X.S.Iso (ellModel (lamV D v)), ∃ g ∈ phiNFArc hU hW ι,
    f = γ.trans g}

/-- **`φ^NF_{j,v}` is full** (proved, formal: `γ` ranges over all isomorphisms). -/
theorem phiNFArcJ_eq_univ (A : HT D) {v : Varc D} (ι : ArcLocEmb D v) (j : JStar D) :
    A.phiNFArcJ hU hW ι j = Set.univ :=
  Set.eq_univ_of_forall fun f =>
    ⟨f.trans (phiNFArcDot hU hW ι).symm, phiNFArcDot hU hW ι, ⟨EllSp.Iso.refl _,
      EllSp.Iso.ext' (Homeomorph.ext fun _ => rfl)⟩, (EllSp.Iso.symm_trans_cancel _ _).symm⟩

/-- **`ψ^NF_{j,v}` lies over `φ^NF_{j,v}`** (IUT I, Definition 5.5 (i) (d) at `V^arc`, "lifts"):
`F ↦ D` maps `ψ^NF_{j,v}` onto `φ^NF_{j,v}`. Proved from IUT I, Cor. 5.3 (ii) at `V^arc`
(`psiNFArc_toD_bijective`) and `phiNFArcJ_eq_univ`. -/
theorem psiNFArc_liesOver (A : HT D) {v : Varc D} (ι : ArcLocEmb D v) (j : JStar D) :
    FArcData.IsoClass.toD '' A.psiNFArc hU hW ι j = A.phiNFArcJ hU hW ι j := by
  rw [phiNFArcJ_eq_univ, (A.psiNFArc_toD_bijective hU hW ι j).image_eq]

/-- **The lift is unique** (IUT I, Definition 5.5 (i) (d): "lifts [uniquely! — cf. Corollary 5.3,
(ii)]"): over every member of `φ^NF_{j,v}` lies exactly one member of `ψ^NF_{j,v}` (proved). -/
theorem psiNFArc_liesOver_unique (A : HT D) {v : Varc D} (ι : ArcLocEmb D v) (j : JStar D)
    (f : ArcNFMor hU hW ((A.FJ j).arc v).X.S ι) (hf : f ∈ A.phiNFArcJ hU hW ι j) :
    ∃! a, a ∈ A.psiNFArc hU hW ι j ∧ FArcData.IsoClass.toD a = f := by
  rw [← psiNFArc_liesOver] at hf
  obtain ⟨a, ha, rfl⟩ := hf
  exact ⟨a, ⟨ha, rfl⟩, fun b hb =>
    (A.psiNFArc_toD_bijective hU hW ι j).injOn hb.1 ha hb.2⟩

/-- **`ψ^NF_{j,v}` is the lift of `φ^NF_{j,v}`**: its members are exactly the classes whose `D`-part
lies in `φ^NF_{j,v}` (proved). The condition is vacuous, since `φ^NF_{j,v}` is full
(`phiNFArcJ_eq_univ`); `ψ^NF_{j,v}` is full **by definition** (WP-ARC2). -/
theorem psiNFArc_eq_liesOver (A : HT D) {v : Varc D} (ι : ArcLocEmb D v) (j : JStar D) :
    A.psiNFArc hU hW ι j = {a : FArcData.IsoClass ((A.FJ j).arc v).X (fCircLocArc hU hW ι).X |
      FArcData.IsoClass.toD a ∈ A.phiNFArcJ hU hW ι j} := by
  rw [phiNFArcJ_eq_univ]
  rfl

end HT

end Iut.Multiradial.Theater
