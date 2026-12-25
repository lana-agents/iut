/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Lattice.BiCoric
import Iut.Multiradial.PrimeStrip.ArcBlack

/-!
# Bi-coricity at `V^arc`: the horizontal part (MR30 Phase I, WP-ARC)

`Lattice/BiCoric.lean` (WP-Λ2) treats the `V^non`-parts of the `D⊢`-prime-strips `n,mD⊢_△`, because
WP-T's `F^{⊢▶×μ}`-strips do not record the `TM^⊢`-objects at `V^arc` (IUT II, Def. 4.9 (v)). This
file adds the `V^arc`-parts, **for the horizontal arrows only**.

## What is constructed, and from which inputs

* **`TriIsoArc D`**: the isomorphisms of the `V^arc`-part of `n,mD⊢_△` (the `TM^⊢`-automorphisms
  of the constituents `D⊢_w = tmModel` of the tautological strip, the same at every vertex,
  **by construction**, as in `TriIso`).
* **`HorizArcElt D`**: an element of the archimedean portion of a horizontal arrow, read with the
  `D⊢_w`-data of IUT II, Def. 4.9 (v): a family of isomorphisms `d_w` of the `TM^⊢`-objects and a
  family of isomorphisms `f_w` of the `F^{⊢▶×μ}`-constituents `blackArcOf D⊢_w` (`ArcBlack.lean`)
  such that `f_w` is the one induced by `d_w` (`blackArcOfMap`, compatible with the Kummer
  surjections `kummerArcN_map`). **Modelling choice:** WP-T's arrows `horiz D a` (sets of
  `SIso`s of the pilot strips) carry only `fBlackArcModel` at `V^arc`, so their elements cannot be
  read on `D⊢_w`; `horizArc D a` is the full poly-isomorphism of these enriched constituents
  (data-free, `Set.univ`, as WP-T's `thetaLink`). It is **not** derived from `horiz D a`.
* **`horizArcVdash L = L.d`**: the induced isomorphism of the `V^arc`-part of `D⊢_△`.
* **`biCoricArc a b`** (`a, b` on one row `m`): composites along horizontal paths of the row
  (`PathArc`). Vertical arrows are **not** included: the mono-analyticisation `D_v ↦ D⊢_v` at
  `V^arc` is defined on objects only (`DArcComp.toVdash`, a chosen point), so the vertical arrows
  induce nothing on `D⊢_w` here.
* **`restrict0Arc f`**: the `V^arc`-part of the isomorphism `n,∘D⊢_0 ⥲ n′,∘D⊢_0` induced by an
  isomorphism of processions (the `V^arc`-component of `Procession.Hom.iso f` at the label `0`).

## Results, and how they hold

* `horizArcVdash_surjective`: a horizontal arrow induces the full poly-isomorphism of the
  `V^arc`-part of `D⊢_△` (IUT II, Cor. 4.10 (iv), last sentence, at `V^arc`). **By construction**
  of `horizArc` (every `TM^⊢`-isomorphism `d` gives the element `(d, blackArcOfMap d)`); the content
  is the functoriality of `blackArcOf` (`ArcBlack.lean`).
* `biCoricArc_eq_univ`: the horizontal bi-coricity poly-isomorphisms at `V^arc` are full.
* `restrict0Arc_etalePicture`, `restrict0Full_etalePicture`: the étale-picture poly-isomorphism
  induces on `n,∘D⊢_0` exactly `biCoric h (n, 0) (n′, 0)` at `V^non` **and**
  `biCoricArc (n, 0) (n′, 0)` at `V^arc`, jointly (every pair is induced by one isomorphism of
  processions). Proved; since all sides are full, the content is the fullness of the horizontal
  arrows (`horizVdash_surjective` at `V^non`, by construction at `V^arc`).
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory PrimeStrip

variable (D : InitialThetaData.{0})

/-- The `TM^⊢`-object of the tautological `D⊢`-strip at `w ∈ V^arc` (`tmModel`). -/
abbrev tauArcT (w : Varc D) : TMVdash := ((DVdashStrip.ofThetaData D).arc w).T

/-- **The isomorphisms of the `V^arc`-part of `n,mD⊢_△`** (the tautological strip at every vertex,
by construction, as `TriIso`). -/
abbrev TriIsoArc : Type := ∀ w : Varc D, (tauArcT D w).Iso (tauArcT D w)

namespace TriIsoArc

variable {D}

theorem iso_ext {X Y : TMVdash} {f g : X.Iso Y} (h : ∀ x, f.e x = g.e x) : f = g := by
  obtain ⟨e, he⟩ := f
  obtain ⟨e', he'⟩ := g
  have : e = e' := ContinuousMulEquiv.ext h
  subst this
  rfl

/-- The identity. -/
def refl : TriIsoArc D := fun _ => TMVdash.Iso.refl _

/-- The composite. -/
def trans (a b : TriIsoArc D) : TriIsoArc D := fun w => (a w).trans (b w)

/-- The inverse. -/
def symm (a : TriIsoArc D) : TriIsoArc D := fun w => (a w).symm

theorem refl_trans (a : TriIsoArc D) : refl.trans a = a :=
  funext fun _ => iso_ext fun _ => rfl

theorem trans_refl (a : TriIsoArc D) : a.trans refl = a :=
  funext fun _ => iso_ext fun _ => rfl

theorem trans_assoc (a b c : TriIsoArc D) : (a.trans b).trans c = a.trans (b.trans c) :=
  funext fun _ => iso_ext fun _ => rfl

theorem trans_symm (a : TriIsoArc D) : a.trans a.symm = refl :=
  funext fun w => iso_ext fun x => (a w).e.symm_apply_apply x

theorem symm_refl : (refl : TriIsoArc D).symm = refl :=
  funext fun _ => iso_ext fun _ => rfl

end TriIsoArc

/-- **An element of the archimedean portion of a horizontal arrow, with its `D⊢_w`-data**
(IUT II, Def. 4.9 (v), Cor. 4.10 (iv)): isomorphisms `d_w` of the `TM^⊢`-objects and isomorphisms
`f_w` of the `F^{⊢▶×μ}`-constituents `blackArcOf D⊢_w` that are induced by them. -/
structure HorizArcElt where
  /-- The isomorphisms of the `TM^⊢`-objects `D⊢_w`. -/
  d : TriIsoArc D
  /-- The isomorphisms of the `F^{⊢▶×μ}`-constituents. -/
  f : ∀ w, (blackArcOf (tauArcT D w)).Iso (blackArcOf (tauArcT D w))
  /-- `f_w` is induced by `d_w` (hence compatible with the Kummer surjections). -/
  compat : ∀ w x, (f w).M x = (blackArcOfMap (d w)).M x

/-- **The archimedean portion of the horizontal arrow at `a`** with its `D⊢`-data: the full
poly-isomorphism (data-free, as WP-T's `thetaLink`; modelling choice, see the module docstring). -/
def horizArc (_a : ℤ × ℤ) : Set (HorizArcElt D) := Set.univ

variable {D}

/-- **The isomorphism of the `V^arc`-part of `D⊢_△` induced by an element of a horizontal
arrow**: its `D⊢_w`-part. -/
def horizArcVdash (L : HorizArcElt D) : TriIsoArc D := L.d

/-- **A horizontal arrow induces the full poly-isomorphism of the `V^arc`-part of `D⊢_△`**
(IUT II, Cor. 4.10 (iv), last sentence, at `V^arc`). **By construction** of `horizArc`: every
`TM^⊢`-isomorphism `d` gives the element `(d, blackArcOfMap d)`. -/
theorem horizArcVdash_surjective (a : ℤ × ℤ) (c : TriIsoArc D) :
    ∃ L ∈ horizArc D a, horizArcVdash L = c :=
  ⟨⟨c, fun w => blackArcOfMap (c w), fun _ _ => rfl⟩, trivial, rfl⟩

/-- **Composites along the horizontal arrows of the row `m`** of the isomorphisms of the
`V^arc`-part of `D⊢_△` they induce (and of their inverses). -/
inductive PathArc (m : ℤ) : ℤ → ℤ → TriIsoArc D → Prop
  | nil (n : ℤ) : PathArc m n n TriIsoArc.refl
  | cons {n k : ℤ} {c : TriIsoArc D} (L : HorizArcElt D) (hL : L ∈ horizArc D (k, m)) :
      PathArc m n k c → PathArc m n (k + 1) (c.trans (horizArcVdash L))
  | consInv {n k : ℤ} {c : TriIsoArc D} (L : HorizArcElt D) (hL : L ∈ horizArc D (k, m)) :
      PathArc m n (k + 1) c → PathArc m n k (c.trans (horizArcVdash L).symm)

/-- **The horizontal bi-coricity poly-isomorphism of the `V^arc`-parts** `n,mD⊢_△ ⥲ n′,mD⊢_△`
(IUT III, Thm. 1.5 (iii), horizontal arrows only). -/
def biCoricArc (m n n' : ℤ) : Set (TriIsoArc D) := {c | PathArc m n n' c}

theorem exists_pathArc (m n n' : ℤ) : ∃ c : TriIsoArc D, PathArc m n n' c := by
  have hx : ∀ k : ℤ, ∃ c : TriIsoArc D, PathArc m n (n + k) c := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨_, by simpa using PathArc.nil (D := D) (m := m) n⟩
    | succ k ih =>
      obtain ⟨c, p⟩ := ih
      obtain ⟨L, hL, -⟩ := horizArcVdash_surjective (D := D) (n + k, m) TriIsoArc.refl
      exact ⟨_, by simpa [add_assoc] using PathArc.cons L hL p⟩
    | pred k ih =>
      obtain ⟨c, p⟩ := ih
      obtain ⟨L, hL, -⟩ := horizArcVdash_surjective (D := D) (n + -(k : ℤ) - 1, m) TriIsoArc.refl
      have e : n + -(k : ℤ) - 1 + 1 = n + -(k : ℤ) := by ring
      rw [← e] at p
      exact ⟨_, by simpa [sub_eq_add_neg, add_assoc] using PathArc.consInv L hL p⟩
  simpa using hx (n' - n)

/-- **The horizontal bi-coricity poly-isomorphisms at `V^arc` are full** (proved from
`horizArcVdash_surjective` and the existence of horizontal paths). -/
theorem biCoricArc_eq_univ (m n n' : ℤ) : biCoricArc (D := D) m n n' = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨c₀, p⟩ := exists_pathArc (D := D) m n n'
  obtain ⟨L₁, hL₁, h₁⟩ := horizArcVdash_surjective (D := D) (n', m) (c₀.symm.trans c)
  obtain ⟨L₂, hL₂, h₂⟩ := horizArcVdash_surjective (D := D) (n', m) TriIsoArc.refl
  have q := PathArc.consInv L₂ hL₂ (PathArc.cons L₁ hL₁ p)
  rw [h₁, h₂, TriIsoArc.symm_refl, TriIsoArc.trans_refl, ← TriIsoArc.trans_assoc,
    TriIsoArc.trans_symm, TriIsoArc.refl_trans] at q
  exact q

/-- **The `V^arc`-part of the isomorphism `n,∘D⊢_0 ⥲ n′,∘D⊢_0` induced by an isomorphism of
processions** (its component at the label `0` of the capsule `S^±_1 = {0}`). -/
def restrict0Arc {n n' : ℤ} (f : coricProc D n ⟶ coricProc D n') : TriIsoArc D :=
  (Procession.Hom.iso f (capsule0 D) (label0 D)).hom.2

/-- **Every pair (`V^non`-part, `V^arc`-part) of isomorphisms of `n,∘D⊢_0` is induced by one
isomorphism of processions** (the one that is this isomorphism at every component). -/
theorem restrict0Full_surjective (n n' : ℤ) (c : TriIso D) (c' : TriIsoArc D) :
    ∃ f : coricProc D n ⟶ coricProc D n', restrict0 f = c ∧ restrict0Arc f = c' := by
  let g : DVdashStrip.ofThetaData D ⟶ DVdashStrip.ofThetaData D :=
    (show (DVdashStrip.ofThetaData D).IsoClass (DVdashStrip.ofThetaData D) from (c, c'))
  let f : Procession.Hom (coricProc D n) (coricProc D n') :=
    ⟨fun _ => Equiv.refl _, fun _ _ => (Groupoid.isoEquivHom _ _).symm g⟩
  exact ⟨f, rfl, rfl⟩

/-- **IUT III, Thm. 3.11 (i), last clause, at the `V^arc`-parts (horizontal bi-coricity)**: the
étale-picture poly-isomorphism induces on the `V^arc`-part of `n,∘D⊢_0` exactly
`biCoricArc 0 n n′`. Proved from `biCoricArc_eq_univ` and `restrict0Full_surjective`. -/
theorem restrict0Arc_etalePicture (n n' : ℤ) :
    restrict0Arc '' etalePicture D n n' = biCoricArc 0 n n' := by
  rw [biCoricArc_eq_univ]
  exact Set.eq_univ_of_forall fun c' =>
    let ⟨f, _, hf⟩ := restrict0Full_surjective n n' TriIso.refl c'
    ⟨f, Set.mem_univ _, hf⟩

/-- **IUT III, Thm. 3.11 (i), last clause, for the whole `D⊢`-prime-strip `n,∘D⊢_0`**
(`V^non` with the bi-coricity of WP-Λ2, `V^arc` with the horizontal bi-coricity above): the
étale-picture poly-isomorphism induces on `n,∘D⊢_0` exactly the pairs in
`biCoric h (n, 0) (n′, 0) ×ˢ biCoricArc 0 n n′`. Proved (joint surjectivity of the restriction,
fullness of both bi-coricity poly-isomorphisms). -/
theorem restrict0Full_etalePicture (h : Phase1StripHyp D) (n n' : ℤ) :
    (fun f => (restrict0 f, restrict0Arc f)) '' etalePicture D n n' =
      biCoric h (n, 0) (n', 0) ×ˢ biCoricArc 0 n n' := by
  rw [biCoric_eq_univ, biCoricArc_eq_univ, Set.univ_prod_univ]
  exact Set.eq_univ_of_forall fun ⟨c, c'⟩ =>
    let ⟨f, hf, hf'⟩ := restrict0Full_surjective n n' c c'
    ⟨f, Set.mem_univ _, Prod.ext hf hf'⟩

end Iut.Multiradial
