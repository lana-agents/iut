/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Lattice.BiCoric
import Iut.Multiradial.PrimeStrip.ArcBlack
import Iut.Multiradial.PrimeStrip.ArcLogShell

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
  (`PathArc`). Vertical arrows are **not** included here; WP-ARC3 (`Lattice/BiCoricArcVert.lean`)
  adds them (`vertArcVdash`, the mono-analyticisation of the `D`-isomorphism a log-link lies over)
  and the bi-coricity `biCoricAll` of the whole strips, which replaces `restrict0Full_etalePicture`
  in `thm311_i`.
* **`restrict0Arc f`**: the `V^arc`-part of the isomorphism `n,∘D⊢_0 ⥲ n′,∘D⊢_0` induced by an
  isomorphism of processions (the `V^arc`-component of `Procession.Hom.iso f` at the label `0`).

## Results, and how they hold

* `units_map_eq_or`, `fmuArcInduced_eq_or`: through the archimedean Kummer isomorphism
  `kumArc : (O^▷_ℂ)^×/(torsion) ≅ S¹/μ_∞`, an element of a horizontal arrow induces `x ↦ x^{±1}` on
  `O^{×μ}_ℂ` (proved, from WP-A2's classification of the automorphisms of `O^▷_ℂ` on the units).
* `fmuArcInduced_not_full` (IUT III, Thm. 1.5 (iii), Thm. 3.11 (iii)(a) at `V^arc`,
  `F^{⊢×μ}`-level): these are not all automorphisms of `S¹/μ_∞` (squaring is not induced; proved,
  using that `exp(2π√2)` has infinite order). Archimedean analogue of WP-iii's
  `fmuInduced_not_full`.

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

/-! ### The `F^{⊢×μ}`-level at `V^arc` (IUT III, Thm. 1.5 (iii), Thm. 3.11 (iii)(a)) -/

section Fmu

open Iut.Frobenioid.Angular

/-- **Every automorphism of the topological monoid `O^▷_ℂ` acts on the units as `u ↦ u^{±1}`**
(proved, from WP-A2's `OneParam.map_eq_or`). -/
theorem units_map_eq_or (e : orhdC ≃ₜ* orhdC) :
    (∀ u : (orhdC)ˣ, Units.map (e : orhdC →* orhdC) u = u) ∨
      ∀ u : (orhdC)ˣ, Units.map (e : orhdC →* orhdC) u = u⁻¹ := by
  have hs : ∀ u : (orhdC)ˣ, ∃ t : ℝ, circleUnit (Circle.exp t) = u := fun u =>
    let ⟨t, ht⟩ := Circle.exp_surjective (unitCircle u)
    ⟨t, by rw [ht, circleUnit_unitCircle]⟩
  have hinv : ∀ c : Circle, circleUnit c⁻¹ = (circleUnit c)⁻¹ := fun c =>
    eq_inv_of_mul_eq_one_left (by
      rw [← circleUnit_mul, inv_mul_cancel]; exact circleUnit_eq_one.2 rfl)
  rcases OneParam.map_eq_or e with h | h
  · refine Or.inl fun u => ?_
    obtain ⟨t, rfl⟩ := hs u
    have := congrArg (fun φ : OneParam orhdC => φ.toFun t) (h (OneParam.ofReal 1))
    simpa [OneParam.map, OneParam.ofReal] using this
  · refine Or.inr fun u => ?_
    obtain ⟨t, rfl⟩ := hs u
    have := congrArg (fun φ : OneParam orhdC => φ.toFun t) (h (OneParam.ofReal 1))
    simp only [OneParam.map, OneParam.ofReal, OneParam.neg_toFun, one_mul, Circle.exp_neg] at this
    rw [this, hinv]

/-- **The archimedean Kummer isomorphism** `O^{×μ}(D⊢_w) = (O^▷_ℂ)^×/(torsion) ≅ S¹/μ_∞ = O^{×μ}_ℂ`
of the tautological strip (the unit part of `blackArcOfModel`). -/
def kumArc : oxMuT tmModel ≃* OxMuArc :=
  QuotientGroup.congr _ _ unitsOrhdCircle (MulEquiv.map_torsion _)

/-- The class of a unit of `O^▷_ℂ` in `O^{×μ}(D⊢_w) = (O^▷_ℂ)^×/(torsion)`. -/
abbrev mkArc (u : (orhdC)ˣ) : oxMuT tmModel := QuotientGroup.mk u

/-- **The automorphism of `O^{×μ}_ℂ` induced by an element of a horizontal arrow at `w ∈ V^arc`**,
read through the Kummer isomorphisms `kumArc` on both sides (the archimedean analogue of
`fmuInduced`, `Kummer/ThetaLink.lean`). -/
def fmuArcInduced (L : HorizArcElt D) (w : Varc D) : OxMuArc ≃* OxMuArc :=
  (kumArc.symm.trans (oxMuIso (L.d w))).trans kumArc

/-- **The induced automorphisms are `x ↦ x^{±1}`** (proved, from `units_map_eq_or`). -/
theorem fmuArcInduced_eq_or (L : HorizArcElt D) (w : Varc D) :
    (∀ x, fmuArcInduced L w x = x) ∨ ∀ x, fmuArcInduced L w x = x⁻¹ := by
  have key : ∀ u : (orhdC)ˣ, fmuArcInduced L w (kumArc (mkArc u)) =
      kumArc (mkArc (unitsIso (L.d w) u)) := fun u => by
    simp only [fmuArcInduced, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rfl
  have hs : ∀ x : OxMuArc, ∃ u : (orhdC)ˣ, kumArc (mkArc u) = x := by
    intro x
    obtain ⟨y, rfl⟩ := kumArc.surjective x
    induction y using QuotientGroup.induction_on with
    | H u => exact ⟨u, rfl⟩
  rcases units_map_eq_or (L.d w).e with h | h
  · refine Or.inl fun x => ?_
    obtain ⟨u, rfl⟩ := hs x
    exact (key u).trans (congrArg (fun v => kumArc (mkArc v)) (h u))
  · refine Or.inr fun x => ?_
    obtain ⟨u, rfl⟩ := hs x
    refine (key u).trans ((congrArg (fun v => kumArc (mkArc v)) (h u)).trans ?_)
    change kumArc (QuotientGroup.mk u⁻¹) = (kumArc (QuotientGroup.mk u))⁻¹
    rw [QuotientGroup.mk_inv, map_inv]

/-- `exp(2π√2) ∈ S¹` has infinite order. -/
theorem circleExp_sqrt_two_pow_ne_one (m : ℕ) (hm : 0 < m) :
    Circle.exp (√2 * (2 * Real.pi)) ^ m ≠ 1 := by
  rw [← Circle.exp_natCast_mul]
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have h2 : (m : ℝ) * √2 = n := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    apply mul_right_cancel₀ hpi
    rw [← hn]; ring
  exact (irrational_sqrt_two.natCast_mul hm.ne').ne_int n h2

/-- The class of `exp(2π√2)` in `S¹/μ_∞`. -/
def xSqrtTwo : OxMuArc := (Circle.exp (√2 * (2 * Real.pi)) : OxMuArc)

theorem xSqrtTwo_pow_ne_one (k : ℕ) (hk : 0 < k) : xSqrtTwo ^ k ≠ 1 := by
  intro h
  rw [xSqrtTwo, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, CommGroup.mem_torsion,
    isOfFinOrder_iff_pow_eq_one] at h
  obtain ⟨m, hm, hm1⟩ := h
  rw [← pow_mul] at hm1
  exact circleExp_sqrt_two_pow_ne_one _ (Nat.mul_pos hk hm) hm1

/-- **Squaring is an automorphism of `S¹/μ_∞`** (`S¹` is divisible; the quotient is
torsion-free). -/
def sqArc : OxMuArc ≃* OxMuArc :=
  MulEquiv.ofBijective (powMonoidHom 2)
    ⟨(injective_iff_map_eq_one _).2 fun x hx => by
      induction x using QuotientGroup.induction_on with
      | H u =>
        change ((u : OxMuArc)) ^ 2 = 1 at hx
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, CommGroup.mem_torsion,
          isOfFinOrder_iff_pow_eq_one] at hx
        obtain ⟨m, hm, hm1⟩ := hx
        rw [← pow_mul] at hm1
        rw [QuotientGroup.eq_one_iff, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
        exact ⟨2 * m, by omega, hm1⟩,
    fun x => by
      induction x using QuotientGroup.induction_on with
      | H u =>
        obtain ⟨t, rfl⟩ := Circle.exp_surjective u
        refine ⟨(Circle.exp (t / 2) : OxMuArc), ?_⟩
        change ((Circle.exp (t / 2) : OxMuArc)) ^ 2 = _
        rw [← QuotientGroup.mk_pow, ← Circle.exp_natCast_mul]
        congr 2
        push_cast
        ring⟩

/-- **IUT III, Thm. 1.5 (iii) / Thm. 3.11 (iii)(a) at `V^arc`, `F^{⊢×μ}`-level**: the
automorphisms of `O^{×μ}_ℂ` induced by the horizontal arrows are **not** the full
poly-isomorphism: squaring is an automorphism of `S¹/μ_∞` that no element induces (proved; the
induced ones are `x ↦ x^{±1}`, `fmuArcInduced_eq_or`). This is the archimedean analogue of
`fmuInduced_not_full` (`V^non`, WP-iii); as there, the `D⊢`-level is full
(`horizArcVdash_surjective`) while the `F^{⊢×μ}`-level is "strictly smaller" than the full
poly-isomorphism of the unit groups. -/
theorem fmuArcInduced_not_full : ∃ σ : OxMuArc ≃* OxMuArc, ∀ (L : HorizArcElt D) (w : Varc D),
    fmuArcInduced L w ≠ σ := by
  refine ⟨sqArc, fun L w hL => ?_⟩
  have hx : sqArc xSqrtTwo = xSqrtTwo ^ 2 := rfl
  rcases fmuArcInduced_eq_or L w with h | h
  · have h1 := h xSqrtTwo
    rw [hL, hx] at h1
    apply xSqrtTwo_pow_ne_one 1 one_pos
    rw [pow_one]
    have h2 : xSqrtTwo ^ 2 * xSqrtTwo⁻¹ = xSqrtTwo * xSqrtTwo⁻¹ := by rw [h1]
    rwa [pow_two, mul_assoc, mul_inv_cancel, mul_one] at h2
  · have h1 := h xSqrtTwo
    rw [hL, hx] at h1
    apply xSqrtTwo_pow_ne_one 3 (by norm_num)
    rw [pow_succ, h1, inv_mul_cancel]

end Fmu

end Iut.Multiradial
