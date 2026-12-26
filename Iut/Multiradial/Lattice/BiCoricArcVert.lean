/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Lattice.BiCoricArc

/-!
# Bi-coricity at `V^arc` with the vertical arrows (MR30 Phase I, WP-ARC3)

`Lattice/BiCoricArc.lean` (WP-ARC) has the `V^arc`-parts of the bi-coricity poly-isomorphisms
`n,mD⊢_△ ⥲ n′,mD⊢_△` for the **horizontal** arrows only. This file adds the **vertical** arrows
(the log-links of WP-Λ's lattice) at `V^arc`, and the bi-coricity of the whole `D⊢`-prime-strips
along arbitrary paths of the lattice.

IUT III, Theorem 1.5 (iii) (`references/iut3.txt`, l.2818–2840): "the poly-isomorphisms of (i)
[…], (ii) induce, respectively, poly-isomorphisms of `F⊢×μ`-prime-strips
`… ⥲ F⊢×μ_△(n,mD_≻) ⥲ F⊢×μ_△(n,m+1D_≻) ⥲ …`, `… ⥲ F⊢×μ_△(n,mD⊢_△) ⥲ F⊢×μ_△(n+1,mD⊢_△) ⥲ …`
— where we note that […] the collection of isomorphisms that constitute the poly-isomorphisms of
`F⊢×μ`-prime-strips of the first line of the display is, in general, strictly smaller than the
collection of isomorphisms that constitute the poly-isomorphisms of `F⊢×μ`-prime-strips of the
second line of the display […]. In particular, by composing these isomorphisms, one obtains
poly-isomorphisms of `F⊢×μ`-prime-strips `F⊢×μ_△(n,mD⊢_△) ⥲ F⊢×μ_△(n′,m′D⊢_△)` for arbitrary
`n′, m′ ∈ ℤ`." Here everything is at the level of the `D⊢`-prime-strips, as in WP-Λ2.

## What is constructed, and from which inputs

* **`vertArcD L w`**: the isomorphism of Aut-holomorphic spaces `D_w ⥲ D_w` (`w ∈ V^arc`) that an
  element `L` of a vertical arrow lies over: the `V^arc`-component of the class `Ξ_>` of
  isomorphisms `†D_> ⥲ ‡D_>` of `L` (`HTLogLink.toD`, IUT III, Prop. 1.3 (ii); a projection **by
  definition**). The `D`-prime-strip of every vertex is the tautological one, so `D_w = E_{Λ_w}`
  (`ellModel (lamV D w)`) on the nose.
* **`vertArcVdash L`**: its mono-analyticisation, read on the `V^arc`-part of `n,mD⊢_△`
  (`TriIsoArc D`, whose constituents are `tmModel = (O^▷_ℂ, (0, 1])`): the automorphism `c ∈ {id,
  conj}` of `(O^▷_ℂ, (0, 1])` induced by `vertArcD L w` on `A_{D_w}` (`ellConj`, WP-H2c), where
  `A_{D_w}` is read in `ℂ` through the identity of `E_{Λ_w}` (`isIso_refl_model`). This is IUT I,
  Example 3.4 (ii) ("`D⊢_v` [is] the object of `TM⊢` determined by `A_{D_v}`") applied to
  isomorphisms; the same construction as `FArcData.Iso.vdashTM` for `F`-strips. It **depends on `L`
  only through `vertArcD L`**, and on no choice: the point at which `A_{D_w}` is formed does not
  matter (`vertArcVdash_apply`, from `ellConj_indep`).
* **`StepAll`, `PathAll`, `biCoricAll h a b`**: the bi-coricity poly-isomorphism of the **whole**
  `D⊢`-prime-strips (`V^non`-part, `V^arc`-part) `n,mD⊢_△ ⥲ n′,m′D⊢_△`: composites, along paths of
  the lattice from `a` to `b`, of the pairs induced by the arrows. A vertical step uses **one**
  element `L` of the vertical arrow for both parts (`vertVdash h L`, WP-Λ2, and `vertArcVdash L`).
  A horizontal step uses an element `L` of WP-T's `horiz D a` at `V^non` and an element `L'` of
  WP-ARC's `horizArc D a` at `V^arc`; these are independent, because WP-T's arrows do not record
  `D⊢_w` (the modelling choice of `BiCoricArc.lean`: `horizArc := Set.univ`).

## Results, and how they hold

* `vertArcVdash_id_or_conj` (proved): each component of `vertArcVdash L` is the identity or the
  complex conjugation of `O^▷_ℂ`.
* `vertArcVdash_image` (under `h`): the pairs (`V^non`-part, `V^arc`-part) induced by a vertical
  arrow are exactly the mono-analyticisations of **all** isomorphisms of `D`-prime-strips
  `n,mD_> ⥲ n,m+1D_>`. From `vertCoric` (IUT I, Cor. 5.3 (ii) for genuine `F`-prime-strips, under
  `h`) and `HTLogLink.toD`.
* `vertArcVdash_ne_tmSq` (proved): the vertical arrows do **not** induce the automorphism
  `z ↦ z · |z|` of `(O^▷_ℂ, (0, 1])` (`tmSq`, an isomorphism in `TM⊢`: it is `x ↦ x²` on the
  factor `(0, 1]` and the identity on `S¹`), while the horizontal arrows induce it
  (`horizArcVdash_surjective`). This is the `D⊢`-level, archimedean analogue of the "strictly
  smaller" of Thm. 1.5 (iii) (which the paper states for `F⊢×μ`-strips and non-scheme-theoretic
  automorphisms of `G_v`; not formalised at `V^non`). The fullness of the horizontal side holds
  **by construction** of `horizArc` (WP-ARC).
* `biCoricAll_eq_univ` (under `h`): the bi-coricity poly-isomorphisms of the whole `D⊢`-prime-strips
  are full. Proved from `horizVdash_surjective` (WP-Λ2, proved), `horizArcVdash_surjective` (**by
  construction**) and the existence of paths (vertical steps exist by `vert_nonempty`, under `h`).
  As at `V^non`, the vertical arrows enter only through the existence of paths: one horizontal
  step already induces every pair.
* `restrictAll_etalePicture` (IUT III, Thm. 3.11 (i), last clause, for the whole `D⊢`-prime-strip
  `n,∘D⊢_0`, with **vertical and horizontal** arrows): the étale-picture poly-isomorphism induces
  exactly `biCoricAll h (n, 0) (n′, 0)`. Proved; both sides are full, so the content is the
  fullness of the horizontal arrows. This replaces WP-ARC's `restrict0Full_etalePicture` (horizontal
  arrows only at `V^arc`) in `thm311_i`.

## Not done

* The `F⊢×μ`-level of Thm. 1.5 (iii) at `V^arc` for the vertical arrows (WP-ARC has the
  horizontal one, `fmuArcInduced_not_full`).
* The identification of the reading of `A_{D_w}` through the identity of `E_{Λ_w}` with WP-H2c's
  object-level mono-analyticisation `DArcComp.toVdash` (which uses a chosen point and a chosen
  isomorphism with `E_Λ`, `TMVdash.ofEllSpIso`). The paper's route through `Ψ_cns(n,mD_≻)` and
  `F⊢_△(n,mD_≻) ≅ F⊢_>(n,mD_>)` is replaced, as at `V^non` (`vdashTaut`), by the `D_>`-side.
* `D_w` is `E_{Λ_w}` up to isomorphism, not the Aut-holomorphic orbispace of `X_v` (caveat H5 of
  `Plans/MR30Phase1.md`, partly lifted by WP-ARC).
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory Iut.Frobenioid PrimeStrip Theater ThetaLink

variable {D : InitialThetaData.{0}}

/-! ### The vertical arrows at `V^arc` -/

/-- **The isomorphism `D_w ⥲ D_w` of Aut-holomorphic spaces that an element `L` of a vertical arrow
lies over** at `w ∈ V^arc`: the `V^arc`-component of `(HTLogLink.toD L).1 : †D_> ⥲ ‡D_>` (IUT III,
Prop. 1.3 (ii)). The `D`-prime-strips of the vertices are the tautological one, so this is an
automorphism of `E_{Λ_w}`. -/
def vertArcD {a : ℤ × ℤ} (L : HTLogLink (ht D a) (ht D (a.1, a.2 + 1))) (w : Varc D) :
    (ellModel (lamV D w)).Iso (ellModel (lamV D w)) :=
  (HTLogLink.toD L).1.2 w

/-- **The automorphism of `D⊢_w = (O^▷_ℂ, (0, 1])` induced by an automorphism `S` of
`D_w = E_{Λ_w}`** (IUT I, Example 3.4 (ii), on isomorphisms): `z ↦ c(z)`, `c ∈ {id, conj}` the
automorphism of `A_{D_w} ≅ ℂ` induced by `S` (`ellConj`, at the point `ptE`; it does not depend on
the point, `ellConj_indep`). -/
def arcVdashOfD {w : Varc D} (S : (ellModel (lamV D w)).Iso (ellModel (lamV D w))) :
    (tauArcT D w).Iso (tauArcT D w) :=
  tmIsoOfConj (ellConj S ptE) (ellConj_eq _ _)

/-- **The isomorphism of the `V^arc`-part of `n,mD⊢_△` induced by an element `L` of a vertical
arrow** (IUT III, Thm. 1.5 (iii), first line of the fifth display, at the level of
`D⊢`-prime-strips; `V^arc`-part): the mono-analyticisation `arcVdashOfD` of `vertArcD L`. Depends
on `L` only through `vertArcD L`. -/
def vertArcVdash {a : ℤ × ℤ} (L : HTLogLink (ht D a) (ht D (a.1, a.2 + 1))) : TriIsoArc D :=
  fun w => arcVdashOfD (vertArcD L w)

/-- **No choice of point**: at every point `p` of `E_{Λ_w}`, `vertArcVdash L w` is the
automorphism of `A_{D_w, p} ≅ ℂ` induced by `vertArcD L w` (proved, `ellConj_indep`). -/
theorem vertArcVdash_apply {a : ℤ × ℤ} (L : HTLogLink (ht D a) (ht D (a.1, a.2 + 1)))
    (w : Varc D) (p : (ellModel (lamV D w)).X) (z : Angular.orhdC) :
    tmCoord ((vertArcVdash L w).e z) = ellConj (vertArcD L w) p z := by
  change ellConj (vertArcD L w) ptE z = _
  rw [ellConj_indep]

/-- **The induced automorphisms of `D⊢_w` are the identity or the complex conjugation** (proved,
`ellConj_eq`). -/
theorem vertArcVdash_id_or_conj {a : ℤ × ℤ} (L : HTLogLink (ht D a) (ht D (a.1, a.2 + 1)))
    (w : Varc D) :
    (∀ z : Angular.orhdC, tmCoord ((vertArcVdash L w).e z) = z) ∨
      ∀ z : Angular.orhdC, tmCoord ((vertArcVdash L w).e z) = starRingEnd ℂ z := by
  rcases ellConj_eq (vertArcD L w) ptE with h | h
  · exact Or.inl fun z => by
      change ellConj (vertArcD L w) ptE z = z
      rw [h]; rfl
  · exact Or.inr fun z => by
      change ellConj (vertArcD L w) ptE z = _
      rw [h]

section Phase1

variable (h : Phase1StripHyp D)

/-- **The pairs (`V^non`-part, `V^arc`-part) of isomorphisms of `D⊢_△` induced by a vertical
arrow are the mono-analyticisations of all isomorphisms of `D`-prime-strips**
`n,mD_> ⥲ n,m+1D_>` (IUT III, Thm. 1.5 (i), (iii)). From the vertical coricity `vertCoric`
(IUT I, Cor. 5.3 (ii) for genuine `F`-prime-strips, under `h`). -/
theorem vertArcVdash_image (a : ℤ × ℤ) :
    (fun L => (vertVdash h L, vertArcVdash L)) '' vert D a =
      {c | ∃ Ξ : (ht D a).theta.toD.IsoClass (ht D (a.1, a.2 + 1)).theta.toD,
        c = (fun v => (CatIsom.mk (vdashTaut h a v)).symm.trans
          ((isoClassToVdash (Ξ.1 v)).trans (CatIsom.mk (vdashTaut h (a.1, a.2 + 1) v))),
          fun w => arcVdashOfD (Ξ.2 w))} := by
  ext c
  constructor
  · rintro ⟨L, -, rfl⟩
    exact ⟨(HTLogLink.toD L).1, rfl⟩
  · rintro ⟨Ξ, rfl⟩
    obtain ⟨d⟩ := nonempty_toD (ht D a) (ht D (a.1, a.2 + 1))
    obtain ⟨L, hL, hLΞ⟩ := (vertCoric h a).1.symm ▸ Set.mem_univ (Ξ, d.2)
    refine ⟨L, hL, ?_⟩
    change (vertVdash h L, vertArcVdash L) = _
    unfold vertVdash vertArcVdash vertArcD
    rw [hLΞ]
    rfl

end Phase1

/-! ### Vertical arrows do not induce all automorphisms of `D⊢_w` -/

lemma norm_orhdC_pos (z : Angular.orhdC) : 0 < ‖(z : ℂ)‖ :=
  norm_pos_iff.2 z.2.1

lemma norm_orhdC_le (z : Angular.orhdC) : ‖(z : ℂ)‖ ≤ 1 :=
  z.2.2

/-- `z ↦ z · |z|^s` on `O^▷_ℂ` for `s > -1`. -/
def orhdPowFun (s : ℝ) (hs : 0 < s + 1) (z : Angular.orhdC) : Angular.orhdC :=
  ⟨(z : ℂ) * ((‖(z : ℂ)‖ ^ s : ℝ) : ℂ), ⟨
    mul_ne_zero z.2.1
      (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (norm_orhdC_pos z) s).ne'), by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s)]
    calc ‖(z : ℂ)‖ * ‖(z : ℂ)‖ ^ s = ‖(z : ℂ)‖ ^ (s + 1) := by
          rw [Real.rpow_add (norm_orhdC_pos z), Real.rpow_one, mul_comm]
      _ ≤ 1 := Real.rpow_le_one (norm_nonneg _) (norm_orhdC_le z) hs.le⟩⟩

lemma norm_orhdPowFun (s : ℝ) (hs : 0 < s + 1) (z : Angular.orhdC) :
    ‖((orhdPowFun s hs z : Angular.orhdC) : ℂ)‖ = ‖(z : ℂ)‖ ^ (s + 1) := by
  change ‖(z : ℂ) * ((‖(z : ℂ)‖ ^ s : ℝ) : ℂ)‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s),
    Real.rpow_add (norm_orhdC_pos z), Real.rpow_one, mul_comm]

lemma continuous_orhdPowFun (s : ℝ) (hs : 0 < s + 1) : Continuous (orhdPowFun s hs) := by
  refine Continuous.subtype_mk (continuous_subtype_val.mul (Complex.continuous_ofReal.comp ?_)) _
  exact (continuous_norm.comp continuous_subtype_val).rpow_const fun z =>
    Or.inl (norm_orhdC_pos z).ne'

lemma orhdPowFun_comp (s t : ℝ) (hs : 0 < s + 1) (ht : 0 < t + 1)
    (hst : (s + 1) * (t + 1) = 1) (z : Angular.orhdC) :
    orhdPowFun t ht (orhdPowFun s hs z) = z := by
  apply Subtype.ext
  change ((z : ℂ) * ((‖(z : ℂ)‖ ^ s : ℝ) : ℂ)) *
      ((‖((orhdPowFun s hs z : Angular.orhdC) : ℂ)‖ ^ t : ℝ) : ℂ) = z
  rw [norm_orhdPowFun, mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_add (norm_orhdC_pos z)]
  have : s + (s + 1) * t = 0 := by linear_combination hst
  rw [this, Real.rpow_zero, Complex.ofReal_one, mul_one]

/-- **The automorphism `z ↦ z · |z|` of the topological monoid `O^▷_ℂ`** (on `S¹ × (0, 1]` it is
`(u, r) ↦ (u, r²)`). Its inverse is `z ↦ z · |z|^{-1/2}`. -/
def orhdSq : Angular.orhdC ≃ₜ* Angular.orhdC :=
    { toFun := orhdPowFun 1 (by norm_num)
      invFun := orhdPowFun (-1 / 2) (by norm_num)
      left_inv := orhdPowFun_comp _ _ _ _ (by norm_num)
      right_inv := orhdPowFun_comp _ _ _ _ (by norm_num)
      map_mul' := fun a b => by
        apply Subtype.ext
        change ((a : ℂ) * (b : ℂ)) * ((‖(a : ℂ) * (b : ℂ)‖ ^ (1 : ℝ) : ℝ) : ℂ) =
          ((a : ℂ) * ((‖(a : ℂ)‖ ^ (1 : ℝ) : ℝ) : ℂ)) * ((b : ℂ) * ((‖(b : ℂ)‖ ^ (1 : ℝ) : ℝ) : ℂ))
        simp only [Real.rpow_one, norm_mul, Complex.ofReal_mul]
        ring
      continuous_toFun := continuous_orhdPowFun _ _
      continuous_invFun := continuous_orhdPowFun _ _ }

/-- **The automorphism `z ↦ z · |z|` of `(O^▷_ℂ, (0, 1])` in `TM⊢`** (`orhdSq`, which preserves
`(0, 1]`). -/
def tmSq : tmModel.Iso tmModel where
  e := orhdSq
  ray x := by
    change (0 < (tmCoord x).re ∧ (tmCoord x).im = 0) ↔
      (0 < (tmCoord x * ((‖tmCoord x‖ ^ (1 : ℝ) : ℝ) : ℂ)).re ∧
        (tmCoord x * ((‖tmCoord x‖ ^ (1 : ℝ) : ℝ) : ℂ)).im = 0)
    have hn : 0 < ‖tmCoord x‖ := norm_orhdC_pos x
    rw [Complex.re_mul_ofReal, Complex.im_mul_ofReal, Real.rpow_one]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos h1 hn, by rw [h2, zero_mul]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨pos_of_mul_pos_left h1 hn.le, (mul_eq_zero.1 h2).resolve_right hn.ne'⟩

/-- The point `1/2 ∈ O^▷_ℂ`. -/
def halfC : Angular.orhdC :=
  ⟨(1 / 2 : ℂ), ⟨by norm_num, by
    rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num⟩⟩

lemma tmCoord_tmSq_half : tmCoord (tmSq.e halfC) = 1 / 4 := by
  change (1 / 2 : ℂ) * ((‖(1 / 2 : ℂ)‖ ^ (1 : ℝ) : ℝ) : ℂ) = 1 / 4
  rw [Real.rpow_one, norm_div, norm_one, Complex.norm_ofNat]
  push_cast
  norm_num

/-- **The vertical arrows do not induce `tmSq` on `D⊢_w`** (proved: they induce the identity or the
complex conjugation, `vertArcVdash_id_or_conj`, and both fix `1/2`, which `tmSq` maps to `1/4`). -/
theorem vertArcVdash_ne_tmSq {a : ℤ × ℤ} (L : HTLogLink (ht D a) (ht D (a.1, a.2 + 1)))
    (w : Varc D) : vertArcVdash L w ≠ tmSq := by
  intro hL
  have h4 := tmCoord_tmSq_half
  rw [← hL] at h4
  rcases vertArcVdash_id_or_conj L w with h | h
  · have h5 := h4.symm.trans (h halfC)
    change (1 / 4 : ℂ) = 1 / 2 at h5
    norm_num at h5
  · have h5 := h4.symm.trans (h halfC)
    change (1 / 4 : ℂ) = starRingEnd ℂ (1 / 2 : ℂ) at h5
    rw [map_div₀, map_one, map_ofNat] at h5
    norm_num at h5

/-- **The vertical arrows induce strictly fewer automorphisms of `D⊢_w` than the horizontal ones**
(the `D⊢`-level, archimedean analogue of the "strictly smaller" of IUT III, Thm. 1.5 (iii)): for
every `w ∈ V^arc` there is an automorphism of `D⊢_w` (`tmSq`) that an element of a horizontal arrow
induces (**by construction** of `horizArc`, `horizArcVdash_surjective`) and no element of a
vertical arrow induces (proved, `vertArcVdash_ne_tmSq`). -/
theorem vertArc_strictly_smaller (w : Varc D) :
    ∃ σ : (tauArcT D w).Iso (tauArcT D w),
      (∀ (a : ℤ × ℤ) (L : HTLogLink (ht D a) (ht D (a.1, a.2 + 1))), vertArcVdash L w ≠ σ) ∧
      ∀ a : ℤ × ℤ, ∃ L ∈ horizArc D a, horizArcVdash L w = σ := by
  classical
  refine ⟨tmSq, fun a L => vertArcVdash_ne_tmSq L w, fun a => ?_⟩
  obtain ⟨L, hL, hc⟩ := horizArcVdash_surjective (D := D) a
    (fun w' => if w' = w then tmSq else TMVdash.Iso.refl _)
  exact ⟨L, hL, by rw [hc]; exact if_pos rfl⟩

/-! ### The bi-coricity of the whole `D⊢`-prime-strips, with vertical and horizontal arrows -/

/-- The identity of the whole `D⊢_△` (`V^non`-part, `V^arc`-part). -/
def triAllRefl : TriIso D × TriIsoArc D := (TriIso.refl, TriIsoArc.refl)

/-- The composite. -/
def triAllTrans (c d : TriIso D × TriIsoArc D) : TriIso D × TriIsoArc D :=
  (c.1.trans d.1, c.2.trans d.2)

/-- The inverse. -/
def triAllSymm (c : TriIso D × TriIsoArc D) : TriIso D × TriIsoArc D := (c.1.symm, c.2.symm)

section Phase1

variable (h : Phase1StripHyp D)

/-- **One arrow of the log-theta-lattice, read on the whole `D⊢_△`**: the pair induced by an
element of a vertical arrow (one `L` for both parts), or by elements of a horizontal arrow
(WP-T's `horiz` at `V^non`, WP-ARC's `horizArc` at `V^arc`), and their inverses. -/
inductive StepAll : ℤ × ℤ → ℤ × ℤ → TriIso D × TriIsoArc D → Prop
  | vert {a : ℤ × ℤ} (L : HTLogLink (ht D a) (ht D (a.1, a.2 + 1))) (hL : L ∈ vert D a) :
      StepAll a (a.1, a.2 + 1) (vertVdash h L, vertArcVdash L)
  | horiz {a : ℤ × ℤ} (L : (thetaPilotData D 1).SIso (qPilotData D)) (hL : L ∈ horiz D a)
      (L' : HorizArcElt D) (hL' : L' ∈ horizArc D a) :
      StepAll a (a.1 + 1, a.2) (horizVdash L, horizArcVdash L')
  | symm {a b : ℤ × ℤ} {c : TriIso D × TriIsoArc D} : StepAll a b c → StepAll b a (triAllSymm c)

/-- **Composites along paths of the log-theta-lattice** of the pairs induced by the arrows. -/
inductive PathAll : ℤ × ℤ → ℤ × ℤ → TriIso D × TriIsoArc D → Prop
  | nil (a : ℤ × ℤ) : PathAll a a triAllRefl
  | cons {a b b' : ℤ × ℤ} {c d : TriIso D × TriIsoArc D} :
      PathAll a b c → StepAll h b b' d → PathAll a b' (triAllTrans c d)

/-- **The bi-coricity poly-isomorphism of the whole `D⊢`-prime-strips** `n,mD⊢_△ ⥲ n′,m′D⊢_△`
(IUT III, Thm. 1.5 (iii), at the level of `D⊢`-prime-strips, `V^non` and `V^arc`): all composites,
along paths of the lattice from `a` to `b`, of the pairs induced by the vertical and horizontal
arrows. -/
def biCoricAll (a b : ℤ × ℤ) : Set (TriIso D × TriIsoArc D) := {c | PathAll h a b c}

theorem StepAll.horiz' (b : ℤ × ℤ) (c : TriIso D × TriIsoArc D) :
    StepAll h b (b.1 + 1, b.2) c := by
  obtain ⟨L, hL, h1⟩ := horizVdash_surjective b c.1
  obtain ⟨L', hL', h2⟩ := horizArcVdash_surjective (D := D) b c.2
  have s := StepAll.horiz (h := h) L hL L' hL'
  rwa [h1, h2] at s

theorem StepAll.vert' (b : ℤ × ℤ) : ∃ c, StepAll h b (b.1, b.2 + 1) c := by
  obtain ⟨L, hL⟩ := vert_nonempty h b
  exact ⟨_, StepAll.vert L hL⟩

/-- Every vertex can be reached from every other one (vertical steps exist by `vert_nonempty`,
under `h`). -/
theorem exists_pathAll (a b : ℤ × ℤ) : ∃ c, PathAll h a b c := by
  let R : ℤ × ℤ → Prop := fun b => ∃ c, PathAll h a b c
  have h1 : ∀ b, R b → R (b.1 + 1, b.2) := fun b ⟨c, p⟩ =>
    ⟨_, PathAll.cons p (StepAll.horiz' h b triAllRefl)⟩
  have h1' : ∀ b, R b → R (b.1 - 1, b.2) := fun b ⟨c, p⟩ => by
    have s := StepAll.symm (StepAll.horiz' h (b.1 - 1, b.2) triAllRefl)
    have e : ((b.1 - 1, b.2).1 + 1, (b.1 - 1, b.2).2) = b := by ext <;> simp
    rw [e] at s
    exact ⟨_, PathAll.cons p s⟩
  have h2 : ∀ b, R b → R (b.1, b.2 + 1) := fun b ⟨c, p⟩ =>
    let ⟨d, s⟩ := StepAll.vert' h b
    ⟨_, PathAll.cons p s⟩
  have h2' : ∀ b, R b → R (b.1, b.2 - 1) := fun b ⟨c, p⟩ => by
    obtain ⟨d, s⟩ := StepAll.vert' h (b.1, b.2 - 1)
    have s := StepAll.symm s
    have e : ((b.1, b.2 - 1).1, (b.1, b.2 - 1).2 + 1) = b := by ext <;> simp
    rw [e] at s
    exact ⟨_, PathAll.cons p s⟩
  have hx : ∀ n : ℤ, R (a.1 + n, a.2) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨_, by simpa using PathAll.nil (h := h) a⟩
    | succ k ih => simpa [add_assoc] using h1 _ ih
    | pred k ih => simpa [sub_eq_add_neg, add_assoc] using h1' _ ih
  have hy : ∀ n m : ℤ, R (a.1 + n, a.2 + m) := by
    intro n m
    induction m using Int.induction_on with
    | zero => simpa using hx n
    | succ k ih => simpa [add_assoc] using h2 _ ih
    | pred k ih => simpa [sub_eq_add_neg, add_assoc] using h2' _ ih
  obtain ⟨c, p⟩ := hy (b.1 - a.1) (b.2 - a.2)
  exact ⟨c, by simpa using p⟩

/-- **The bi-coricity poly-isomorphisms of the whole `D⊢`-prime-strips are full** (IUT II,
Cor. 4.11 (i); IUT III, Thm. 1.5 (iii), `V^non` and `V^arc`, vertical and horizontal arrows).
Proved from the fullness of the horizontal arrows on `D⊢_△` (`horizVdash_surjective`, proved, and
`horizArcVdash_surjective`, **by construction**) and the existence of paths (`exists_pathAll`,
which uses `vert_nonempty` under `h`). -/
theorem biCoricAll_eq_univ (a b : ℤ × ℤ) : biCoricAll h a b = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨c₀, p⟩ := exists_pathAll h a b
  have q := PathAll.cons (PathAll.cons p (StepAll.horiz' h b (triAllTrans (triAllSymm c₀) c)))
    (StepAll.symm (StepAll.horiz' h b triAllRefl))
  have e : triAllTrans (triAllTrans c₀ (triAllTrans (triAllSymm c₀) c))
      (triAllSymm (triAllRefl : TriIso D × TriIsoArc D)) = c := by
    obtain ⟨c₁, c₂⟩ := c
    obtain ⟨d₁, d₂⟩ := c₀
    simp only [triAllTrans, triAllSymm, triAllRefl, TriIso.symm_refl, TriIso.trans_refl,
      TriIsoArc.symm_refl, TriIsoArc.trans_refl, ← TriIso.trans_assoc, TriIso.trans_symm,
      TriIso.refl_trans, ← TriIsoArc.trans_assoc, TriIsoArc.trans_symm, TriIsoArc.refl_trans]
  rw [e] at q
  exact q

/-- **The pair (`V^non`-part, `V^arc`-part) of the isomorphism `n,∘D⊢_0 ⥲ n′,∘D⊢_0` induced by an
isomorphism of processions.** -/
def restrictAll {n n' : ℤ} (f : coricProc D n ⟶ coricProc D n') : TriIso D × TriIsoArc D :=
  (restrict0 f, restrict0Arc f)

/-- **IUT III, Thm. 3.11 (i), last clause, for the whole `D⊢`-prime-strip `n,∘D⊢_0`, with the
vertical and the horizontal arrows** (WP-ARC3): the étale-picture poly-isomorphism induces on
`n,∘D⊢_0` exactly the bi-coricity poly-isomorphism `biCoricAll h (n, 0) (n′, 0)`. Proved from
`biCoricAll_eq_univ` and `restrict0Full_surjective`; both sides are full. -/
theorem restrictAll_etalePicture (n n' : ℤ) :
    restrictAll '' etalePicture D n n' = biCoricAll h (n, 0) (n', 0) := by
  rw [biCoricAll_eq_univ]
  exact Set.eq_univ_of_forall fun ⟨c, c'⟩ =>
    let ⟨f, hf, hf'⟩ := restrict0Full_surjective n n' c c'
    ⟨f, Set.mem_univ _, Prod.ext hf hf'⟩

/-- **The bi-coricity of the whole strips refines the separate ones**: `biCoricAll` is
`biCoric ×ˢ biCoricArc` on the row `0` (all three are full; proved). -/
theorem biCoricAll_eq_prod (n n' : ℤ) :
    biCoricAll h (n, 0) (n', 0) = biCoric h (n, 0) (n', 0) ×ˢ biCoricArc 0 n n' := by
  rw [biCoricAll_eq_univ, biCoric_eq_univ, biCoricArc_eq_univ, Set.univ_prod_univ]

end Phase1

end Iut.Multiradial
