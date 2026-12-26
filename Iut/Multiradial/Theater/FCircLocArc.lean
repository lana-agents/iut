/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogLink.ArcFrob
import Iut.Multiradial.PrimeStrip.ArcLoc

/-!
# The localisations `F^⊚|_v` at `v ∈ V^arc` and `F^⊚|_v ≅ F_v` (MR30 Phase I, WP-ARC2)

IUT I, Example 5.4 (iv) (`references/iut1.txt` l.9077–9082): "At an archimedean `δ`-valuation, a
similar construction may be performed by applying the functorial algorithm for reconstructing the
corresponding Aut-holomorphic orbispace at `v` given in [AbsTopIII], Corollaries 2.8, 2.9". The
non-archimedean part is `Theater/FCircLoc.lean` (WP-H2f); WP-ARC (`PrimeStrip/ArcLoc.lean`) proved
the field-theoretic steps at `V^arc` (embeddings `ι : F̄ ↪ ℂ` over `σ_v`, `ι(F̄)` dense, the curve
along `ι` is `E_v`) and explained why the Aut-holomorphic space was missing.

This file builds the Aut-holomorphic space along route 2 of `ArcLoc.lean`: the complex points of
the curve `E ⊗_ι ℂ`, with their **own** analytic structure as a subset of `ℂ²`, and identifies it with
`E_{Λ_v}` (the `D_v` of the strips) through the Weierstrass map, under a named published theorem.

## Contents

* **Generic (proved, no hypothesis).** For `X ⊆ ℂ²`, `ambStr X : AutHolStr X`: `A_X(U)` consists of
  the homeomorphisms `g` of `U` such that `g` and `g⁻¹` are, near every point of `U`, restrictions of
  holomorphic maps `ℂ² ⊇ W → ℂ²` (`AmbHol`; subgroup: `ambHol_comp`, `ambHol_id`). For a smooth
  analytic curve `X ⊆ ℂ²` these are its holomorphic automorphisms (Riemann surface structure from the
  implicit function theorem); that identification is a textbook fact and is not formalised.
* `affSet W ⊆ ℂ²`: the affine points of a Weierstrass curve `W` over `ℂ`; `AffPts W` with the subspace
  topology and `ambStr`.
* `weierT W Λ : T_Λ → ℂ²`, `z ↦ (℘(z) − b₂/12, (℘'(z) − a₁x − a₃)/2)` (well defined on `ℂ/Λ`,
  `weierT_mk`), and **`weierT_mem`** (proved, from WP-ARC's `uniformization_equation`): for
  `g₂(Λ) = c₄/12`, `g₃(Λ) = c₆/216` it maps `E_Λ = T_Λ ∖ {0}` into `affSet W`.
* **Named debt `WeierstrassAnalyticIso`** (Silverman, AEC, 2nd ed., Ch. VI, Prop 3.6 (b)):
  `weierT` is a homeomorphism `E_Λ ≃ AffPts W` which is an isomorphism of Aut-holomorphic spaces
  (`Ell.ellStr Λ` and `ambStr`). Own line in `scripts/debts.txt`.
* For `v ∈ V^arc` (`w` the place of `F_mod`, `ι ∈ ArcLocEmb D w`), under `LatticeUniformization`
  (`hU`) and `WeierstrassAnalyticIso` (`hW`):
  - **`arcLocSpace hU hW ι : EllSp`**: the Aut-holomorphic space of `F^⊚|_v`: the affine points of
    `(E_F ⊗ F̄) ⊗_ι ℂ` with `ambStr`. **Uses** only the curve `E_F ⊗ F̄` (from which `F^⊚` is built)
    and `ι`; the debts enter only through the proof that it is an `EllSp` (isomorphic to some
    `E_Λ`). The space does not depend on `ι` (**`arcLocSpace_X`**: it is the point set of `E_v`
    for every `ι`, `arcLocEmb_curve`).
  - **`arcLocSpaceIso : arcLocSpace ≅ E_{Λ_v}`** (`= D_v` of the strips, `ellModel (lamV D w)`): the
    inverse of the Weierstrass map. This is where the debts are used.
  - **`fCircLocArc hU hW ι : FArcComp (lamV D w)`** = `(C_v, arcLocSpace, κ)`, and
    **`fCircLocArcIso : F^⊚|_v ≅ F_v`** (`fArcModel (lamV D w)`).

## What is genuine and what holds by construction (honesty)

* The Aut-holomorphic space is computed from `E_F ⊗ F̄` and `ι` (points of a plane curve with the
  analytic structure of `ℂ²`), not taken from the model. Its isomorphism with `E_{Λ_v}` is the named
  debt (plus `LatticeUniformization` for the lattice); it is not proved.
* The Frobenioid of `F^⊚|_v` is `C_v`, the Frobenioid of angular regions of `ℂ` (`Angular.Obj`). The
  completion of `F̄` along `ι` is `ℂ` (`closure_range_arcLocEmb`, from WP-ARC's
  `dense_range_arcLocEmb`), but `C_v` is not built from that completion: iut's archimedean Frobenioid
  is defined for `ℂ` only. So the Frobenioid part of the isomorphism is the identity **by
  definition**.
* The Kummer structure of `F^⊚|_v` maps `O^▷(C_v) = O^▷_ℂ` into `A_p` through the Weierstrass
  isomorphism (`LogLink.logArcData`, `Angular.kummerEll`); its compatibility in `fCircLocArcIso` holds
  **by construction**. That it is the scalar action of `ℂ` on the tangent lines `T_p E_v(ℂ) ⊆ ℂ²`
  (the natural Kummer structure) is not formalised; it holds because `weierT` is holomorphic, not
  antiholomorphic.
* Only the localisation at the model's archimedean `δ`-valuations (the places `sectInf w`, through
  `σ_v = sigmaArc D w`) is built. [AbsTopIII] Cor 2.8, 2.9 (the route of the paper, from
  `π₁(D^⊚)`) is not formalised; route 2 does not use `π₁`.
* `ψ^NF` at `V^arc` (IUT I Ex 5.4 (iv)–(v), WP-H2g) is not assembled in this file.
-/

noncomputable section

namespace Iut.Multiradial.Theater

open Iut.AutHol Iut.Multiradial.PrimeStrip NumberField PeriodPair Topology Set

/-! ### The analytic structure of a subset of `ℂ²` -/

section Ambient

variable {X : Set (ℂ × ℂ)}

/-- The point of `ℂ²` underlying a point of an open subset `U` of `X ⊆ ℂ²`. -/
def ambPt {U : TopologicalSpace.Opens X} (q : U) : ℂ × ℂ := ((q : X) : ℂ × ℂ)

/-- **Ambient holomorphy**: near every point `p` of `U`, the map `f : U → U` is the restriction of
a holomorphic map `F : ℂ² ⊇ W → ℂ²` on an open neighbourhood `W` of `p` in `ℂ²`. -/
def AmbHol {U : TopologicalSpace.Opens X} (f : U → U) : Prop :=
  ∀ p : U, ∃ W : Set (ℂ × ℂ), IsOpen W ∧ ambPt p ∈ W ∧ ∃ F : ℂ × ℂ → ℂ × ℂ,
    DifferentiableOn ℂ F W ∧ ∀ q : U, ambPt q ∈ W → ambPt (f q) = F (ambPt q)

lemma ambHol_id (U : TopologicalSpace.Opens X) : AmbHol (id : U → U) :=
  fun _ => ⟨univ, isOpen_univ, mem_univ _, id, differentiableOn_id, fun _ _ => rfl⟩

/-- **Ambient holomorphy is stable under composition.** -/
lemma ambHol_comp {U : TopologicalSpace.Opens X} {f g : U → U} (hf : AmbHol f) (hg : AmbHol g) :
    AmbHol (f ∘ g) := by
  intro p
  obtain ⟨W₁, hW₁, hp₁, F₁, hF₁, hg₁⟩ := hg p
  obtain ⟨W₂, hW₂, hp₂, F₂, hF₂, hf₂⟩ := hf (g p)
  refine ⟨W₁ ∩ F₁ ⁻¹' W₂, hF₁.continuousOn.isOpen_inter_preimage hW₁ hW₂, ⟨hp₁, ?_⟩, F₂ ∘ F₁,
    hF₂.comp (hF₁.mono inter_subset_left) fun x hx => hx.2, fun q hq => ?_⟩
  · rw [mem_preimage, ← hg₁ p hp₁]; exact hp₂
  · have hq₂ : ambPt (g q) ∈ W₂ := by rw [hg₁ q hq.1]; exact hq.2
    simp only [Function.comp_apply, hf₂ (g q) hq₂, hg₁ q hq.1]

/-- **`A_X(U)`**: the homeomorphisms `g` of `U` with `g`, `g⁻¹` ambient holomorphic. -/
def ambAut (U : TopologicalSpace.Opens X) : Subgroup (U ≃ₜ U) where
  carrier := {g | AmbHol ⇑g ∧ AmbHol ⇑g⁻¹}
  one_mem' := ⟨ambHol_id U, ambHol_id U⟩
  mul_mem' {g h} hg hh := by
    refine ⟨ambHol_comp (f := ⇑g) (g := ⇑h) hg.1 hh.1, ?_⟩
    rw [mul_inv_rev]
    exact ambHol_comp (f := ⇑h⁻¹) (g := ⇑g⁻¹) hh.2 hg.2
  inv_mem' {g} hg := by
    refine ⟨hg.2, ?_⟩
    rw [inv_inv]
    exact hg.1

variable (X) in
/-- **The Aut-holomorphic structure of `X ⊆ ℂ²` induced by `ℂ²`.** -/
def ambStr : AutHolStr X := ⟨ambAut⟩

end Ambient

/-! ### Affine points of a Weierstrass curve and the Weierstrass map -/

/-- The affine points `{(x, y) ∈ ℂ² | y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆}` of `W`. -/
def affSet (W : WeierstrassCurve ℂ) : Set (ℂ × ℂ) := {p | W.toAffine.Equation p.1 p.2}

/-- The affine points of `W` as a topological space (subspace of `ℂ²`). -/
abbrev AffPts (W : WeierstrassCurve ℂ) : Type := ↥(affSet W)

/-- `z ↦ (℘(z) − b₂/12, (℘'(z) − a₁x − a₃)/2)` on `ℂ`. -/
def weierC (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ × ℂ :=
  (℘[L] z - W.b₂ / 12, (℘'[L] z - W.a₁ * (℘[L] z - W.b₂ / 12) - W.a₃) / 2)

lemma weierC_add_coe (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) (l : L.lattice) :
    weierC W L (z + l) = weierC W L z := by
  simp only [weierC, weierstrassP_add_coe, derivWeierstrassP_add_coe]

/-- **The Weierstrass map `T_Λ → ℂ²`** (well defined: `℘`, `℘'` are `Λ`-periodic). -/
def weierT (W : WeierstrassCurve ℂ) (L : PeriodPair) : Ell.Torus L → ℂ × ℂ :=
  Quotient.lift (weierC W L) fun a b h => by
    have hab : -a + b ∈ L.lattice := QuotientAddGroup.leftRel_apply.1 h
    have : b = a + ((⟨-a + b, hab⟩ : L.lattice) : ℂ) := by simp
    rw [this, weierC_add_coe]

@[simp] lemma weierT_mk (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    weierT W L (Ell.Torus.mk L z) = weierC W L z := rfl

/-- **The Weierstrass map lands on the curve** (proved, from `uniformization_equation`): for
`g₂(Λ) = c₄/12`, `g₃(Λ) = c₆/216`, every point of `E_Λ = T_Λ ∖ {0}` maps into `affSet W`. -/
theorem weierT_mem (W : WeierstrassCurve ℂ) (L : PeriodPair) (h₂ : L.g₂ = W.c₄ / 12)
    (h₃ : L.g₃ = W.c₆ / 216) (x : Ell.punct L) : weierT W L x.1 ∈ affSet W := by
  obtain ⟨x, hx⟩ := x
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    have hz : z ∉ L.lattice := by
      intro h
      apply hx
      change Ell.Torus.mk L z = 0
      exact (QuotientAddGroup.eq_zero_iff z).2 h
    exact uniformization_equation W L h₂ h₃ hz

/-- **The analytic uniformisation of a Weierstrass curve** (J. H. Silverman, *The Arithmetic of
Elliptic Curves*, 2nd ed., GTM 106, Ch. VI, Proposition 3.6 (b): for a lattice `Λ` and the curve
`y² = 4x³ − g₂(Λ)x − g₃(Λ)`, `ℂ/Λ → E(ℂ)`, `z ↦ [℘(z), ℘'(z), 1]`, is "a complex analytic
isomorphism of complex Lie groups, i.e., it is an isomorphism of Riemann surfaces that is also a
group homomorphism"; transported to the coordinates of `W` by the change of variables of Silverman
III §1, an automorphism of `ℂ²`): if `g₂(Λ) = c₄(W)/12` and `g₃(Λ) = c₆(W)/216`, the Weierstrass
map `weierT` is a homeomorphism `E_Λ = T_Λ ∖ {0} ≃ₜ AffPts W` that is an isomorphism of
Aut-holomorphic spaces from `Ell.ellStr Λ` to `ambStr` (the analytic structure of `AffPts W` as a
subset of `ℂ²`). **Named classical hypothesis** (published, pre-IUT; debt line
`WeierstrassAnalyticIso` in `scripts/debts.txt`); not proved in iut. The comparison of `ambStr` with
the Riemann surface structure used by Silverman (holomorphic maps of a smooth plane curve are the
local restrictions of holomorphic maps of `ℂ²`) is a textbook fact, folded into this hypothesis;
the precise statement number in the book is to be **(verify)**-checked (not in `references/`). -/
def WeierstrassAnalyticIso : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), W.Δ ≠ 0 → L.g₂ = W.c₄ / 12 → L.g₃ = W.c₆ / 216 →
    ∃ e : Ell.punct L ≃ₜ AffPts W, (∀ x, ((e x : AffPts W) : ℂ × ℂ) = weierT W L x.1) ∧
      AutHol.IsIso (Ell.ellStr L) (ambStr (affSet W)) e

/-! ### The localisation `F^⊚|_v` at `v ∈ V^arc` -/

variable {D : InitialThetaData.{0}} {w : InfinitePlace ↥(fieldOfModuli D.F D.E)}

/-- **The completion of `F̄` along `ι` is `ℂ`** (proved, from `dense_range_arcLocEmb`). -/
theorem closure_range_arcLocEmb (ι : ArcLocEmb D w) : closure (range ι.1) = univ :=
  (dense_range_arcLocEmb ι).closure_eq

/-- The curve `(E_F ⊗ F̄) ⊗_ι ℂ`. -/
abbrev locCurve (ι : ArcLocEmb D w) : WeierstrassCurve ℂ :=
  (D.E.map (algebraMap D.F D.Fbar)).map ι.1

lemma locCurve_g₂ (hU : LatticeUniformization) (ι : ArcLocEmb D w) :
    (lamV D w).g₂ = (locCurve ι).c₄ / 12 := by
  rw [lamV_g₂ hU w, locCurve, arcLocEmb_curve ι]; rfl

lemma locCurve_g₃ (hU : LatticeUniformization) (ι : ArcLocEmb D w) :
    (lamV D w).g₃ = (locCurve ι).c₆ / 216 := by
  rw [lamV_g₃ hU w, locCurve, arcLocEmb_curve ι]; rfl

lemma locCurve_Δ (ι : ArcLocEmb D w) : (locCurve ι).Δ ≠ 0 := by
  rw [locCurve, arcLocEmb_curve ι]; exact EvC_Δ_ne_zero D w

variable (hU : LatticeUniformization) (hW : WeierstrassAnalyticIso)

/-- The Weierstrass isomorphism `E_{Λ_v} ≃ₜ E_v(ℂ) ∖ {O}` along `ι` (from `hW`). -/
def arcLocWeier (ι : ArcLocEmb D w) : Ell.punct (lamV D w) ≃ₜ AffPts (locCurve ι) :=
  (hW _ _ (locCurve_Δ ι) (locCurve_g₂ hU ι) (locCurve_g₃ hU ι)).choose

lemma arcLocWeier_apply (ι : ArcLocEmb D w) (x : Ell.punct (lamV D w)) :
    ((arcLocWeier hU hW ι x : AffPts (locCurve ι)) : ℂ × ℂ) = weierT (locCurve ι) (lamV D w) x.1 :=
  (hW _ _ (locCurve_Δ ι) (locCurve_g₂ hU ι) (locCurve_g₃ hU ι)).choose_spec.1 x

lemma arcLocWeier_isIso (ι : ArcLocEmb D w) :
    AutHol.IsIso (Ell.ellStr (lamV D w)) (ambStr (affSet (locCurve ι))) (arcLocWeier hU hW ι) :=
  (hW _ _ (locCurve_Δ ι) (locCurve_g₂ hU ι) (locCurve_g₃ hU ι)).choose_spec.2

/-- **The Aut-holomorphic space of `F^⊚|_v`**, `v ∈ V^arc`: the affine points of `(E_F ⊗ F̄) ⊗_ι ℂ`
with the analytic structure of `ℂ²`. It is an `EllSp` (isomorphic to a once-punctured complex torus)
by the Weierstrass isomorphism (`hU`, `hW`). -/
def arcLocSpace (ι : ArcLocEmb D w) : EllSp where
  X := AffPts (locCurve ι)
  A := ambStr (affSet (locCurve ι))
  ell := ⟨⟨lamV D w, (arcLocWeier hU hW ι).symm, (arcLocWeier_isIso hU hW ι).symm⟩⟩

/-- **The space does not depend on `ι`**: it is the set of affine points of `E_v` (proved,
`arcLocEmb_curve`). -/
theorem arcLocSpace_X (ι : ArcLocEmb D w) : (arcLocSpace hU hW ι).X = AffPts (EvC D w) := by
  change AffPts (locCurve ι) = _
  rw [locCurve, arcLocEmb_curve ι]

/-- **`F^⊚|_v ≅ D_v` on the Aut-holomorphic spaces**: the inverse of the Weierstrass map, an
isomorphism onto `E_{Λ_v}` (`ellModel (lamV D w)`, the `D_v` of the strips). Uses `hU`, `hW`. -/
def arcLocSpaceIso (ι : ArcLocEmb D w) : (arcLocSpace hU hW ι).Iso (ellModel (lamV D w)) :=
  ⟨(arcLocWeier hU hW ι).symm, (arcLocWeier_isIso hU hW ι).symm⟩

/-- **The localisation `F^⊚|_v` at `v ∈ V^arc`** (IUT I, Example 5.4 (iv)): the constituent
`(C_v, arcLocSpace, κ)` of an `F`-prime-strip, `κ` read through the Weierstrass isomorphism
(`LogLink.logArcCompOf`). -/
def fCircLocArc (ι : ArcLocEmb D w) : FArcComp (lamV D w) :=
  LogLink.logArcCompOf (arcLocSpace hU hW ι) (arcLocSpaceIso hU hW ι)

/-- **`F^⊚|_v ≅ F_v` at `v ∈ V^arc`** (the archimedean analogue of `fCircLocIso`): the identity on
`C_v` (**by definition**), the inverse Weierstrass map on the Aut-holomorphic spaces (**from the
debts** `hU`, `hW`), compatible with the Kummer structures (**by construction**). -/
def fCircLocArcIso (ι : ArcLocEmb D w) : (fCircLocArc hU hW ι).X.Iso (fArcModel (lamV D w)) :=
  LogLink.logArcIso _ _

/-- The Aut-holomorphic space of `F^⊚|_v` is `arcLocSpace` (by definition). -/
@[simp] theorem fCircLocArc_S (ι : ArcLocEmb D w) :
    (fCircLocArc hU hW ι).X.S = arcLocSpace hU hW ι := rfl

/-- **The localisations at all `v ∈ V^arc`** for a choice of embeddings `ι_v` over `σ_v`, as the
archimedean part of the strip `F^⊚|δ` (the `V^arc`-components of `DStrip.arc`/`FStrip`). -/
def fCircLocArcAll (ι : ∀ w : Varc D, ArcLocEmb D w) : ∀ w : Varc D, FArcComp (lamV D w) :=
  fun w => fCircLocArc hU hW (ι w)

/-- Such embeddings exist (`nonempty_arcLocEmb`). -/
theorem nonempty_arcLocEmbAll : Nonempty (∀ w : Varc D, ArcLocEmb D w) :=
  ⟨fun w => (nonempty_arcLocEmb D w).some⟩

end Iut.Multiradial.Theater
