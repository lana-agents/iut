/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.GalFibreOI
import TemperedFundamentalGroups.Andre.PointLift

/-!
# Copies of induced levels and the lifting condition for `galOI` (WP-GFSOI)

WIP.
-/

universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups Topology Set

set_option linter.unusedSectionVars false

namespace Iut

namespace Multiradial

namespace PrimeStrip

namespace GalFibreInd

noncomputable section

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]
  {A' : Type u} [Group A'] [MulSemiringAction A' R] {μ : OrbMap R A R A'}

section Copy

variable {X' : TempObj O R A'} (D : IndData μ X')

lemma ev_algebraMap (x : D.S) (r : R) :
    D.ev x (algebraMap R D.level.B r) = algebraMap R X'.Lv.L.B ((D.α x)⁻¹ • r) := by
  change ((D.E (algebraMap R D.level.B r) : D.Alg) x : X'.Lv.L.B) = _
  rw [AlgEquiv.commutes, indAlg_algebraMap_apply]

lemma ev_idem (x y : D.S) : D.ev y (D.idem x) = if y = x then 1 else 0 := by
  rw [IndData.idem_eq, IndData.ev_single]

lemma single_zero (x : D.S) : D.single x 0 = 0 :=
  D.ext_ev fun z => by rw [IndData.ev_single, map_zero]; simp

lemma idem_mul_idem_of_ne {x y : D.S} (h : x ≠ y) : D.idem x * D.idem y = 0 := by
  rw [IndData.idem_mul, ev_idem, if_neg h, single_zero]

lemma isIdempotentElem_idem (x : D.S) : IsIdempotentElem (D.idem x) := by
  change D.idem x * D.idem x = D.idem x
  rw [IndData.idem_mul, ev_idem, if_pos rfl]
  rfl

lemma single_algebraMap (x : D.S) (r : R) :
    D.single x (algebraMap R X'.Lv.L.B ((D.α x)⁻¹ • r)) = D.idem x * algebraMap R D.level.B r := by
  rw [IndData.idem_mul, ev_algebraMap]

/-- The evaluation at the copy `x` as an `R`-algebra map to the twisted algebra. -/
def evAlg (x : D.S) : D.level.B →ₐ[R] TwAlg X'.Lv.L.B (D.α x) :=
  { D.ev x with commutes' := fun r => ev_algebraMap D x r }

lemma evAlg_apply (x : D.S) (y : D.level.B) : evAlg D x y = D.ev x y := rfl

variable {Ω : Type u} [Field Ω] [Algebra R Ω]

/-- The restriction of a geometric point lying on the copy `x` to that copy, as an `R`-algebra
map out of the twisted algebra. -/
def onCopyAlg (t : D.level.B →ₐ[R] Ω) (x : D.S) (hx : t (D.idem x) = 1) :
    TwAlg X'.Lv.L.B (D.α x) →ₐ[R] Ω :=
  { D.onCopy (t : D.level.B →+* Ω) x hx with
    commutes' := fun r => by
      change t (D.single x (algebraMap R X'.Lv.L.B ((D.α x)⁻¹ • r))) = algebraMap R Ω r
      rw [single_algebraMap, map_mul, hx, one_mul, AlgHom.commutes] }

lemma onCopyAlg_ev (t : D.level.B →ₐ[R] Ω) (x : D.S) (hx : t (D.idem x) = 1)
    (y : D.level.B) : onCopyAlg D t x hx (D.ev x y) = t y :=
  D.onCopy_ev (t : D.level.B →+* Ω) x hx y

end Copy

section CopyMap

variable {X₁ X₂ : TempObj O R A'} {D₁ : IndData μ X₁} {D₂ : IndData μ X₂}
  (hconn : ∀ e : X₁.Lv.L.B, IsIdempotentElem e → e = 0 ∨ e = 1) [Nontrivial X₁.Lv.L.B]
  (φ : D₁.level ⟶ D₂.level)

/-- The ring map `B_H → B'_G` of the copy `s` of `G`. -/
abbrev evφ (s : D₁.S) : D₂.level.B →+* X₁.Lv.L.B := (D₁.ev s).comp (φ.f : D₂.level.B →+* D₁.level.B)

include hconn in
lemma exists_cmap (s : D₁.S) : ∃ x, evφ φ s (D₂.idem x) = 1 := by
  have hid : ∀ x, evφ φ s (D₂.idem x) = 0 ∨ evφ φ s (D₂.idem x) = 1 := fun x =>
    hconn _ ((isIdempotentElem_idem D₂ x).map (evφ φ s))
  by_contra hne
  push Not at hne
  have hsum := congrArg (evφ φ s) D₂.sum_idem
  rw [map_sum, map_one, Finset.sum_eq_zero fun x _ => (hid x).resolve_right (hne x)] at hsum
  exact zero_ne_one hsum

/-- **The copy map** of a morphism of induced levels: the copy `s` of `G` maps into the copy
`cmap s` of `H` (the unique `x` with `ev_s (φ (idem x)) = 1`; `B'_G` is connected). -/
def cmap (s : D₁.S) : D₂.S := (exists_cmap hconn φ s).choose

lemma evφ_idem_cmap (s : D₁.S) : evφ φ s (D₂.idem (cmap hconn φ s)) = 1 :=
  (exists_cmap hconn φ s).choose_spec

lemma evφ_idem_of_ne (s : D₁.S) {x : D₂.S} (hx : x ≠ cmap hconn φ s) :
    evφ φ s (D₂.idem x) = 0 := by
  have h := congrArg (evφ φ s) (idem_mul_idem_of_ne D₂ hx)
  rw [map_mul, map_zero, evφ_idem_cmap, mul_one] at h
  exact h

lemma cmap_eq_of (s : D₁.S) {x : D₂.S} (hx : evφ φ s (D₂.idem x) = 1) : x = cmap hconn φ s := by
  by_contra hne
  rw [evφ_idem_of_ne hconn φ s hne] at hx
  exact zero_ne_one hx

/-- **Factorization through the copy**: `ev_s ∘ φ` only depends on the copy `cmap s` of `B_H`. -/
lemma evφ_eq (s : D₁.S) (y : D₂.level.B) :
    evφ φ s y = evφ φ s (D₂.single (cmap hconn φ s) (D₂.ev (cmap hconn φ s) y)) := by
  rw [← IndData.idem_mul, map_mul, evφ_idem_cmap, one_mul]

/-- The map of copies `B'_H^{(α (cmap s))} → B'_G^{(α s)}` induced by `φ`. -/
def φcopy (s : D₁.S) :
    TwAlg X₂.Lv.L.B (D₂.α (cmap hconn φ s)) →ₐ[R] TwAlg X₁.Lv.L.B (D₁.α s) where
  toFun b := evφ φ s (D₂.single (cmap hconn φ s) b)
  map_one' := by
    change evφ φ s (D₂.single (cmap hconn φ s) 1) = 1
    rw [← IndData.idem_eq, evφ_idem_cmap]
  map_mul' a b :=
    (congrArg (evφ φ s) (D₂.single_mul (cmap hconn φ s) a b)).trans (map_mul _ _ _)
  map_zero' := by
    change evφ φ s (D₂.single _ 0) = 0
    rw [single_zero, map_zero]
  map_add' a b :=
    (congrArg (evφ φ s) (D₂.single_add (cmap hconn φ s) a b)).trans (map_add _ _ _)
  commutes' r := by
    change evφ φ s (D₂.single _ (algebraMap R X₂.Lv.L.B ((D₂.α (cmap hconn φ s))⁻¹ • r))) =
      algebraMap R X₁.Lv.L.B ((D₁.α s)⁻¹ • r)
    rw [single_algebraMap, map_mul, evφ_idem_cmap, one_mul]
    change D₁.ev s (φ.f (algebraMap R D₂.level.B r)) = _
    rw [AlgHom.commutes, ev_algebraMap]

lemma φcopy_ev (s : D₁.S) (y : D₂.level.B) :
    φcopy hconn φ s (D₂.ev (cmap hconn φ s) y) = D₁.ev s (φ.f y) :=
  (evφ_eq hconn φ s y).symm

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]

/-- **Lifting geometric points on a copy in the image**: a geometric point of `B_H` lying on the
copy `cmap s` lifts along `φ` (tfg's `exists_comp_eq_of_etale` on the copies; `B'_H` a domain). -/
theorem exists_lift_of_copy [IsDomain X₂.Lv.L.B] (s : D₁.S) (t : D₂.level.B →ₐ[R] Ω)
    (ht : t (D₂.idem (cmap hconn φ s)) = 1) : ∃ t₀ : D₁.level.B →ₐ[R] Ω, t₀.comp φ.f = t := by
  haveI := X₁.Lv.L.etale
  haveI := X₁.Lv.L.finite
  haveI := X₂.Lv.L.etale
  haveI := X₂.Lv.L.finite
  haveI : IsDomain (TwAlg X₂.Lv.L.B (D₂.α (cmap hconn φ s))) :=
    inferInstanceAs (IsDomain X₂.Lv.L.B)
  haveI : Nontrivial (TwAlg X₁.Lv.L.B (D₁.α s)) := inferInstanceAs (Nontrivial X₁.Lv.L.B)
  obtain ⟨v, hv⟩ := exists_comp_eq_of_etale (φcopy hconn φ s) (onCopyAlg D₂ t _ ht)
  refine ⟨v.comp (evAlg D₁ s), AlgHom.ext fun y => ?_⟩
  change v (D₁.ev s (φ.f y)) = t y
  rw [← φcopy_ev hconn φ s y]
  have := congrArg (fun w => w (D₂.ev (cmap hconn φ s) y)) hv
  simp only [AlgHom.comp_apply] at this
  rw [this, onCopyAlg_ev]

end CopyMap

end

end GalFibreInd

end PrimeStrip

end Multiradial

end Iut
