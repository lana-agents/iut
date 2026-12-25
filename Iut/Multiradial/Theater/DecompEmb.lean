/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.HodgeTheater.DStarCKu
import Iut.HodgeTheater.DStarCore
import Iut.Multiradial.Theater.LocalToGlobal

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory NumberField Iut.Frobenioid Iut.Anabelian Iut.HodgeTheater PrimeStrip

section Generic

open Genuine

attribute [local instance low] Classical.propDecidable



variable {k : Type} [Field k]

/-- Transport of `Ω(E)` along an equality of curves. -/
def omegaEq {E E' : WeierstrassCurve k} (h : E = E') : Ω E ≃ₐ[k] Ω E' := by
  subst h; exact AlgEquiv.refl

/-- Transport of `Gal(E)` along an equality of curves. -/
def galEq {E E' : WeierstrassCurve k} (h : E = E') : Gal E ≃* Gal E' := by
  subst h; exact MulEquiv.refl _

lemma galEq_omegaEq {E E' : WeierstrassCurve k} (h : E = E') (τ : Gal E) (a : Ω E) :
    galEq h τ (omegaEq h a) = omegaEq h (τ a) := by
  subst h; rfl

lemma omegaEq_trans {E E' E'' : WeierstrassCurve k} (h : E = E') (h' : E' = E'') (a : Ω E) :
    omegaEq h' (omegaEq h a) = omegaEq (h.trans h') a := by
  subst h h'; rfl

lemma galEq_trans {E E' E'' : WeierstrassCurve k} (h : E = E') (h' : E' = E'') (τ : Gal E) :
    galEq h' (galEq h τ) = galEq (h.trans h') τ := by
  subst h h'; rfl

/-- The class of `τ ∈ H` in the genuine `π₁` of `X`. -/
def mkX (X : Orbicurve k) (τ : Gal X.E) (hτ : τ ∈ Hgp X.E X.level X.M X.pm) :
    X.genuinePi1 :=
  (QuotientGroup.mk ⟨τ, hτ⟩ : Hgp X.E X.level X.M X.pm ⧸
    GaloisPi1.kernel (Hgp X.E X.level X.M X.pm) (SgenC X.E X.level X.M))

lemma mkX_surjective (X : Orbicurve k) (x : X.genuinePi1) :
    ∃ τ hτ, x = mkX X τ hτ := by
  obtain ⟨⟨τ, hτ⟩, rfl⟩ := QuotientGroup.mk_surjective
    (s := GaloisPi1.kernel (Hgp X.E X.level X.M X.pm) (SgenC X.E X.level X.M)) x
  exact ⟨τ, hτ, rfl⟩

/-- **Covers on representatives**: `genuinePi1Cover c` maps the class of `τ` to the class of `τ`
transported along `X.E = Y.E`. -/
lemma genuinePi1Cover_mkX [CharZero k] {X Y : Orbicurve k} (c : Orbicurve.Cover X Y)
    (τ : Gal X.E) (hτ : τ ∈ Hgp X.E X.level X.M X.pm) :
    ∃ hτ', genuinePi1Cover c (mkX X τ hτ) = mkX Y (galEq c.E_eq τ) hτ' := by
  cases X with | @mk E hE ℓ M pm =>
  cases Y with | @mk E' hE' ℓ' M' pm' =>
  obtain ⟨h, n, hn, hmul, hM, hpm⟩ := c
  change E = E' at h
  subst h
  have hc := compatible_divSys_of_charZero E
  have hH : Hgp E ℓ M pm ≤ Hgp E ℓ' M' pm' := Hgp_le E hc hn hmul hM hpm
  have hS : SgenC E ℓ M ⊆ SgenC E ℓ' M' := by
    rw [SgenC_of_charZero, SgenC_of_charZero, Sgen_eq_S0, Sgen_eq_S0]
  refine ⟨hH hτ, ?_⟩
  unfold genuinePi1Cover
  dsimp only
  unfold pi1MapC
  rw [dif_pos ⟨hH, hS⟩]
  rfl

/-- **Equalities of orbicurves on representatives.** -/
lemma genuinePi1EqEquiv_mkX {X Y : Orbicurve k} (h : X = Y) (τ : Gal X.E)
    (hτ : τ ∈ Hgp X.E X.level X.M X.pm) :
    ∃ hτ', (genuinePi1EqEquiv h : X.genuinePi1 → Y.genuinePi1) (mkX X τ hτ) =
      mkX Y (galEq (E := X.E) (E' := Y.E) (congrArg Orbicurve.E h) τ) hτ' := by
  subst h
  exact ⟨hτ, rfl⟩

end Generic

end Iut.Multiradial.Theater
