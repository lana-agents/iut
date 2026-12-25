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

/-- **Base change on representatives**: the class of `ρ` maps to the class of `resGal ρ`. -/
lemma genuinePi1BaseChange_mkX {L : Type} [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    (X : Orbicurve k) {ℓ : ℕ} (hX : X.IsTypeOneEllTors ℓ) (ρ : Gal (X.E.map f))
    (hρ : ρ ∈ Hgp (X.baseChange f).E (X.baseChange f).level (X.baseChange f).M
      (X.baseChange f).pm) :
    ∃ h', genuinePi1BaseChange f X hX (mkX (X.baseChange f) ρ hρ) =
      mkX X (GenuineBaseChange.resGal f X.E ρ) h' :=
  ⟨_, rfl⟩

/-- **`piConstX` on representatives**: the class of `τ` acts on the constants as `τ`. -/
lemma piConstX_mkX [CharZero k] (X : Orbicurve k) (τ : Gal X.E)
    (hτ : τ ∈ Hgp X.E X.level X.M X.pm) (a : kbar X) :
    ((piConstX X (mkX X τ hτ) a : kbar X) : Ω X.E) = τ a := by
  change ((CurvesJacobian.Cusp.galResConst (xG X.E) (galEquiv X.E τ) a :
    CurvesJacobian.Cusp.ConstField₂ k (Ω X.E)) : Ω X.E) = τ a
  rw [CurvesJacobian.Cusp.galResConst_apply, galEquiv_apply]

/-- **`piToGX` on representatives.** -/
lemma piToGX_mkX [CharZero k] (X : Orbicurve k) (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [Algebra.IsAlgebraic ℚ_[p] k] (τ : Gal X.E) (hτ : τ ∈ Hgp X.E X.level X.M X.pm)
    (a : kbar X) :
    piToGX X p (mkX X τ hτ) (kbarEquiv X p a) = kbarEquiv X p (piConstX X (mkX X τ hτ) a) :=
  Reconstruction.HemiGenuine.galConj_apply' _ (kbarEquiv_mem_range X p) _ _

end Generic


/-! ### `Π_v` at good and bad places -/

section Piv

variable (D : InitialThetaData.{0}) (v : Vnon D)

lemma mpr_apply {P Q : TopGrp} {T : Type} [Group T] [TopologicalSpace T] (e : P = Q)
    (b : {f : Q.carrier →* T // Continuous f}) (g : P.carrier) :
    (Eq.mpr (congrArg (fun P : TopGrp => {f : P.carrier →* T // Continuous f}) e) b).1 g =
      b.1 (cast (congrArg TopGrp.carrier e) g) := by
  subst e; rfl

lemma sigma_apply {T : Type} [Group T] [TopologicalSpace T]
    {S S' : Σ G : TopGrp, {f : G.carrier →* T // Continuous f}} (e : S = S') (g : S.1.carrier) :
    S.2.1 g = S'.2.1 (cast (congrArg (fun S : Σ G : TopGrp, {f : G.carrier →* T //
      Continuous f} => S.1.carrier) e) g) := by
  subst e; rfl

set_option maxHeartbeats 1000000 in
/-- **Every element of `Π_v` comes from `π₁(X̲_v)`** compatibly with `Π_v → π₁(X̲_K)` and
`Π_v → G_v` (through `π₁^temp → π₁^et` at `V^bad`). -/
lemma exists_piv_rep (g : (Piv D v).carrier) :
    ∃ g' : (Xv D v).genuinePi1, piToXK D v g = piXvToXK D v g' ∧
      (letI := padicAlg D v
       haveI := isAlgebraic_padicAlg D v
       piToG D v g = piToGX (Xv D v) (pv D v) g') := by
  classical
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  by_cases hv : v ∈ D.VBad
  · have e : piData D v = ⟨⟨(Xv D v).temperedPi1⟩, piTempToGX (Xv D v) (pv D v),
        continuous_piTempToGX (Xv D v) (pv D v)⟩ := by
      unfold piData; exact if_pos hv
    refine ⟨(Xv D v).tempToEtale
      (cast (congrArg TopGrp.carrier (piv_of_bad D v hv)) g : (Xv D v).temperedPi1), ?_, ?_⟩
    · change (piToXKData D v).1 g = _
      unfold piToXKData
      rw [dif_pos hv]
      exact mpr_apply (piv_of_bad D v hv) _ _
    · exact sigma_apply e g
  · have e : piData D v = ⟨⟨(Xv D v).genuinePi1⟩, piToGX (Xv D v) (pv D v),
        continuous_piToGX (Xv D v) (pv D v)⟩ := by
      unfold piData; exact if_neg hv
    refine ⟨(cast (congrArg TopGrp.carrier (piv_of_good D v hv)) g : (Xv D v).genuinePi1), ?_,
      ?_⟩
    · change (piToXKData D v).1 g = _
      unfold piToXKData
      rw [dif_neg hv]
      exact mpr_apply (piv_of_good D v hv) _ _
    · exact sigma_apply e g

end Piv

end Iut.Multiradial.Theater
