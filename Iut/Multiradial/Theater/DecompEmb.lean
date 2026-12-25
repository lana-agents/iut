/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.HodgeTheater.DStarCKu
import Iut.HodgeTheater.DStarCore
import Iut.Multiradial.Theater.LocalToGlobal

/-!
# Equivariant embeddings `F̄ ↪ \bar{ℚ}_{p_v}` for the decomposition maps (MR30 Phase I, WP-H2f)

The localisations `F^⊚|δ` of IUT I, Example 5.4 (iv) (`Theater/FCircLoc.lean`) are built from an
embedding `ι : F̄ ↪ \bar{ℚ}_{p_v}` with `ι(ρ(g) y) = π(g) ι(y)`, for the decomposition map
`ρ : Π_v → π₁(C̲_K) → π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)` and `π = piToG D v : Π_v → G_v`. This file
**proves that such an embedding exists** (`exists_decompEmb`), with no named hypotheses, by
following every map on the fields of constants:

* `Π_v → π₁(X̲_v)` (the identity at `V^good`, `π₁^temp → π₁^et` at `V^bad`) is compatible with
  `piToXK` and `piToG` (`exists_piv_rep`, through the definition of `Piv` by cases);
* `genuinePi1BaseChange` maps the class of `ρ ∈ Gal(Ω(E_{K_v}) / K_v(x))` to the class of
  `resGal ρ = ιΩ⁻¹ ∘ ρ ∘ ιΩ` (`genuinePi1BaseChange_mkX`, by definition);
* the coverings `X̲_K → C̲_K → C_K` (`genuinePi1Cover`) map the class of `τ` to the class of `τ`
  transported along the equalities of curves (`genuinePi1Cover_mkX`; in characteristic `0` the
  map is the inclusion of the subgroups `H`), and so does `C_K = (E_K ∖ O)/±1`
  (`genuinePi1EqEquiv_mkX`);
* `π₁(C_K) ↪ π₁(C_{F_mod})` (`piCKToCmod`) acts on the constants through the ring isomorphism
  `ψ : Ω(E_K) ≃ F_mod(Ē_mod)^alg` of `PiCKConstCompat` (chosen in `exists_piCK_emb`), and
  `piCmodPr` is conjugation by `constFmodEquiv`;
* `piToGX` is the restriction to the constants conjugated by `kbarEquiv` (`piToGX_mkX`,
  `piConstX_mkX`).

The embedding is `ι = kbarEquiv ∘ ιΩ ∘ (transport along X̲_K.E = E_K) ∘ ψ⁻¹ ∘ constFmodEquiv⁻¹`;
its image consists of constants since every element of `F̄` is algebraic over `ℚ`
(`mem_kbar_of_isAlgebraic`).
-/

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

lemma omegaEq_symm_galEq {E E' : WeierstrassCurve k} (h : E = E') (τ : Gal E) (w : Ω E') :
    omegaEq h.symm (galEq h τ w) = τ (omegaEq h.symm w) := by
  subst h; rfl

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

lemma pivMpr_apply {P Q : TopGrp} {T : Type} [Group T] [TopologicalSpace T] (e : P = Q)
    (b : {f : Q.carrier →* T // Continuous f}) (g : P.carrier) :
    (Eq.mpr (congrArg (fun P : TopGrp => {f : P.carrier →* T // Continuous f}) e) b).1 g =
      b.1 (cast (congrArg TopGrp.carrier e) g) := by
  subst e; rfl

lemma piDataSigma_apply {T : Type} [Group T] [TopologicalSpace T]
    {S S' : Σ G : TopGrp, {f : G.carrier →* T // Continuous f}} (e : S = S') (g : S.1.carrier) :
    S.2.1 g = S'.2.1 (cast (congrArg (fun S : Σ G : TopGrp, {f : G.carrier →* T //
      Continuous f} => S.1.carrier) e) g) := by
  subst e; rfl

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
      exact pivMpr_apply (piv_of_bad D v hv) _ _
    · exact piDataSigma_apply e g
  · have e : piData D v = ⟨⟨(Xv D v).genuinePi1⟩, piToGX (Xv D v) (pv D v),
        continuous_piToGX (Xv D v) (pv D v)⟩ := by
      unfold piData; exact if_neg hv
    refine ⟨(cast (congrArg TopGrp.carrier (piv_of_good D v hv)) g : (Xv D v).genuinePi1), ?_,
      ?_⟩
    · change (piToXKData D v).1 g = _
      unfold piToXKData
      rw [dif_neg hv]
      exact pivMpr_apply (piv_of_good D v hv) _ _
    · exact piDataSigma_apply e g

end Piv

/-! ### The equivariant embedding -/

section Assembly

open Genuine CategoryTheory.Limits CurvesJacobian CurvesJacobian.Cusp Pi1.Orbifold
  Iut.Reconstruction.HemiGenuine AlgebraicGeometry Belyi Belyi.Anabelian AffOrbicurve

attribute [local instance low] Classical.propDecidable

variable (D : InitialThetaData.{0}) (v : Vnon D)

instance isAlgebraic_rat_fbar : Algebra.IsAlgebraic ℚ D.Fbar :=
  Algebra.IsAlgebraic.trans ℚ D.F D.Fbar

/-- Elements of `Ω(E)` algebraic over `ℚ` are constants. -/
lemma mem_kbar_of_isAlgebraic {k : Type} [Field k] [CharZero k] (X : Orbicurve k) (x : Ω X.E)
    (hx : IsAlgebraic ℚ x) : x ∈ kbar X :=
  mem_algebraicClosure_iff.mpr (hx.tower_top k)

/-- The `E`-equality `X̲_K.E = E_K` through the coverings `X̲_K → C̲_K → C_K = (E_K ∖ O)/±1`. -/
lemma eqE : D.orb.XKu.E = D.E.map (algebraMap D.F D.Kt) :=
  D.orb.XKu_to_CKu.E_eq.trans D.orb.CKu_to_CK.E_eq

set_option maxHeartbeats 1000000 in
-- the proof unfolds the instances of `K_v`, `F_mod` and of the curves
set_option synthInstance.maxHeartbeats 200000 in
-- the instance search goes through the intermediate-field algebra instances
-- `F_mod → k̄ → K(Ē)^alg`, as in `HodgeTheater/DStar.lean`
/-- **Equivariant embeddings exist** at every `v ∈ V^non`: an embedding `ι : F̄ ↪ \bar{ℚ}_{p_v}`
with `ι(ρ(g) y) = π(g) ι(y)` for the decomposition map `ρ : Π_v → Gal(F̄/F_mod)` and
`π = piToG D v : Π_v → G_v`. -/
theorem exists_decompEmb :
    ∃ ι : D.Fbar →+* PadicAlgCl (pv D v), ∀ g y,
      ι (piCmodPr D (piCKuCmod D (piToCK D v g)) y) = piToG D v g (ι y) := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  obtain ⟨ψ, -, hψ⟩ := (exists_piCK_emb D).choose_spec.2.2.2
  let emb : D.Kt →+* Kv D v := FinitePlace.embedding (D.V.sectFin v).maximalIdeal
  let ι₀ : D.Fbar →+* Ω (D.orb.XKu.E.map emb) :=
    (GenuineBaseChange.ιΩ emb D.orb.XKu.E).comp ((omegaEq (eqE D).symm).toRingHom.comp
      (ψ.symm.toRingHom.comp ((SubringClass.subtype (constFmod D)).comp
        (constFmodEquiv D).symm.toRingEquiv.toRingHom)))
  have hmem : ∀ y, ι₀ y ∈ kbar (Xv D v) := fun y =>
    mem_kbar_of_isAlgebraic (Xv D v) _
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y).algHom ι₀.toRatAlgHom)
  refine ⟨(kbarEquiv (Xv D v) (pv D v)).toRingHom.comp (ι₀.codRestrict (kbar (Xv D v)) hmem),
    fun g y => ?_⟩
  obtain ⟨g', hXK, hG⟩ := exists_piv_rep D v g
  obtain ⟨ρ, hρ, rfl⟩ := mkX_surjective (Xv D v) g'
  obtain ⟨h1, hx1⟩ := genuinePi1BaseChange_mkX emb D.orb.XKu D.orb.XKu_type ρ hρ
  obtain ⟨h2, hx2⟩ := genuinePi1Cover_mkX D.orb.XKu_to_CKu _ h1
  obtain ⟨h3, hx3⟩ := genuinePi1Cover_mkX D.orb.CKu_to_CK _ h2
  obtain ⟨h4, hx4⟩ := genuinePi1EqEquiv_mkX (CK_eq D) _ h3
  have hw : piCKuCmod D (piToCK D v g) = piCKToCmod D ((genuinePi1EqEquiv (CK_eq D)).symm
      (mkC _ (galEq (E := (OrbicurveDataSection.CK D.F D.E D.Fbar D.VBad D.prime).E)
        (E' := D.E.map (algebraMap D.F D.Kt)) (congrArg Orbicurve.E (CK_eq D))
        (galEq D.orb.CKu_to_CK.E_eq (galEq D.orb.XKu_to_CKu.E_eq
          (GenuineBaseChange.resGal emb D.orb.XKu.E ρ)))))) := by
    change piCKToCmod D (piCKuToCK D (piXKToCK D (piToXK D v g))) = _
    rw [hXK]
    change piCKToCmod D (genuinePi1Cover D.orb.CKu_to_CK (genuinePi1Cover D.orb.XKu_to_CKu
      (genuinePi1BaseChange emb D.orb.XKu D.orb.XKu_type
        (mkX (Orbicurve.baseChange emb D.orb.XKu) ρ hρ)))) = _
    rw [hx1, hx2, hx3]
    exact congrArg _ ((ContinuousMulEquiv.symm_apply_apply _ _).symm.trans (congrArg _ hx4))
  have hι₀ : ∀ y, ι₀ y = GenuineBaseChange.ιΩ emb D.orb.XKu.E (omegaEq (eqE D).symm
      (ψ.symm (((constFmodEquiv D).toRingEquiv.symm y : constFmod D) :
        FFClosure (curveE (curveMod D.E))))) := fun _ => rfl
  rw [hG]
  change kbarEquiv (Xv D v) (pv D v) ⟨ι₀ _, hmem _⟩ =
    piToGX (Xv D v) (pv D v) (mkX (Xv D v) ρ hρ) (kbarEquiv (Xv D v) (pv D v) ⟨ι₀ y, hmem y⟩)
  rw [piToGX_mkX]
  congr 1
  apply Subtype.ext
  rw [piConstX_mkX]
  change ι₀ _ = ρ (ι₀ y)
  rw [hι₀, hι₀, hw, piCmodPr_apply, galConstEquiv, Reconstruction.HemiGenuine.galConj_apply,
    RingEquiv.symm_apply_apply]
  have hψ' : ∀ (σ : Gal (D.E.map (algebraMap D.F D.Kt))) (z : constFmod D),
      ((piConstC (hemiData (curveMod D.E)) (genuinePi1HemiEquiv (curveMod D.E)
        (piCKToCmod D ((genuinePi1EqEquiv (CK_eq D)).symm (mkC _ σ)))) z : constFmod D) :
          FFClosure (curveE (curveMod D.E))) = ψ (σ (ψ.symm z)) := hψ
  rw [hψ', RingEquiv.symm_apply_apply, galEq_trans, galEq_trans, omegaEq_symm_galEq,
    GenuineBaseChange.ιΩ_resGal]
  rfl

end Assembly

end Iut.Multiradial.Theater
