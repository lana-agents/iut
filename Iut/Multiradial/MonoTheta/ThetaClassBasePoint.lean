/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaClassValue
import Iut.EtaleTheta.ThetaClassPull
import Iut.EtaleTheta.Env.ThetaSystem
import Iut.Multiradial.PrimeStrip.BasePoint
import TemperedFundamentalGroups.Andre.TateCuspInertia
import Iut.Util.SkipPremiseIndex

/-!
# Moving the cusp computation of the theta class to an arbitrary base point (WP-F2)

MR14 computes the étale theta class on the inertia groups of the cusps (`CuspTameAt`,
[EtTh] Prop. 1.4 (i)). In the tempered group such inertia elements exist only at base points
`V'` dominated by a cusp place `W` (`inertiaToTempered` needs `V' ≤ W`). The base point
`Vv D v` of the genuine `Π_v` is tfg's unspecified choice, so the computation has to be moved
from `V'` to it. This file does that, along an isomorphism `η` of tempered fibre functors at the
two base points (an input here; at the genuine `Π_v` it exists by `nonempty_fibreIso_V`, from
the debts `PivCountable` and `PivGalSurj`).

The argument. Conjugation by `η` changes the image in the étale group `Π_X̲` only by an inner
automorphism, by some `e ∈ Π_X̲` (`PrimeStrip.temperedToEtale_conjEquiv`). The value of the
pulled-back theta class at an element acting trivially on `μ_n` only depends on that image
(`EtaleTheta.evalTriv_classAt_eq`). An inertia element of a cusp place `W''`, conjugated by a
lift of `e`, is an inertia element of the cusp place `W = e·W''`. So we take the inertia element
at `V' ≤ W` with the required value at `W''`, and move it to `V` by `η`. Concretely, for
`x := (conjEquiv η)⁻¹ (inertiaToTempered σ)` with `σ = ê τ^m ê⁻¹`:

* `x` is geometric (`augT x = 1`), and `χ(x) = 1` for every graph character `χ` of a Tate
  model (the deck character is invariant under conjugation by `η`, `deckCharacter_conjEquiv`,
  and inertia lies in `Π^tp_Y`);
* the value of `thetaClassPull` at `x²` is `ζ^{2m}`, `ζ` the value of the étale Kummer class of
  `η_j` at the inertia element `τ` of the cusp place `W''` (prescribed, by MR14's `CuspTameAt`
  in the specification of the chosen system and the surjectivity of the tame character).

The exponent `m` only makes `τ^m` fix the function field of the cover `X̲ → X`
(`exists_pow_fixes`); `2` makes `x²` lie in the kernel of the character `ε` of order `2`.

Everything is generic in the data `E`, `ℓ`, `M`, `C`, `t`, `s`, `O` of `ThetaClassPull.lean`
and in the two base points; the only external input is `η`.

## Results (all **proved**, no hypothesis beyond the displayed inputs)

* `deckCharacter_conjEquiv`: deck characters (commutative deck group) are invariant under
  conjugation by an isomorphism of fibre functors;
* `placeConj`, `conj_mem_inertia_placeConj`: `τ I_W τ⁻¹ ⊆ I_{τW}` (as in
  `Reconstruction/Thm19/InertiaConj.lean`, restated here to avoid that import);
* `exists_pow_fixes`: a uniform power of every automorphism fixes a finite subextension;
* `tempToPi_conjEquiv_symm`, `character_conjEquiv_symm`: `tempToPi` and the graph characters
  after moving an element from `V'` to `V` (any Galois data);
* `exists_moved_inertia` (any Galois data): the moved inertia element and its three properties;
* `evalTriv_classOfIotaP_eq` (generic system): the pulled-back class at `γ` through the image
  of `γ` in `Π_X̲`;
* `thetaSys_exists_inertia`: the chosen system has every value of `μ_n` on the inertia of every
  cusp place (uses only the cusp clause `thetaSys_cuspTame`);
* **`exists_geom_thetaClassPull`**: the theta class at the moved element.
-/

universe u v w

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.Kummer KummerTheory KummerTheory.Curve AffOrbicurve

noncomputable section

namespace Iut.Multiradial.MonoTheta

/-! ### Deck characters are invariant under conjugation by an isomorphism of fibre functors -/

section Deck

variable {C : Type u} [Category.{v} C] {Φ Φ' : C ⥤ Type w} {D : Type*} [CommGroup D]
  (c : C) (δ : D →* Aut c) (x₀ : Φ.obj c) (x₀' : Φ'.obj c)
  (h : TemperedFundamentalGroups.FibreAut.IsDeckTorsor (F := Φ) c δ)
  (h' : TemperedFundamentalGroups.FibreAut.IsDeckTorsor (F := Φ') c δ)

/-- **The deck character does not change under conjugation by `η : Φ ≅ Φ'`** (for a commutative
deck group, any base points): `η` commutes with the deck transformations, so it maps the
translation by `χ(σ)` at `Φ` to the translation by `χ(σ)` at `Φ'`. -/
theorem deckCharacter_conjEquiv (η : Φ ≅ Φ') (σ : Pi1.Orbifold.FibreAut Φ) :
    TemperedFundamentalGroups.FibreAut.deckCharacter (F := Φ') c δ x₀' h'
        (PrimeStrip.FibreIso.conjEquiv η σ) =
      TemperedFundamentalGroups.FibreAut.deckCharacter (F := Φ) c δ x₀ h σ := by
  obtain ⟨d₀, hd₀, -⟩ := h' (η.hom.app c x₀) x₀'
  have ha := TemperedFundamentalGroups.FibreAut.deckAct_deckCharacter (F := Φ) c δ x₀ h σ
  set a := TemperedFundamentalGroups.FibreAut.deckCharacter (F := Φ) c δ x₀ h σ
  have hnat : ∀ (d : D) (y : Φ.obj c), η.hom.app c
      (TemperedFundamentalGroups.FibreAut.deckAct (F := Φ) c δ d y) =
      TemperedFundamentalGroups.FibreAut.deckAct (F := Φ') c δ d (η.hom.app c y) :=
    fun d y => NatTrans.naturality_apply η.hom (δ d).hom y
  have hnat' : ∀ (d : D) (y : Φ'.obj c), η.inv.app c
      (TemperedFundamentalGroups.FibreAut.deckAct (F := Φ') c δ d y) =
      TemperedFundamentalGroups.FibreAut.deckAct (F := Φ) c δ d (η.inv.app c y) :=
    fun d y => NatTrans.naturality_apply η.inv (δ d).hom y
  refine TemperedFundamentalGroups.FibreAut.deckCharacterFun_eq (F := Φ') c δ x₀' h' ?_
  rw [PrimeStrip.FibreIso.conjEquiv_app, ← hd₀, hnat', Iso.hom_inv_id_app_apply,
    TemperedFundamentalGroups.FibreAut.app_deckAct, ← ha, hnat, hnat,
    ← TemperedFundamentalGroups.FibreAut.deckAct_mul (F := Φ'),
    ← TemperedFundamentalGroups.FibreAut.deckAct_mul (F := Φ'), mul_comm]

end Deck

/-! ### Translated places and inertia (generic) -/

section Place

variable {P Ω : Type u} [Field P] [Field Ω] [Algebra P Ω]

/-- The translated place `τW = {x | τ⁻¹ x ∈ W}`. -/
abbrev placeConj (τ : Ω ≃ₐ[P] Ω) (W : ValuationSubring Ω) : ValuationSubring Ω :=
  W.comap (τ.symm : Ω ≃ₐ[P] Ω).toAlgHom.toRingHom

lemma mem_placeConj {τ : Ω ≃ₐ[P] Ω} {W : ValuationSubring Ω} {x : Ω} :
    x ∈ placeConj τ W ↔ τ.symm x ∈ W := ValuationSubring.mem_comap

lemma placeConj_inv (τ : Ω ≃ₐ[P] Ω) (W : ValuationSubring Ω) :
    placeConj τ (placeConj τ⁻¹ W) = W := by
  ext x
  rw [mem_placeConj, mem_placeConj]
  change τ⁻¹⁻¹ (τ⁻¹ x) ∈ W ↔ x ∈ W
  rw [inv_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

lemma valuation_placeConj_lt_one_iff (W : ValuationSubring Ω) (τ : Ω ≃ₐ[P] Ω) (y : Ω) :
    (placeConj τ W).valuation (τ y) < 1 ↔ W.valuation y < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, mem_placeConj,
    map_inv₀, AlgEquiv.symm_apply_apply, map_eq_zero_iff _ τ.injective]

/-- **`τ I_W τ⁻¹ ⊆ I_{τW}`.** -/
lemma conj_mem_inertia_placeConj {W : ValuationSubring Ω} {σ : Ω ≃ₐ[P] Ω}
    (hσ : σ ∈ GaloisPi1.inertia W) (τ : Ω ≃ₐ[P] Ω) :
    τ * σ * τ⁻¹ ∈ GaloisPi1.inertia (placeConj τ W) := by
  intro a ha
  have h1 : (τ * σ * τ⁻¹) a - a = τ (σ (τ.symm a) - τ.symm a) := by
    rw [map_sub, AlgEquiv.apply_symm_apply]
    rfl
  rw [h1, valuation_placeConj_lt_one_iff]
  exact hσ _ (mem_placeConj.1 ha)

lemma algebraMap_mem_placeConj {W : ValuationSubring Ω} (hk : ∀ c : P, algebraMap P Ω c ∈ W)
    (τ : Ω ≃ₐ[P] Ω) (c : P) : algebraMap P Ω c ∈ placeConj τ W := by
  rw [mem_placeConj, AlgEquiv.commutes]
  exact hk c

end Place

/-! ### Powers of Galois elements fix a finite subextension (generic) -/

section Pow

variable {P Ω : Type u} [Field P] [Field Ω] [Algebra P Ω] [Normal P Ω]

/-- **A uniform power of every automorphism fixes a finite subextension**: for `F ⊆ Ω` finite
over `P` there is `m > 0` with `g^m` trivial on `F` for every `g ∈ Aut(Ω/P)` (`m` the order of
the Galois group of the normal closure of `F`). -/
theorem exists_pow_fixes (F : IntermediateField P Ω) [FiniteDimensional P F] :
    ∃ m : ℕ, 0 < m ∧ ∀ (g : Ω ≃ₐ[P] Ω), ∀ x ∈ F, (g ^ m) x = x := by
  set N := IntermediateField.normalClosure P F Ω
  haveI : FiniteDimensional P N := normalClosure.is_finiteDimensional P F Ω
  haveI : Normal P N := normalClosure.normal P F Ω
  refine ⟨Nat.card (N ≃ₐ[P] N), Nat.card_pos, fun g x hx => ?_⟩
  have hxN : x ∈ N := IntermediateField.le_normalClosure F hx
  have h1 : (AlgEquiv.restrictNormalHom N g) ^ Nat.card (N ≃ₐ[P] N) = 1 := pow_card_eq_one'
  have h2 := AlgEquiv.restrictNormal_commutes (g ^ Nat.card (N ≃ₐ[P] N)) N ⟨x, hxN⟩
  have h3' : AlgEquiv.restrictNormalHom N (g ^ Nat.card (N ≃ₐ[P] N)) = 1 := by
    rw [map_pow, h1]
  have h3 : (g ^ Nat.card (N ≃ₐ[P] N)).restrictNormal N = 1 := h3'
  rw [h3, AlgEquiv.one_apply] at h2
  exact h2.symm

end Pow

/-! ### Conjugation by an isomorphism of tempered fibre functors (generic Galois data) -/

section Move

open CuspInertia Kummer

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (DG : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω]
  (O : ValuationSubring k)
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)
  (V' : ValuationSubring Ω) (hV' : V'.comap (algebraMap k Ω) = O)
  (η : tempFibre O DG.R DG.A V hV ≅ tempFibre O DG.R DG.A V' hV')

/-- The image in `Π_U` of the étale element `etaleTransport η` by which `η` conjugates. -/
noncomputable def transportPi : Pi DG :=
  etaleToPi DG (PrimeStrip.etaleTransport O DG.R DG.A V hV V' hV' η)

set_option synthInstance.maxHeartbeats 200000 in
-- `DivisionMonoid (Pi DG)` (a quotient of a subgroup of a Galois group) is slow to find
/-- **`tempToPi` after moving an element from `V'` to `V` along `η`** is conjugated by
`transportPi η` (`PrimeStrip.temperedToEtale_conjEquiv`). -/
theorem tempToPi_conjEquiv_symm (x' : TempPi DG O V' hV') :
    tempToPi DG O V hV ((PrimeStrip.FibreIso.conjEquiv η).symm x') =
      (transportPi DG O V hV V' hV' η)⁻¹ * tempToPi DG O V' hV' x' *
        transportPi DG O V hV V' hV' η := by
  have h3 := PrimeStrip.temperedToEtale_conjEquiv O DG.R DG.A V hV V' hV' η
    ((PrimeStrip.FibreIso.conjEquiv η).symm x')
  rw [ContinuousMulEquiv.apply_symm_apply] at h3
  have h4 := congrArg (etaleToPi DG) h3
  rw [map_mul, map_mul, map_inv] at h4
  change tempToPi DG O V' hV' x' = transportPi DG O V hV V' hV' η *
    tempToPi DG O V hV ((PrimeStrip.FibreIso.conjEquiv η).symm x') *
      (transportPi DG O V hV V' hV' η)⁻¹ at h4
  rw [h4]
  group

omit [CharZero k] [IsGalois (K₀ k t) Ω] in
/-- **The graph character of a Tate model does not change when an element is moved from `V'` to
`V` along `η`** (`deckCharacter_conjEquiv`). -/
theorem character_conjEquiv_symm [Subsingleton DG.A] (T : TateObject.Data O DG.R)
    (x' : TempPi DG O V' hV') :
    TateObject.character (A := DG.A) T V hV ((PrimeStrip.FibreIso.conjEquiv η).symm x') =
      TateObject.character (A := DG.A) T V' hV' x' := by
  have h := deckCharacter_conjEquiv (TateObject.X₀ (A := DG.A) T) (TateObject.deck T)
    (TateObject.basePoint T V hV) (TateObject.basePoint T V' hV')
    (TateObject.isDeckTorsor T V hV) (TateObject.isDeckTorsor T V' hV') η
    ((PrimeStrip.FibreIso.conjEquiv η).symm x')
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  exact h.symm

set_option synthInstance.maxHeartbeats 200000 in
-- `DivisionMonoid (Pi DG)` is slow to find
/-- **An inertia element at a base point `V' ≤ W`, moved to `V` along `η`** (generic). Let
`ê ∈ H` be a lift of `transportPi η` and `ρ ∈ H_L` an inertia element of the translated place
`ê⁻¹W` (`W ⊇ k`, `V' ≤ W`). Then there is `x ∈ Π^tp_V` with

* `augT x = 1` (`x` is geometric),
* `χ(x) = 1` for the graph character `χ` of every Tate model,
* `tempToPi x = ρ` in `Π_U`.

Namely `x = (conjEquiv η)⁻¹ (inertiaToTempered (ê ρ ê⁻¹))`, `ê ρ ê⁻¹ ∈ I_W`. -/
theorem exists_moved_inertia [IsAlgClosed Ω] [Subsingleton DG.A] (W : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ W) (hVW : V' ≤ W) (ê : DG.H)
    (hê : (ê : Pi DG) = transportPi DG O V hV V' hV' η) (ρ : Ω ≃ₐ[K₀ k t] Ω) (hρL : ρ ∈ DG.HL)
    (hρI : ρ ∈ GaloisPi1.inertia (placeConj ((ê : Ω ≃ₐ[K₀ k t] Ω)⁻¹) W)) :
    ∃ x : TempPi DG O V hV, EtaleTheta.Env.augT DG O V hV x = 1 ∧
      (∀ T : TateObject.Data O DG.R, TateObject.character (A := DG.A) T V hV x = 1) ∧
      tempToPi DG O V hV x = ((⟨ρ, DG.le hρL⟩ : DG.H) : Pi DG) := by
  set e : Ω ≃ₐ[K₀ k t] Ω := (ê : Ω ≃ₐ[K₀ k t] Ω)
  have hσL : e * ρ * e⁻¹ ∈ DG.HL := DG.conj_mem e ê.2 ρ hρL
  have hσI : e * ρ * e⁻¹ ∈ GaloisPi1.inertia W := by
    have h := conj_mem_inertia_placeConj hρI e
    rwa [placeConj_inv] at h
  set σR : Ω ≃ₐ[DG.R] Ω := ofHL (e * ρ * e⁻¹) hσL
  have hσR : σR ∈ inertiaGroup DG.R W := mem_inertiaGroup_iff.2 hσI
  set x' := inertiaToTempered O DG.A hV' hVW ⟨σR, hσR⟩
  have hx'char : ∀ T : TateObject.Data O DG.R,
      TateObject.character (A := DG.A) T V' hV' x' = 1 := fun T =>
    inertiaTempered_le_ker_character hV' T hVW (inertiaToTempered_mem hV' hVW _)
  have hpi : tempToPi DG O V hV ((PrimeStrip.FibreIso.conjEquiv η).symm x') =
      ((⟨ρ, DG.le hρL⟩ : DG.H) : Pi DG) := by
    rw [tempToPi_conjEquiv_symm, tempToPi_inertiaToTempered, ← hê, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    apply Subtype.ext
    change e⁻¹ * (e * ρ * e⁻¹) * e = ρ
    group
  refine ⟨(PrimeStrip.FibreIso.conjEquiv η).symm x', ?_, fun T => ?_, hpi⟩
  · change piToGk DG (tempToPi DG O V hV _) = 1
    rw [hpi, piToGk_mk]
    have hk' : ∀ c : k, algebraMap k Ω c ∈ placeConj e⁻¹ W := fun c => by
      rw [mem_placeConj]
      have hc : (e⁻¹).symm (algebraMap k Ω c) = algebraMap k Ω c :=
        (e⁻¹).symm.commutes ⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c⟩
      rw [hc]
      exact hk c
    ext y
    have h1 := algebraMap_hToGk_apply (D := DG) ⟨ρ, DG.le hρL⟩ y
    rw [inertia_fix_algebraic hk' hρI (mem_algebraicClosure_iff.mp y.2)] at h1
    exact h1
  · rw [character_conjEquiv_symm]
    exact hx'char T

end Move

section ClassValue

open WeierstrassCurve Belyi Belyi.P1 Belyi.Anabelian AffOrbicurve IsLocalRing
  CurvesJacobian.Kummer CurvesJacobian.Cusp TateCurvesTheta Anabelian Anabelian.Genuine
  CurvesJacobian EtaleTheta EtaleTheta.CoordChange Reconstruction.HemiGenuine

attribute [local instance low] Classical.propDecidable

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} {t : TateCurvesTheta.TateParameter K} [t.tateCurve.IsElliptic]
  (hC : C • E = t.tateCurve)
  (O : ValuationSubring K) {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)
  (T : TemperedFundamentalGroups.TateObject.Data O (dataX t.tateCurve).R)
  {L : ℕ → IntermediateField (K₀ K (coordT (xN t.tateCurve))) (FFClosure (curveE t.tateCurve))}
  {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (FFClosure (curveE t.tateCurve) ≃ₐ[K₀ K
    (coordT (xN t.tateCurve))] FFClosure (curveE t.tateCurve)))}
  [∀ j, Fact ((hemiData t.tateCurve).L ≤ L j)]
  [∀ j, Algebra.Etale (dataX t.tateCurve).R
    (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)).R]
  (η : ∀ j, units (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)))
  (hC1 : LevelsDominated (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL)
  (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
  (h1 : ∀ γ ∈ P, iota hgp hC O hV γ ∈
    piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL)
  (N : ℕ) [NeZero N]

set_option maxHeartbeats 1000000 in
-- `ι` at the Tate-curve objects is slow to unify
omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **The pulled-back theta class at `γ` through the image of `γ` in `Π_X̲`** (generic;
**proved**): if `σ ∈ H_X̲` lifts the image of `γ ∈ P` in `Π_X̲` and its conjugate `φ σ φ⁻¹` is
an element `ρ` of the level `L (N - 1)` acting trivially on `μ_N`, then `classOfIotaP` at `γ`
is `φ⁻¹` of the étale Kummer class of `η_{N-1}` at `ρ` (`tempToPi_iota`,
`EtaleTheta.evalTriv_classAt_eq`). -/
theorem evalTriv_classOfIotaP_eq (γ : P) (hγ : ∀ z : Mu N (Ω E), γ • z = z)
    (σ : (galoisData E ℓ M false).H)
    (hσ : (σ : Pi (galoisData E ℓ M false)) =
      tempToPi (galoisData E ℓ M false) O V hV (γ : TempPi (galoisData E ℓ M false) O V hV))
    (ρ : (fieldData (hemiData t.tateCurve).transcendental (L (N - 1)) (hL (N - 1))).H)
    (hρσ : (ρ : FFClosure (curveE t.tateCurve) ≃ₐ[K₀ K (coordT (xN t.tateCurve))]
        FFClosure (curveE t.tateCurve)) =
      galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
        (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E))
    (hρμ : ∀ z : Mu N (FFClosure (curveE t.tateCurve)),
      (ρ : Pi (fieldData (hemiData t.tateCurve).transcendental (L (N - 1)) (hL (N - 1)))) • z =
        z) :
    ContH1.evalTriv γ hγ (classOfIotaP hgp hC O hV T η hC1 P h1 N) =
      muMap hC N (ContH1.evalTriv
        (ρ : Pi (fieldData (hemiData t.tateCurve).transcendental (L (N - 1)) (hL (N - 1)))) hρμ
        (kummerMap (fieldData (hemiData t.tateCurve).transcendental (L (N - 1)) (hL (N - 1))) N
          (η (N - 1)))) := by
  have hι := tempToPi_iota hgp hC O hV (γ : TempPi (galoisData E ℓ M false) O V hV) σ hσ
  have hρ : ((Subgroup.inclusion (fieldData_H_antitone (hemiData t.tateCurve).transcendental
      (isOpen_hemiL t.tateCurve) (hL (N - 1)) (Fact.out)) ρ : (dataX t.tateCurve).H) :
        Pi (dataX t.tateCurve)) =
      tempToPi (dataX t.tateCurve) O _ _ (iotaP hgp hC O hV T P h1 γ).1 := by
    refine Eq.trans ?_ hι.symm
    congr 1
    exact Subtype.ext hρσ
  have hγ' : ∀ z : Mu N (FFClosure (curveE t.tateCurve)),
      iotaP hgp hC O hV T P h1 γ • z = z := fun z => by
    change tempToPi (dataX t.tateCurve) O _ _ (iotaP hgp hC O hV T P h1 γ).1 • z = z
    rw [← hρ]
    exact hρμ z
  unfold classOfIotaP classOfIota
  rw [ContH1.evalTriv_map _ _ _ _ _ γ hγ hγ']
  exact congrArg (muMap hC N) (evalTriv_classAt_eq η hC1 (N - 1) N _ hγ' ρ hρ hρμ)

end ClassValue

/-! ### The theta class of the chosen system at a moved cusp inertia element -/

section Main

open WeierstrassCurve Belyi Belyi.P1 Belyi.Anabelian AffOrbicurve IsLocalRing
  CurvesJacobian.Kummer CurvesJacobian.Cusp TateCurvesTheta Anabelian Anabelian.Genuine
  CurvesJacobian EtaleTheta EtaleTheta.CoordChange Reconstruction.HemiGenuine

attribute [local instance low] Classical.propDecidable

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

set_option maxHeartbeats 1000000 in
-- the chosen system at concrete Tate-curve levels is slow to unify
include h2 in
/-- **The chosen system has every value of `μ_n` on the inertia of every cusp place**
(`thetaSys_cuspTame` and the surjectivity of the tame character,
`evalTriv_kummer_surjective`): for a place `W ⊇ K` with `τ ∉ W` and `ζ ∈ μ_n` there is an
inertia element `τ ∈ I_W` fixing the level `L (n - 1)` at which the étale Kummer class of
`η_{n-1}` is `ζ`. Base-point free. -/
theorem thetaSys_exists_inertia (W : ValuationSubring Ωq) (hk : ∀ c : K, algebraMap K Ωq c ∈ W)
    (hτ : τq ∉ W) (n : ℕ) [NeZero n] (ζ : Mu n Ωq) :
    ∃ (τ : (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
        (thetaSysL_open h2 h12 hs O hO (n - 1))).H)
      (_ : (τ : Ωq ≃ₐ[K₀ K τq] Ωq) ∈ GaloisPi1.inertia W)
      (hτμ : ∀ z : Mu n Ωq, (τ : Pi (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z),
      ContH1.evalTriv (τ : Pi (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) hτμ
        (kummerMap (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
          (thetaSysL_open h2 h12 hs O hO (n - 1))) n (thetaSysEta h2 h12 hs O hO (n - 1))) = ζ := by
  obtain ⟨π, hπW, hπ, H⟩ := thetaSys_cuspTame h2 h12 hs O hO (n - 1) W hk hτ n
    ⟨2, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))]; ring⟩
  obtain ⟨τ, hτ, hval⟩ := evalTriv_kummer_surjective
    (D := fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
      (thetaSysL_open h2 h12 hs O hO (n - 1))) hk π hπW hπ n ζ
  exact ⟨τ, hτ, pi_inertia_smul_mu hk hτ n, (H τ hτ).trans hval⟩

variable {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- The translate of the place `φ⁻¹(W)` by `ê⁻¹` corresponds under `φ = omegaEquiv` to the
translate of `W` by `φ ê⁻¹ φ⁻¹`. -/
lemma comap_placeConj (W : ValuationSubring Ωq) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) :
    (placeConj ê⁻¹ (W.comap (omegaEquiv hC).toRingEquiv.toRingHom)).comap
        (omegaEquiv hC).toRingEquiv.symm.toRingHom =
      placeConj (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) ê)⁻¹ W := by
  ext y
  simp only [ValuationSubring.mem_comap]
  change (omegaEquiv hC) (ê⁻¹.symm ((omegaEquiv hC).symm y)) ∈ W ↔
    (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) ê)⁻¹.symm y ∈ W
  rfl

set_option maxHeartbeats 4000000 in
-- the chosen system and `ι` at concrete Tate-curve objects are slow to unify
include h2 in
/-- **The theta class at a moved cusp inertia element** (generic in the data of
`ThetaClassPull.lean`; **proved**). Let `η` be an isomorphism of the tempered fibre functors of
`X̲` at the base point `V` (of the subgroup `P`) and at a base point `V'` with `φ(V') ≤ W`, `W` a
place over the cusp of `E_q ∖ {O}`. Then there is `m > 0` such that for every `n` and `ζ ∈ μ_n`
there is `x ∈ Π^tp_{X̲}` (at `V`) with `augT x = 1`, `χ(x) = 1` for the graph character of every
Tate model, and, for every `P ∋ x²` satisfying `ThetaYddCompat`, `thetaClassPull` at `x²` is
`φ⁻¹(ζ)^{2m}`. Inputs: `η`, `W`, `V'`; the chosen system is used through its cusp clause
`thetaSys_cuspTame` only. -/
theorem exists_geom_thetaClassPull (V' : ValuationSubring (Ω E))
    (hV' : V'.comap (algebraMap K (Ω E)) = O)
    (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
      tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
    (W : ValuationSubring Ωq) (hk : ∀ c : K, algebraMap K Ωq c ∈ W) (hτ : τq ∉ W)
    (hVW : valX hC (V := V') ≤ W) :
    ∃ m : ℕ, 0 < m ∧ ∀ (n : ℕ) [NeZero n] (ζ : Mu n Ωq),
      ∃ x : TempPi (galoisData E ℓ M false) O V hV,
        EtaleTheta.Env.augT (galoisData E ℓ M false) O V hV x = 1 ∧
        (∀ T : TateObject.Data O (galoisData E ℓ M false).R,
          TateObject.character (A := (galoisData E ℓ M false).A) T V hV x = 1) ∧
        ∀ (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
          (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (hx : x ^ 2 ∈ P)
          (hg : ∀ z : Mu n (Ω E), (⟨x ^ 2, hx⟩ : P) • z = z),
          ContH1.evalTriv ⟨x ^ 2, hx⟩ hg (thetaClassPull h2 h12 hs hO hgp hC hV P h1 n) =
            muMap hC n ζ ^ (2 * m) := by
  set DG := galoisData E ℓ M false
  set φ := omegaEquiv hC
  set cj := galConjMul φ.toRingEquiv (rangeIff hC)
  obtain ⟨ê, hê⟩ := QuotientGroup.mk_surjective (transportPi DG O V hV V' hV' ηF)
  obtain ⟨m, hm0, hm⟩ := exists_pow_fixes (P := K₀ K (xG E)) (Ω := Ω E) DG.L
  refine ⟨m, hm0, fun n _ ζ => ?_⟩
  set eT := cj (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)
  have hk'' : ∀ c : K, algebraMap K Ωq c ∈ placeConj eT⁻¹ W := fun c => by
    rw [mem_placeConj]
    rw [show eT⁻¹.symm (algebraMap K Ωq c) = algebraMap K Ωq c from
      (eT⁻¹).symm.commutes ⟨algebraMap K Ωq c, IntermediateField.algebraMap_mem _ c⟩]
    exact hk c
  have hτ'' : τq ∉ placeConj eT⁻¹ W := fun h => hτ (by
    rw [mem_placeConj] at h
    rwa [show eT⁻¹.symm τq = τq from
      (eT⁻¹).symm.commutes ⟨τq, IntermediateField.mem_adjoin_simple_self _ _⟩] at h)
  obtain ⟨τ, hτI, hτμ, hval⟩ :=
    thetaSys_exists_inertia h2 h12 hs hO (placeConj eT⁻¹ W) hk'' hτ'' n ζ
  set ρ := (cj.symm (τ : Ωq ≃ₐ[K₀ K τq] Ωq)) ^ m
  have hρL : ρ ∈ DG.HL := by
    rw [← GaloisData.fixingSubgroup_L]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => hm _ y hy
  set WE := W.comap φ.toRingEquiv.toRingHom
  have hρI : ρ ∈ GaloisPi1.inertia (placeConj (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)⁻¹ WE) := by
    rw [← galConj_mem_inertia_iff φ.toRingEquiv (rangeIff hC), comap_placeConj]
    change cj ρ ∈ _
    rw [map_pow, MulEquiv.apply_symm_apply]
    exact CuspInertia.pow_mem_inertia hτI m
  have hkE : ∀ c : K, algebraMap K (Ω E) c ∈ WE := fun c => by
    change φ (algebraMap K (Ω E) c) ∈ W
    rw [AlgEquiv.commutes]
    exact hk c
  have hVWE : V' ≤ WE := fun y hy => hVW ((mem_valX hC y).2 hy)
  obtain ⟨x, hxaug, hxchar, hxpi⟩ :=
    exists_moved_inertia DG O V hV V' hV' ηF WE hkE hVWE ê hê ρ hρL hρI
  refine ⟨x, hxaug, hxchar, fun P h1 hx hg => ?_⟩
  have hσH : ρ ^ 2 ∈ DG.H := DG.le (pow_mem hρL 2)
  have hpi2 : ((⟨ρ ^ 2, hσH⟩ : DG.H) : Pi DG) = tempToPi DG O V hV (x ^ 2) := by
    rw [map_pow, hxpi, ← QuotientGroup.mk_pow]
    rfl
  have hρσ : ((τ ^ (2 * m) : (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))).H) :
        Ωq ≃ₐ[K₀ K τq] Ωq) = cj (ρ ^ 2) := by
    rw [map_pow, map_pow, MulEquiv.apply_symm_apply, ← pow_mul, mul_comm, Subgroup.coe_pow]
  have hρμ : ∀ z : Mu n Ωq, ((τ ^ (2 * m) : (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))).H) :
        Pi (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
          (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z := fun z => by
    rw [QuotientGroup.mk_pow]
    exact pow_smul_eq_self hτμ _ z
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  refine (evalTriv_classOfIotaP_eq hgp hC O hV (tateDataX O hO hs h12) (thetaSysEta h2 h12 hs O hO)
    (thetaSysC1 h2 h12 hs O hO _ _) P h1 n ⟨x ^ 2, hx⟩ hg ⟨ρ ^ 2, hσH⟩ hpi2 _ hρσ hρμ).trans ?_
  rw [evalTriv_congr _ (QuotientGroup.mk_pow _ _ _) hρμ (pow_smul_eq_self hτμ _),
    evalTriv_pow _ hτμ, hval, map_pow]

end Main

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
