/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TateCoordChange
import Iut.EtaleTheta.TemperedActsBy
import Iut.EtaleTheta.ThetaTemperedClass

/-!
# Pulling MR14's theta class back to the genuine `Π^tp_X̲` (WP-B0c)

Setting (generic): an elliptic curve `E` over a field `K` of characteristic `0`, a model curve
`X̲ = (E, ℓ, M, false)` whose Galois data lie under those of `X = E ∖ {O}`
(`hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false`, the cover `X̲ → X`), and a change of variables `C`
with `C • E = E'`.

* `coverTempMap`: **`Π^tp_X̲ → Π^tp_X`**, tfg's `temperedPi1Map` of the inclusion of coordinate
  rings `R_X ⊆ R_X̲` (both in `Ω(E)`, same geometric point);
* `iota`: **`Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}`**, the cover map followed by `tempPiXEquiv`
  (`TateCoordChange.lean`), with values in MR14's tempered group of `X' = E' ∖ {O}`;
* `muMap`: `μ_N(K(Ē')^alg) ≅ μ_N(Ω(E))` along `omegaEquiv⁻¹`;
* **`tempToPi_iota`**: the image of `ι(γ)` in `Π_{X'}` is the class of `φ σ φ⁻¹`, `σ` any lift of
  the image of `γ` in `Π_X̲` (`φ = omegaEquiv`; proved through the action on étale fibres,
  `TemperedActsBy.lean`); hence **`muMap_iota_smul`**: `muMap(ι(γ)·ζ) = γ·muMap(ζ)`;
* **`classOfIota`**: for a subgroup `P ⊆ Π^tp_X̲`, MR14's class `thetaClassTemp η hC1 N` on
  `Π^tp_Ÿ ⊆ Π^tp_{X'}` (`piYddotX`), pulled back along `iota|_P` and `muMap`, given the two
  compatibilities `ι(P) ⊆ Π^tp_Ÿ` (`h1`) and `muMap(ι(γ)·ζ) = γ·muMap(ζ)` (`h2`);
  **`classOfIotaP`**: the same with `h2 := muMap_iota_smul` (proved), so only `h1` remains, a
  statement about the constructed `ι` and `P` (not an assumption on the class).

Everything is generic and proved. At the genuine `Π_v` (`MonoTheta/ThetaClassV.lean`), `h1` for
`P = Π^tp_Ÿ̲` is the flagged hypothesis `ThetaYddCompat`.
-/

universe u

open WeierstrassCurve AffOrbicurve Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.Kummer KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp
  Belyi Belyi.Anabelian

/-! ### The cover `X̲ → X` -/

section Cover

variable {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)

include hgp in
lemma L_le_cover : (dataXG E).L ≤ (galoisData E ℓ M false).L :=
  IntermediateField.fixedField_le (Subgroup.comap_mono hgp)

/-- `R_X → R_X̲`, the inclusion of coordinate rings. -/
def coverAlg : (dataXG E).R →ₐ[K] (galoisData E ℓ M false).R :=
  coordMap (AlgHom.id K (Ω E)) (fun _ hx => hx) (fun _ hx => L_le_cover E hgp hx)

/-- The algebra structure of the cover. -/
abbrev coverAlgebra : Algebra (dataXG E).R (galoisData E ℓ M false).R :=
  (coverAlg E hgp).toRingHom.toAlgebra

/-- **The map of orbifolds `X̲ → X`** (trivial groups). -/
def coverOrbMap :
    @OrbMap (dataXG E).R _ (dataXG E).A _ _ (galoisData E ℓ M false).R _ (coverAlgebra E hgp)
      (galoisData E ℓ M false).A _ _ :=
  letI := coverAlgebra E hgp
  { α := 1
    map_smul := fun a r => by
      rw [MonoidHom.one_apply, one_smul, Subsingleton.elim a 1, one_smul]
    injective := fun r s h => CoordRing.ext (by
      have := congrArg (algebraMap (galoisData E ℓ M false).R (Ω E)) h
      exact this) }

variable (O : ValuationSubring K) {V : ValuationSubring (Ω E)}
  (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **`Π^tp_X̲ → Π^tp_X`**, induced by the cover (tfg's `temperedPi1Map`). -/
def coverTempMap : TempPi (galoisData E ℓ M false) O V hV →* TempPi (dataXG E) O V hV :=
  letI := coverAlgebra E hgp
  haveI : IsScalarTower K (dataXG E).R (galoisData E ℓ M false).R :=
    IsScalarTower.of_algebraMap_eq fun c => ((coverAlg E hgp).commutes c).symm
  haveI : IsScalarTower (dataXG E).R (galoisData E ℓ M false).R (Ω E) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  temperedPi1Map (coverOrbMap E hgp) V hV

lemma continuous_coverTempMap : Continuous (coverTempMap E hgp O hV) :=
  letI := coverAlgebra E hgp
  haveI : IsScalarTower K (dataXG E).R (galoisData E ℓ M false).R :=
    IsScalarTower.of_algebraMap_eq fun c => ((coverAlg E hgp).commutes c).symm
  haveI : IsScalarTower (dataXG E).R (galoisData E ℓ M false).R (Ω E) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  continuous_temperedPi1Map _ _ _

end Cover

/-! ### `ι : Π^tp_X̲ → Π^tp_{X'}` -/

section Iota

variable {K : Type u} [Field K] [CharZero K] {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} {E' : WeierstrassCurve K} [E'.IsElliptic] (hC : C • E = E')
  (O : ValuationSubring K) {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **`ι : Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}`** (`X' = E' ∖ {O}` in MR14's coordinates). -/
def iota : TempPi (galoisData E ℓ M false) O V hV →*
    TempPi (dataX E') O (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) :=
  (tempPiXEquiv hC O hV).toMulEquiv.toMonoidHom.comp (coverTempMap E hgp O hV)

lemma continuous_iota : Continuous (iota hgp hC O hV) :=
  (tempPiXEquiv hC O hV).continuous.comp (continuous_coverTempMap E hgp O hV)

variable (N : ℕ)

/-- `μ_N(Ω₂) ≅ μ_N(Ω₁)` along `φ⁻¹`, for a field isomorphism `φ : Ω₁ ≃ Ω₂`. -/
def muEquiv {Ω₁ Ω₂ : Type*} [Field Ω₁] [Field Ω₂] (φ : Ω₁ ≃+* Ω₂) (N : ℕ) :
    Mu N Ω₂ ≃* Mu N Ω₁ :=
  MulEquiv.restrictRootsOfUnity φ.symm.toMulEquiv N

/-- `μ_N(K(Ē')^alg) ≅ μ_N(Ω(E))` along `omegaEquiv⁻¹`. -/
def muMap : Mu N (FFClosure (curveE E')) ≃* Mu N (Ω E) :=
  muEquiv (omegaEquiv hC).toRingEquiv N

end Iota

/-! ### `ι` on `Π_U` and on `μ_N` -/

section Action

open Iut.Reconstruction.HemiGenuine

variable {K : Type u} [Field K] [CharZero K] {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} {E' : WeierstrassCurve K} [E'.IsElliptic] (hC : C • E = E')
  (O : ValuationSubring K) {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **`ι(γ)` acts on étale fibres by `φ σ φ⁻¹`**, `σ` a lift of `tempToPi γ`. -/
theorem actsBy_iota (γ : TempPi (galoisData E ℓ M false) O V hV) (σ : (galoisData E ℓ M false).H)
    (hσ : (σ : Pi (galoisData E ℓ M false)) = tempToPi _ O V hV γ) :
    ActsBy (iota hgp hC O hV γ)
      (⇑(omegaEquiv hC) ∘ ⇑(σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) ∘ ⇑(omegaEquiv hC).symm) := by
  have h0 := actsBy_of_lift (galoisData E ℓ M false) O V hV γ σ hσ σ.2
  letI := coverAlgebra E hgp
  haveI : IsScalarTower K (dataXG E).R (galoisData E ℓ M false).R :=
    IsScalarTower.of_algebraMap_eq fun c => ((coverAlg E hgp).commutes c).symm
  haveI : IsScalarTower (dataXG E).R (galoisData E ℓ M false).R (Ω E) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := subsingleton_A_of_le (dataX E') le_rfl
  exact (h0.temperedPi1Map (coverOrbMap E hgp)).tempPiEquiv (dataXG E) (dataX E') (omegaEquiv hC)
    _ _ (mem_L_iff hC) O (mem_valX hC) hV

include hgp in
lemma galConj_mem (σ : (galoisData E ℓ M false).H) :
    galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) ∈
      (dataX E').H :=
  (mem_HL_iff hC _).1 (Subgroup.comap_mono hgp σ.2)

/-- **`tempToPi (ι γ)` is the class of `φ σ φ⁻¹`** (`σ ∈ H_X̲` a lift of `tempToPi γ`). -/
theorem tempToPi_iota (γ : TempPi (galoisData E ℓ M false) O V hV)
    (σ : (galoisData E ℓ M false).H)
    (hσ : (σ : Pi (galoisData E ℓ M false)) = tempToPi _ O V hV γ) :
    tempToPi (dataX E') O (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)
        (iota hgp hC O hV γ) =
      ((⟨_, galConj_mem hgp hC σ⟩ : (dataX E').H) : Pi (dataX E')) :=
  tempToPi_eq_of_actsBy (dataX E') O _ _ _ ⟨_, galConj_mem hgp hC σ⟩ (galConj_mem hgp hC σ)
    (actsBy_iota hgp hC O hV γ σ hσ)

omit [CharZero K] [E.IsElliptic] [E'.IsElliptic] in
/-- Generic: `μ_N` along `φ⁻¹` intertwines the actions of `φ h φ⁻¹` and `h`. -/
lemma smul_mu_conj {k Ω₁ Ω₂ : Type u} [Field k] [Field Ω₁] [Field Ω₂] [Algebra k Ω₁]
    [Algebra k Ω₂] {t₁ : Ω₁} {t₂ : Ω₂} (D₁ : GaloisData k t₁) (D₂ : GaloisData k t₂) [CharZero k]
    [IsGalois (K₀ k t₁) Ω₁] [IsGalois (K₀ k t₂) Ω₂] (φ : Ω₁ ≃+* Ω₂) (N : ℕ) [NeZero N]
    (h : D₁.H) (hK : ∀ x : Ω₁, x ∈ (algebraMap (K₀ k t₁) Ω₁).range ↔
      φ x ∈ (algebraMap (K₀ k t₂) Ω₂).range)
    (hg : galConjMul φ hK (h : Ω₁ ≃ₐ[K₀ k t₁] Ω₁) ∈ D₂.H) (ζ : Mu N Ω₂) :
    muEquiv φ N (((⟨_, hg⟩ : D₂.H) : Pi D₂) • ζ) = (h : Pi D₁) • muEquiv φ N ζ := by
  apply Mu.ext
  apply Units.ext
  change φ.symm (galConjMul φ hK (h : Ω₁ ≃ₐ[K₀ k t₁] Ω₁) (Mu.val ζ : Ω₂ˣ)) =
    (h : Ω₁ ≃ₐ[K₀ k t₁] Ω₁) (φ.symm (Mu.val ζ : Ω₂ˣ))
  rw [galConjMul_apply, RingEquiv.symm_apply_apply]

/-- **The actions on `μ_N` correspond**: `φ⁻¹(ι(γ)·ζ) = γ·φ⁻¹(ζ)`. -/
theorem muMap_iota_smul (N : ℕ) [NeZero N] (γ : TempPi (galoisData E ℓ M false) O V hV)
    (ζ : Mu N (FFClosure (curveE E'))) :
    muMap hC N (iota hgp hC O hV γ • ζ) = γ • muMap hC N ζ := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (tempToPi _ O V hV γ)
  change muMap hC N (tempToPi (dataX E') O _ _ (iota hgp hC O hV γ) • ζ) =
    tempToPi _ O V hV γ • muMap hC N ζ
  rw [tempToPi_iota hgp hC O hV γ σ hσ, ← hσ]
  exact smul_mu_conj (galoisData E ℓ M false) (dataX E') (omegaEquiv hC).toRingEquiv N σ
    (rangeIff hC) (galConj_mem hgp hC σ) ζ

end Action

/-! ### The pulled-back class -/

section Class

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

/-- `ι|_P : P → Π^tp_Ÿ` (under `h1`). -/
def iotaP : P →* piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL :=
  ((iota hgp hC O hV).comp P.subtype).codRestrict _ fun γ => h1 γ γ.2

omit [CompleteSpace K] [IsUltrametricDist K]
  [∀ j, Algebra.Etale (dataX t.tateCurve).R
    (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)).R] in
lemma continuous_iotaP : Continuous (iotaP hgp hC O hV T P h1) :=
  ((continuous_iota hgp hC O hV).comp continuous_subtype_val).subtype_mk _

/-- **MR14's étale theta class mod `N`, pulled back to `P ⊆ Π^tp_X̲`** along `ι` (`h1`) and
`μ_N(K(Ē')^alg) ≅ μ_N(Ω(E))` (`h2`: the actions correspond). Depends on MR14's system only
through `η`, `hC1` (the levels `L`). -/
def classOfIota
    (h2 : ∀ (γ : P) (ζ : Mu N (FFClosure (curveE t.tateCurve))),
      muMap hC N (iotaP hgp hC O hV T P h1 γ • ζ) = γ • muMap hC N ζ) :
    ContH1 P (Mu N (Ω E)) :=
  ContH1.map (iotaP hgp hC O hV T P h1) (continuous_iotaP hgp hC O hV T P h1)
    (muMap hC N).toMonoidHom continuous_of_discreteTopology h2 (thetaClassTemp η hC1 N)

/-- **MR14's theta class mod `N` pulled back along `ι`**, under `ι(P) ⊆ Π^tp_Ÿ` only (the action
compatibility is `muMap_iota_smul`, proved). -/
def classOfIotaP : ContH1 P (Mu N (Ω E)) :=
  classOfIota hgp hC O hV T η hC1 P h1 N fun γ ζ => muMap_iota_smul hgp hC O hV N γ ζ

end Class

end Iut.EtaleTheta.CoordChange
