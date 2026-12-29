/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TateCharNatural
import Iut.EtaleTheta.ThetaClassTransport

/-!
# The graph character along `ι : Π^tp_X̲ → Π^tp_{X'}` (WP-YDD, the `χ`-half of `ThetaYddCompat`)

`ThetaYddCompat` (`ThetaClassPull.lean`) asks `ι(P) ⊆ Π^tp_Ÿ = Π^tp_Y ∩ Π^tp_{L 0}` for
`P = Ker(χ, ε)`. This file proves the `Π^tp_Y`-half for every `P ⊆ Ker χ`:

* `character_tempPiEquiv`: the graph character is natural along the transport `tempPiEquiv` of
  tempered groups of Galois data along a field isomorphism (change of geometric point, then change
  of coordinate ring; `TateCharNatural.lean`);
* `tateDataCover`: the Tate data of `X̲ = (E, ℓ, M, false)` in the coordinates of `C`
  (`C • E = E_q`), with `π = s`, `b₄ = a₄/s²`, `b₆ = a₆/s²` (those of MR14's `tateDataX`);
* **`character_iota`**: `χ_{tateDataX} ∘ ι = χ_{tateDataCover}` on `Π^tp_X̲`;
* **`iota_mem_piY`**: hence `ι(Ker χ_{tateDataCover}) ⊆ Π^tp_Y` (MR14's `TateObject.piY` of
  `tateDataX`), and `ι⁻¹(Π^tp_Y) = Ker χ_{tateDataCover}` (`comap_iota_piY`).

Generic and proved; no hypotheses beyond the stated ones.
-/

universe u

open WeierstrassCurve AffOrbicurve Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.Kummer KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.EtaleTheta

section Transport

variable {k Ω₁ Ω₂ : Type u} [Field k] [Field Ω₁] [Field Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]
  {t₁ : Ω₁} {t₂ : Ω₂} (D₁ : GaloisData k t₁) (D₂ : GaloisData k t₂)
  [Subsingleton D₁.A] [Subsingleton D₂.A]
  (φ : Ω₁ ≃ₐ[k] Ω₂) (hA₁ : ∀ x ∈ A₀ k t₁, φ x ∈ A₀ k t₂) (hA₂ : ∀ x ∈ A₀ k t₂, φ.symm x ∈ A₀ k t₁)
  (hL : ∀ x, x ∈ D₁.L ↔ φ x ∈ D₂.L)
  (O : ValuationSubring k) {V₁ : ValuationSubring Ω₁} {V₂ : ValuationSubring Ω₂}
  (hV : ∀ x, φ x ∈ V₂ ↔ x ∈ V₁) (hV₁ : V₁.comap (algebraMap k Ω₁) = O)

/-- Tate data on `D₂.R` read on `D₁.R` through `coordEquiv φ⁻¹` (same `π, b₄, b₆`). -/
def tateDataPull (T : TateObject.Data O D₂.R) : TateObject.Data O D₁.R :=
  letI := algOfEquivSymm (coordEquiv φ hA₁ hA₂ hL)
  haveI : IsScalarTower k D₂.R D₁.R :=
    IsScalarTower.of_algebraMap_eq fun c => ((coordEquiv φ hA₁ hA₂ hL).symm.commutes c).symm
  T.map D₁.R

omit [Subsingleton D₁.A] [Subsingleton D₂.A] in
lemma tateDataPull_x (T : TateObject.Data O D₂.R) :
    algebraMap D₁.R Ω₁ (tateDataPull D₁ D₂ φ hA₁ hA₂ hL O T).x =
      φ.symm (algebraMap D₂.R Ω₂ T.x) := rfl

omit [Subsingleton D₁.A] [Subsingleton D₂.A] in
lemma tateDataPull_y (T : TateObject.Data O D₂.R) :
    algebraMap D₁.R Ω₁ (tateDataPull D₁ D₂ φ hA₁ hA₂ hL O T).y =
      φ.symm (algebraMap D₂.R Ω₂ T.y) := rfl

/-- **The graph character along `tempPiEquiv`**: `χ_T ∘ tempPiEquiv φ = χ_{T pulled back}`. -/
theorem character_tempPiEquiv [IsReduced D₁.R] [IsReduced D₂.R] (T : TateObject.Data O D₂.R)
    (γ : TempPi D₁ O V₁ hV₁) :
    TateObject.character (A := D₂.A) T V₂ (comap_V₂ φ O hV hV₁)
        (tempPiEquiv D₁ D₂ φ hA₁ hA₂ hL O hV hV₁ γ) =
      TateObject.character (A := D₁.A) (tateDataPull D₁ D₂ φ hA₁ hA₂ hL O T) V₁ hV₁ γ := by
  letI := algR₁Ω₂ D₁ φ
  haveI : IsScalarTower k D₁.R Ω₂ := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k Ω₂ c = φ (algebraMap D₁.R Ω₁ (algebraMap k D₁.R c))
    rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  letI := algOfEquivSymm (coordEquiv φ hA₁ hA₂ hL)
  haveI : IsScalarTower k D₂.R D₁.R :=
    IsScalarTower.of_algebraMap_eq fun c => ((coordEquiv φ hA₁ hA₂ hL).symm.commutes c).symm
  haveI : IsScalarTower D₂.R D₁.R Ω₂ := IsScalarTower.of_algebraMap_eq fun r' => by
    change algebraMap D₂.R Ω₂ r' = φ (φ.symm (algebraMap D₂.R Ω₂ r'))
    rw [AlgEquiv.apply_symm_apply]
  have h₁ := TateObject.character_temperedPi1Map (A := D₂.A) (A' := D₁.A) (Ω := Ω₂)
    (orbMapOfEquivSymm (coordEquiv φ hA₁ hA₂ hL) (mulEquivOfSubsingleton D₁.A D₂.A) fun a r => by
      rw [Subsingleton.elim a 1, Subsingleton.elim ((mulEquivOfSubsingleton D₁.A D₂.A) 1) 1,
        one_smul, one_smul]) T V₂ (comap_V₂ φ O hV hV₁)
    (temperedPi1PointEquiv O D₁.R D₁.A (phiR D₁ φ) hV hV₁ γ)
  refine h₁.trans ?_
  exact TateObject.character_temperedPi1PointEquiv (phiR D₁ φ) hV hV₁ _ γ

end Transport

/-! ### `ι : Π^tp_X̲ → Π^tp_{X'}` and the graph characters -/

namespace CoordChange

attribute [local instance low] Classical.propDecidable

open CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian IsLocalRing
  CurvesJacobian.Kummer TateCurvesTheta

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp
  Iut.Reconstruction.HemiGenuine TateCurvesTheta

/-- Tate data with the same entries are equal. -/
lemma tateData_ext {k : Type u} [Field k] {O : ValuationSubring k} {R : Type u} [CommRing R]
    [Algebra k R] {D₁ D₂ : TateObject.Data O R} (hπ : D₁.π = D₂.π) (h₄ : D₁.b₄ = D₂.b₄)
    (h₆ : D₁.b₆ = D₂.b₆) (hx : D₁.x = D₂.x) (hy : D₁.y = D₂.y) : D₁ = D₂ := by
  cases D₁
  cases D₂
  simp only at hπ h₄ h₆ hx hy
  subst hπ h₄ h₆ hx hy
  rfl

lemma hemiOmegaEquiv_yG_eq {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K)
    [E.IsElliptic] :
    hemiOmegaEquiv E (yG E) = hemiRho E (AdjoinRoot.root E.toAffine.polynomial) := by
  rw [hemiRho_apply, algebraMap_hemiREquiv']
  change hemiOmegaEquiv E (algebraMap _ (Ω E) (yF E)) = _
  rw [hemiOmegaEquiv_algebraMap]
  rfl

section Cover

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

variable (ℓ M) in
/-- **The Tate data of `X̲ = (E, ℓ, M, false)` in the coordinates of `C`** (`C • E = E_q`), with
the entries `π = s`, `b₄ = a₄/s²`, `b₆ = a₆/s²` of MR14's `tateDataX`. -/
def tateDataCover : TateObject.Data O (galoisData E ℓ M false).R :=
  Genuine.tateData ℓ M false C (tateDataX O hO hs h12).π (tateDataX O hO hs h12).b₄
    (tateDataX O hO hs h12).b₆ (tateDataX O hO hs h12).π_ne_zero (tateDataX O hO hs h12).π_mem
    (by rw [hC]; rfl) (by rw [hC]; rfl) (by rw [hC]; rfl)
    (by
      rw [hC]
      change t.a₄ = ((s : K)) ^ 2 * (t.a₄ / (s : K) ^ 2)
      field_simp [s.ne_zero])
    (by
      rw [hC]
      change t.a₆ = ((s : K)) ^ 2 * (t.a₆ / (s : K) ^ 2)
      field_simp [s.ne_zero])

/-- **The graph character along `ι`**: `χ_{tateDataX} ∘ ι = χ_{tateDataCover}` on `Π^tp_X̲`
(naturality of tfg's deck character along the cover and along the transport `tempPiXEquiv`). -/
theorem character_iota (γ : TempPi (galoisData E ℓ M false) O V hV) :
    TateObject.character (A := (dataX t.tateCurve).A) (tateDataX O hO hs h12)
        (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) (iota hgp hC O hV γ) =
      TateObject.character (A := (galoisData E ℓ M false).A)
        (tateDataCover h12 hs hO ℓ M hC) V hV γ := by
  haveI := subsingleton_A_of_le (dataX t.tateCurve) le_rfl
  have h₁ := character_tempPiEquiv (dataXG E) (dataX t.tateCurve) (omegaEquiv hC)
    (map_mem_A₀ (omegaEquiv hC).toAlgHom (omegaEquiv_xG_mem hC))
    (map_mem_A₀ (omegaEquiv hC).symm.toAlgHom (omegaEquiv_symm_mem hC))
    (mem_L_iff hC) O (mem_valX hC) hV (tateDataX O hO hs h12) (coverTempMap E hgp O hV γ)
  refine h₁.trans ?_
  letI := coverAlgebra E hgp
  haveI : IsScalarTower K (dataXG E).R (galoisData E ℓ M false).R :=
    IsScalarTower.of_algebraMap_eq fun c => ((coverAlg E hgp).commutes c).symm
  haveI : IsScalarTower (dataXG E).R (galoisData E ℓ M false).R (Ω E) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine (TateObject.character_temperedPi1Map (coverOrbMap E hgp) _ V hV γ).trans ?_
  refine congrArg (fun D => TateObject.character (A := (galoisData E ℓ M false).A) D V hV γ)
    (tateData_ext rfl rfl rfl ?_ ?_)
  · apply CoordRing.ext
    change (omegaEquiv hC).symm (algebraMap (dataX t.tateCurve).R _ (xX t)) = _
    rw [algebraMap_xX, omegaEquiv_symm_coordT]
    rfl
  · apply CoordRing.ext
    change (omegaEquiv hC).symm (algebraMap (dataX t.tateCurve).R _ (yX t)) = _
    rw [algebraMap_yX, ← hemiOmegaEquiv_yG_eq, ← omegaEquiv_yMod hC, AlgEquiv.symm_apply_apply]
    rfl

/-- **The `Π^tp_Y`-half of `ThetaYddCompat`**: `ι` maps the kernel of the graph character of
`X̲` into MR14's `Π^tp_Y` (`TateObject.piY` of `tateDataX`); in fact `ι⁻¹(Π^tp_Y) = Ker χ`. -/
theorem comap_iota_piY :
    (TateObject.piY (A := (dataX t.tateCurve).A) (tateDataX O hO hs h12) (valX hC (V := V))
        (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)).comap (iota hgp hC O hV) =
      (TateObject.character (A := (galoisData E ℓ M false).A)
        (tateDataCover h12 hs hO ℓ M hC) V hV).ker := by
  ext γ
  rw [Subgroup.mem_comap, TateObject.piY, MonoidHom.mem_ker, MonoidHom.mem_ker,
    character_iota h12 hs hO hgp hC hV]

end Cover

end CoordChange

end Iut.EtaleTheta
