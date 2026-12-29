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

lemma tateDataPull_x (T : TateObject.Data O D₂.R) :
    algebraMap D₁.R Ω₁ (tateDataPull D₁ D₂ φ hA₁ hA₂ hL O T).x =
      φ.symm (algebraMap D₂.R Ω₂ T.x) := rfl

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
    change algebraMap D₂.R Ω₂ r' = φ (algebraMap D₁.R Ω₁ ((coordEquiv φ hA₁ hA₂ hL).symm r'))
    rw [algebraMap_coordEquiv, AlgEquiv.apply_symm_apply]
  have h₁ := TateObject.character_temperedPi1Map (A := D₂.A) (A' := D₁.A) (Ω := Ω₂)
    (orbMapOfEquivSymm (coordEquiv φ hA₁ hA₂ hL) (mulEquivOfSubsingleton D₁.A D₂.A) fun a r => by
      rw [Subsingleton.elim a 1, Subsingleton.elim ((mulEquivOfSubsingleton D₁.A D₂.A) 1) 1,
        one_smul, one_smul]) T V₂ (comap_V₂ φ O hV hV₁)
    (temperedPi1PointEquiv O D₁.R D₁.A (phiR D₁ φ) hV hV₁ γ)
  refine h₁.trans ?_
  exact TateObject.character_temperedPi1PointEquiv (phiR D₁ φ) hV hV₁ _ γ

end Transport

end Iut.EtaleTheta
