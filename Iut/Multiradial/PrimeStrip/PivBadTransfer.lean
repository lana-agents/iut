/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.PivBad
import Iut.Multiradial.PrimeStrip.GalOI
import TemperedFundamentalGroups.Tempered.GaloisQuotient
import CurvesJacobian.Kummer.JacobianPi1

/-!
# Transfer of the quotient property; H3 at a rational base point, moved to any base point

* `quotient_of_conj`: the quotient property (surjective, open images of open subgroups)
  transfers along an isomorphism intertwining two maps up to an inner automorphism;
* `quotient_of_ker`: it transfers from `a ∘ t` to `b ∘ j ∘ t` when `ker a ⊆ ker (b ∘ j)`;
* **`tempQuotient_of_ratPoint`**: for Galois data with `H_L = H`, a rational point,
  `GalFibreSurjOI` (for tfg's open-immersion class `galOI`, since WP-GALOI; before, the refuted
  `GalFibreSurj` for `galO`) and a dominating sequence of pointed Galois objects at `V`, the map
  `Π^tp_V → G_k` is surjective with open images of open subgroups (compact lift `Kummer.galA` at a
  base point `V' ≤ A`, moved to `V` by `exists_tempFibre_isoOI`).
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory NumberField TemperedFundamentalGroups Iut.Anabelian Iut.Frobenioid
  IsLocalRing Pi1.Orbifold TemperedFundamentalGroups.GaloisLimit

universe u


/-! ### Transfer of the quotient property -/

/-- **The quotient property along a conjugation.** Let `c : T ≃ₜ* T'` and `f : T →* H`,
`f' : T' →* H` with `f' (c σ) = g f(σ) g⁻¹`. If `f'` is surjective with open images of open
subgroups, so is `f`. -/
theorem quotient_of_conj {T T' H : Type*} [Group T] [TopologicalSpace T] [Group T']
    [TopologicalSpace T'] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : T →* H) (f' : T' →* H) (c : T ≃ₜ* T') (g : H) (hc : ∀ σ, f' (c σ) = g * f σ * g⁻¹)
    (h : Function.Surjective f' ∧
      ∀ U : Subgroup T', IsOpen (U : Set T') → IsOpen (U.map f' : Set H)) :
    Function.Surjective f ∧ ∀ U : Subgroup T, IsOpen (U : Set T) → IsOpen (U.map f : Set H) := by
  have hf : ∀ σ, f σ = g⁻¹ * f' (c σ) * g := fun σ => by rw [hc]; group
  refine ⟨fun y => ?_, fun U hU => ?_⟩
  · obtain ⟨σ', hσ'⟩ := h.1 (g * y * g⁻¹)
    refine ⟨c.symm σ', ?_⟩
    rw [hf, ContinuousMulEquiv.apply_symm_apply, hσ']
    group
  · have hU' : IsOpen ((U.map c.toMulEquiv.toMonoidHom : Subgroup T') : Set T') := by
      rw [Subgroup.coe_map]
      exact c.toHomeomorph.isOpenMap _ hU
    have ho := h.2 _ hU'
    have heq : (U.map f : Set H) = (fun x => g⁻¹ * x * g) ''
        ((U.map c.toMulEquiv.toMonoidHom).map f' : Set H) := by
      ext y
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        exact ⟨f' (c σ), ⟨c σ, ⟨σ, hσ, rfl⟩, rfl⟩, (hf σ).symm⟩
      · rintro ⟨_, ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩, rfl⟩
        exact ⟨σ, hσ, hf σ⟩
    rw [heq]
    exact ((Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g)).isOpenMap _ ho

/-- **The quotient property along a kernel inclusion.** Let `t : T →* P₀`, `a : P₀ →* H₁`
continuous, `j : P₀ ≃ₜ* P` with `P` compact, and `b : P →* H₂` continuous and surjective with
`ker a ⊆ ker (b ∘ j)`. If `a ∘ t` is surjective with open images of open subgroups, so is
`f = b ∘ j ∘ t`. -/
theorem quotient_of_ker {T P₀ P H₁ H₂ : Type*} [Group T] [TopologicalSpace T] [Group P₀]
    [TopologicalSpace P₀] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [Group H₁] [TopologicalSpace H₁] [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
    [T2Space H₂] (t : T →* P₀) (a : P₀ →* H₁) (ha : Continuous a) (j : P₀ ≃ₜ* P) (b : P →* H₂)
    (hb : Continuous b) (hbs : Function.Surjective b) (hker : ∀ π, a π = 1 → b (j π) = 1)
    (f : T →* H₂) (hf : ∀ τ, f τ = b (j (t τ)))
    (h : Function.Surjective (a.comp t) ∧
      ∀ U : Subgroup T, IsOpen (U : Set T) → IsOpen (U.map (a.comp t) : Set H₁)) :
    Function.Surjective f ∧ ∀ U : Subgroup T, IsOpen (U : Set T) → IsOpen (U.map f : Set H₂) := by
  have hab : ∀ π π', a π = a π' → b (j π) = b (j π') := fun π π' hππ' => by
    have := hker (π⁻¹ * π') (by rw [map_mul, map_inv, hππ', inv_mul_cancel])
    rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_one] at this
    exact this
  refine ⟨fun y => ?_, fun U hU => ?_⟩
  · obtain ⟨p, rfl⟩ := hbs y
    obtain ⟨τ, hτ⟩ := h.1 (a (j.symm p))
    refine ⟨τ, ?_⟩
    rw [hf, hab (t τ) (j.symm p) hτ, ContinuousMulEquiv.apply_symm_apply]
  · set W : Subgroup H₁ := U.map (a.comp t)
    have hW₀ : IsOpen ((W.comap a : Subgroup P₀) : Set P₀) := by
      rw [Subgroup.coe_comap]
      exact (h.2 U hU).preimage ha
    have hW₁ : IsOpen (((W.comap a).map j.toMulEquiv.toMonoidHom : Subgroup P) : Set P) := by
      rw [Subgroup.coe_map]
      exact j.toHomeomorph.isOpenMap _ hW₀
    have heq : U.map f = ((W.comap a).map j.toMulEquiv.toMonoidHom).map b := by
      ext y
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        exact ⟨j (t τ), ⟨t τ, ⟨τ, hτ, rfl⟩, rfl⟩, (hf τ).symm⟩
      · rintro ⟨_, ⟨π, ⟨τ, hτ, hτπ⟩, rfl⟩, rfl⟩
        exact ⟨τ, hτ, (hf τ).trans (hab _ _ hτπ)⟩
    rw [heq]
    exact isOpen_map_of_compactSpace b hb hbs _ hW₁

/-! ### H3 at a base point over a rational point, transported to any base point -/

section Kummer

open TemperedFundamentalGroups.Kummer KummerTheory.Curve CurvesJacobian.Kummer AffOrbicurve

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  (O : ValuationSubring k) [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
  [Algebra.Smooth k D.R] [IsDomain D.R] [Finite D.A]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)
  (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim D.R = 1)

set_option synthInstance.maxHeartbeats 200000 in
-- `DivisionMonoid (Pi D)` (a quotient of a subgroup of a Galois group) is slow to find
include hp hR in
/-- **`Π^tp_V → G_k` is a quotient map, from a rational point and the countability input**
(scheme case `H_L = H`): given a `k`-rational point `x`, `GalFibreSurjOI` and a sequence of
pointed orbifold Galois objects at `V` dominating all of them, `Π^tp_V → G_k` is surjective and
maps open subgroups to open subgroups. -/
theorem tempQuotient_of_ratPoint (hHL : D.HL = D.H) (x : RatPoint D)
    (hctbl : ∃ s : ℕ → PtGal (tempFibre O D.R D.A V hV) (galO O D.R D.A Ω),
      ∀ q, ∃ n, Nonempty (s n ⟶ q))
    (hsurj : GalFibreSurjOI O D.R D.A Ω) :
    Function.Surjective ((piToGk D).comp (tempToPi D O V hV)) ∧
      ∀ U : Subgroup (TempPi D O V hV), IsOpen (U : Set (TempPi D O V hV)) →
        IsOpen (U.map ((piToGk D).comp (tempToPi D O V hV)) : Set (Gk k Ω)) := by
  obtain ⟨V', hV'A, hV'⟩ := ValuationSubring.exists_le_comap_eq (A := x.A) (O := O)
    (hk := x.hk) (hkres := fun _ => rfl)
  obtain ⟨η⟩ := exists_tempFibre_isoOI V hV V' hV' hp hR hctbl hsurj
  have hlift := quotient_of_compact_lift ((piToGk D).comp (tempToPi D O V' hV'))
    ((continuous_piToGk D).comp (continuous_tempToPi D O V' hV'))
    (galA D O V' hV' x.A x.hk x.hkres hHL hV'A)
    (continuous_galA D O V' hV' x.A x.hk x.hkres hHL hV'A)
    (piToGk_galA_surjective D O V' hV' x.A x.hk x.hkres x.hrat hHL hV'A)
  refine quotient_of_conj _ _ (FibreIso.conjEquiv η)
    (piToGk D (etaleToPi D (etaleTransport O D.R D.A V hV V' hV' η))) (fun σ => ?_) hlift
  change piToGk D (etaleToPi D (temperedToEtale O D.R D.A V' hV' (FibreIso.conjEquiv η σ))) =
    piToGk D (etaleToPi D (etaleTransport O D.R D.A V hV V' hV' η)) *
      piToGk D (etaleToPi D (temperedToEtale O D.R D.A V hV σ)) *
        (piToGk D (etaleToPi D (etaleTransport O D.R D.A V hV V' hV' η)))⁻¹
  rw [temperedToEtale_conjEquiv, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]

end Kummer

end PrimeStrip

end Multiradial

end Iut
