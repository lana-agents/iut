/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.PivBad
import Iut.Multiradial.PrimeStrip.PivTate
import Iut.Multiradial.PrimeStrip.BasePoint
import TemperedFundamentalGroups.Tempered.GaloisQuotient

/-!
# H3 at `V^bad` from the countability input (MR20, MR18)

`PrimeStrip/PivBad.lean` reduced H3 (`PiToGQuotient D v`, `Π_v ↠ G_v` a quotient map) at
`v ∈ V^bad` to a compact lift. This file builds the compact lift by a change of base point and
reduces H3 at `v ∈ V^bad` to `PivCountable D v` and two further inputs.

**No orbifold case.** `X̲_v` has `± = false` (`Xv_pm`), so its Galois data `DGv D v` has
`H_L = H` by definition (both are `Hgp … false`): tfg's `Kummer.galA` applies as it is
(`DGv_HL`).

**Base point.** iut's `Π_v` is `Kummer.TempPi` at the base point `Vv D v`
(`AffineOrbifold.V`, an arbitrary extension of the valuation of `K_v`). tfg's compact lift
`Kummer.galA` needs a base point `V' ≤ A` over a `K_v`-rational point `A` (a `RatPoint`).

* `quotient_of_conj`: the quotient property transfers along an isomorphism `T ≃ₜ* T'` which
  intertwines the two maps up to an inner automorphism of the target;
* **`tempQuotient_of_ratPoint`** (any Galois data with `H_L = H`): given a rational point,
  `GalFibreSurj` and a dominating sequence of pointed Galois objects at `V`, the map
  `Π^tp_V → G_k` is surjective with open images of open subgroups: choose `V' ≤ A`
  (`ValuationSubring.exists_le_comap_eq`), compare `tempFibre V ≅ tempFibre V'`
  (`exists_tempFibre_iso`), use the compact lift `D_A → Π^tp_{V'}` (`Kummer.galA`,
  `Kummer.piToGk_galA_surjective`) at `V'`, and transport by conjugation
  (`temperedToEtale_conjEquiv`);
* `quotient_of_ker`: the quotient property transfers from `a ∘ t` to `b ∘ j ∘ t` when
  `ker a ⊆ ker (b ∘ j)`, `j` is an isomorphism, `b` is surjective and its source compact;
* `pi1EquivOfEq_mk`, `pi1EquivC_mk`, `pi1Equiv_symm_mk`: the identifications of the genuine
  fundamental group with tfg's `Pi D` on representatives;
* `piToGX_pi1Equiv_eq_one`: an element of `Pi D` acting trivially on `k̄` (`piToGk`) maps to `1`
  under `π₁(X) → G_v`;
* **`piTempToGX_quotient`**, **`piToGQuotient_of_pivCountable`**: H3 at `v ∈ V^bad` from
  `PivCountable D v`, `PivGalSurj D v` and `PivRatPoint D v`.

What remains for H3 at `V^bad`: `PivCountable D v` (MR18, `PrimeStrip/PivTemp.lean`),
`PivGalSurj D v` (tempered Galois theory, `GalFibreSurj` in `PrimeStrip/BasePoint.lean`) and
`PivRatPoint D v` (a place of `Ω` over a `K_v`-rational point of the curve `X̲_v`, e.g. over the
origin of `E_v / M`).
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

open TemperedFundamentalGroups.Kummer KummerTheory.Curve CurvesJacobian.Kummer

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  (O : ValuationSubring k) [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
  [Algebra.Smooth k D.R] [IsDomain D.R] [Finite D.A]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)
  (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim D.R = 1)

include hp hR in
/-- **`Π^tp_V → G_k` is a quotient map, from a rational point and the countability input**
(scheme case `H_L = H`): given a `k`-rational point `x`, `GalFibreSurj` and a sequence of
pointed orbifold Galois objects at `V` dominating all of them, `Π^tp_V → G_k` is surjective and
maps open subgroups to open subgroups. -/
theorem tempQuotient_of_ratPoint (hHL : D.HL = D.H) (x : RatPoint D)
    (hctbl : ∃ s : ℕ → PtGal (tempFibre O D.R D.A V hV) (galO O D.R D.A Ω),
      ∀ q, ∃ n, Nonempty (s n ⟶ q))
    (hsurj : GalFibreSurj O D.R D.A Ω) :
    Function.Surjective ((piToGk D).comp (tempToPi D O V hV)) ∧
      ∀ U : Subgroup (TempPi D O V hV), IsOpen (U : Set (TempPi D O V hV)) →
        IsOpen (U.map ((piToGk D).comp (tempToPi D O V hV)) : Set (Gk k Ω)) := by
  obtain ⟨V', hV'A, hV'⟩ := ValuationSubring.exists_le_comap_eq (A := x.A) (O := O)
    (hk := x.hk) (hkres := fun _ => rfl)
  obtain ⟨η⟩ := exists_tempFibre_iso V hV V' hV' hp hR hctbl hsurj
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

/-! ### The genuine fundamental group on representatives -/

namespace GenuineRep

open Iut.Anabelian.Genuine

section Transport

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]

/-- `pi1EquivOfEq` on representatives. -/
lemma pi1EquivOfEq_mk {F F' : IntermediateField K Ω} (h : F = F') [IsGalois F Ω] [IsGalois F' Ω]
    {H : Subgroup (Ω ≃ₐ[F] Ω)} {S : Set (Ω ≃ₐ[F] Ω)} (hH : IsClosed (H : Set (Ω ≃ₐ[F] Ω)))
    {H' : Subgroup (Ω ≃ₐ[F'] Ω)} {S' : Set (Ω ≃ₐ[F'] Ω)}
    (hH' : IsClosed (H' : Set (Ω ≃ₐ[F'] Ω)))
    (hHH : ∀ σ, σ ∈ H ↔ galEquivOfEq h σ ∈ H') (hSS : ∀ σ, σ ∈ S ↔ galEquivOfEq h σ ∈ S')
    (σ : H) :
    pi1EquivOfEq h hH hH' hHH hSS (QuotientGroup.mk σ : GaloisPi1.pi1 H S hH) =
      (QuotientGroup.mk ⟨galEquivOfEq h σ.1, (hHH σ.1).1 σ.2⟩ : GaloisPi1.pi1 H' S' hH') := by
  subst h
  have e : ∀ τ, galEquivOfEq (rfl : F = F) τ = τ := fun τ =>
    AlgEquiv.ext fun x => galEquivOfEq_apply rfl τ x
  obtain rfl : H = H' := Subgroup.ext fun τ => (hHH τ).trans (by rw [e])
  obtain rfl : S = S' := Set.ext fun τ => (hSS τ).trans (by rw [e])
  have hσ : (⟨galEquivOfEq rfl σ.1, (hHH σ.1).1 σ.2⟩ : H) = σ := Subtype.ext (e σ.1)
  rw [hσ]
  rfl

/-- A cast of `GaloisPi1.pi1` along an equality of the sets of generators, on representatives. -/
lemma pi1_mpr_mk {P : Type u} [Field P] [Algebra P Ω] [IsGalois P Ω]
    (H : Subgroup (Ω ≃ₐ[P] Ω)) (hH : IsClosed (H : Set (Ω ≃ₐ[P] Ω))) {S S' : Set (Ω ≃ₐ[P] Ω)}
    (h : S' = S) (σ : H) :
    (Eq.mpr (id (congrArg (fun S'' => GaloisPi1.pi1 H S hH ≃ₜ* GaloisPi1.pi1 H S'' hH) h))
      (ContinuousMulEquiv.refl _)) (QuotientGroup.mk σ : GaloisPi1.pi1 H S hH) =
      (QuotientGroup.mk σ : GaloisPi1.pi1 H S' hH) := by
  subst h
  rfl

end Transport

variable {k : Type u} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]
  (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point) (pm : Bool)

attribute [local instance low] Classical.propDecidable

/-- `pi1EquivC` on representatives. -/
lemma pi1EquivC_mk (σ : Hgp E ℓ M pm) :
    pi1EquivC E ℓ M pm (QuotientGroup.mk σ : pi1Of E ℓ M pm) =
      (QuotientGroup.mk σ : pi1C E ℓ M pm) :=
  pi1_mpr_mk _ _ _ σ

/-- `pi1Equiv` on representatives. -/
lemma pi1Equiv_mk (σ : Hgp E ℓ M pm) :
    pi1Equiv E ℓ M pm (QuotientGroup.mk σ : pi1Of E ℓ M pm) =
      (QuotientGroup.mk ⟨galEquiv E σ.1, (mem_galoisData_H E σ.1).2 σ.2⟩ :
        GaloisPi1.pi1 (galoisData E ℓ M pm).H (galoisData E ℓ M pm).S
          (galoisData E ℓ M pm).isClosed_H) :=
  pi1EquivOfEq_mk _ _ _ _ _ σ

/-- `pi1Equiv⁻¹` on representatives. -/
lemma pi1Equiv_symm_mk (h : (galoisData E ℓ M pm).H) :
    (pi1Equiv E ℓ M pm).symm (QuotientGroup.mk h :
        GaloisPi1.pi1 (galoisData E ℓ M pm).H (galoisData E ℓ M pm).S
          (galoisData E ℓ M pm).isClosed_H) =
      (QuotientGroup.mk ⟨(galEquiv E).symm h.1, h.2⟩ : pi1Of E ℓ M pm) := by
  rw [ContinuousMulEquiv.symm_apply_eq, pi1Equiv_mk]
  congr 1
  exact Subtype.ext ((galEquiv E).apply_symm_apply h.1).symm

end GenuineRep

/-! ### `Π_v → G_v` through tfg's `Pi D` -/

section ConstGal

open KummerTheory.Curve Iut.Anabelian.Genuine GenuineRep

variable {k : Type} [Field k] [CharZero k] (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
  [Algebra.IsAlgebraic ℚ_[p] k]

attribute [local instance low] Classical.propDecidable

/-- `Pi D ≃ₜ* π₁(X)` for the Galois data of a curve `X = (E, ℓ, M, false)`. -/
def piEquivGenuine (X : Orbicurve k) :
    GaloisPi1.pi1 (galoisData X.E X.level X.M X.pm).H (galoisData X.E X.level X.M X.pm).S
        (galoisData X.E X.level X.M X.pm).isClosed_H ≃ₜ* X.genuinePi1 :=
  (pi1Equiv X.E X.level X.M X.pm).symm.trans (pi1EquivC X.E X.level X.M X.pm)

/-- **An element of `Pi D` acting trivially on `k̄` maps to `1` in `G_v`.** -/
theorem piToGX_piEquivGenuine_eq_one (X : Orbicurve k)
    (π : GaloisPi1.pi1 (galoisData X.E X.level X.M X.pm).H (galoisData X.E X.level X.M X.pm).S
        (galoisData X.E X.level X.M X.pm).isClosed_H)
    (hπ : piToGk (galoisData X.E X.level X.M X.pm) π = 1) :
    piToGX X p (piEquivGenuine X π) = 1 := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective π
  have hres : resConst X ((galEquiv X.E).symm h.1) = 1 := by
    refine AlgEquiv.ext fun c => Subtype.ext ?_
    change (CurvesJacobian.Cusp.galResConst (xG X.E) (galEquiv X.E ((galEquiv X.E).symm h.1)) c :
      Ω X.E) = c
    rw [ContinuousMulEquiv.apply_symm_apply, CurvesJacobian.Cusp.galResConst_apply]
    have e := algebraMap_hToGk_apply (galoisData X.E X.level X.M X.pm) h c
    have h1 : hToGk (galoisData X.E X.level X.M X.pm) h = 1 := hπ
    rw [h1] at e
    exact e.symm
  change galK X p (piConstX X (pi1EquivC X.E X.level X.M X.pm
    ((pi1Equiv X.E X.level X.M X.pm).symm (QuotientGroup.mk h)))) = 1
  rw [pi1Equiv_symm_mk, pi1EquivC_mk]
  change galK X p (resConst X ((galEquiv X.E).symm h.1)) = 1
  rw [hres, map_one]

variable [IsDiscreteValuationRing (canonicalValuationSubring k)]
  [IsAdicComplete (maximalIdeal (canonicalValuationSubring k)) (canonicalValuationSubring k)]
  [PerfectField (ResidueField (canonicalValuationSubring k))]

/-- The quotient property for the tempered presentation `P`, from the one for tfg's map
`Π^tp → Pi D → G_k`. -/
theorem quotient_of_presentation (X : Orbicurve k)
    (P : Σ Y : TemperedFundamentalGroups.AffineOrbifold k,
      {φ : Y.etalePi1 →* X.genuinePi1 // Continuous φ})
    (hP : P = ⟨Genuine.orbifold X.E X.level X.M X.pm,
      ((Genuine.etaleEquiv X.E X.level X.M X.pm).trans
        (Genuine.pi1EquivC X.E X.level X.M X.pm)).toMulEquiv.toMonoidHom,
      ((Genuine.etaleEquiv X.E X.level X.M X.pm).trans
        (Genuine.pi1EquivC X.E X.level X.M X.pm)).continuous⟩)
    (h : Function.Surjective ((piToGk (galoisData X.E X.level X.M X.pm)).comp
        (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M X.pm)
          (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
          (tempV_comap X.E X.level X.M X.pm))) ∧
      ∀ U : Subgroup (TemperedFundamentalGroups.Kummer.TempPi (galoisData X.E X.level X.M X.pm)
          (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
          (tempV_comap X.E X.level X.M X.pm)), IsOpen (U : Set _) →
        IsOpen (U.map ((piToGk (galoisData X.E X.level X.M X.pm)).comp
          (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M X.pm)
            (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
            (tempV_comap X.E X.level X.M X.pm))) : Set (Gk k (Ω X.E)))) :
    Function.Surjective ((piToGX X p).comp (P.2.1.comp
        (P.1.temperedToEtale (canonicalValuationSubring k)))) ∧
      ∀ U : Subgroup (P.1.canonicalTemperedPi1), IsOpen (U : Set _) →
        IsOpen (U.map ((piToGX X p).comp (P.2.1.comp
          (P.1.temperedToEtale (canonicalValuationSubring k)))) : Set _) := by
  subst hP
  exact quotient_of_ker _ _ (continuous_piToGk _) (piEquivGenuine X) (piToGX X p)
    (continuous_piToGX X p) ((piToGX_surjective X p).comp (piEquivGenuine X).surjective)
    (piToGX_piEquivGenuine_eq_one p X) _ (fun _ => by rfl) h

/-- **H3 for the tempered `π₁` of a model orbicurve**, from tfg's form of it for the Galois
presentation at the base point `tempV`. -/
theorem piTempToGX_quotient (X : Orbicurve k)
    (h : Function.Surjective ((piToGk (galoisData X.E X.level X.M X.pm)).comp
        (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M X.pm)
          (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
          (tempV_comap X.E X.level X.M X.pm))) ∧
      ∀ U : Subgroup (TemperedFundamentalGroups.Kummer.TempPi (galoisData X.E X.level X.M X.pm)
          (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
          (tempV_comap X.E X.level X.M X.pm)), IsOpen (U : Set _) →
        IsOpen (U.map ((piToGk (galoisData X.E X.level X.M X.pm)).comp
          (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M X.pm)
            (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
            (tempV_comap X.E X.level X.M X.pm))) : Set (Gk k (Ω X.E)))) :
    Function.Surjective (piTempToGX X p) ∧
      ∀ U : Subgroup X.temperedPi1, IsOpen (U : Set X.temperedPi1) →
        IsOpen (U.map (piTempToGX X p) : Set (PAdicGalois.GK p (Lfield p k))) :=
  quotient_of_presentation p X _ X.temperedPresentation_of_charZero h

end ConstGal

/-! ### H3 at `v ∈ V^bad` -/

section Theta

open KummerTheory.Curve CurvesJacobian.Kummer

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

attribute [local instance low] Classical.propDecidable

/-- **No orbifold case at `V^bad`**: the Galois data of `X̲_v` has `H_L = H` (`X̲_v` is a curve,
`Xv_pm`; both groups are `Hgp … false`). -/
lemma DGv_HL : (DGv D v).HL = (DGv D v).H := rfl

/-- **Input: surjectivity on fibres** of morphisms between orbifold Galois objects of the
presentation of `X̲_v`, at every base point (`GalFibreSurj`). -/
def PivGalSurj : Prop :=
  GalFibreSurj (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
    (Genuine.Ω (Xv D v).E)

-- TODO(MR20): prove `PivRatPoint D v`: a place of `Ω` over a `K_v`-rational point of `X̲_v`, e.g.
-- over the origin of `E_v / M` (a cusp, as in `Iut/EtaleTheta/Env/CuspBasePoint.lean` for the Tate
-- model), with rational residues on the function field `L_X` of `X̲_v`.
/-- **Input: a rational point** of `X̲_v` (a `RatPoint` of its Galois data: a place of `Ω`
containing `K_v` whose residues on the function field of `X̲_v` lie in `K_v`). -/
def PivRatPoint : Prop := Nonempty (RatPoint (DGv D v))

/-- `PivCountable D v` as the hypothesis `hctbl` for the Galois data `DGv D v`. -/
lemma hctbl_of_pivCountable (hc : PivCountable D v) :
    ∃ s : ℕ → PtGal (tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
        (Vv D v) (Vv_comap D v))
      (galO (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
        (Genuine.Ω (Xv D v).E)), ∀ q, ∃ n, Nonempty (s n ⟶ q) := by
  have key : ∀ X : Orbicurve (Kv D v), X.pm = false → tempCountable X →
      ∃ s : ℕ → PtGal (tempFibre (canonicalValuationSubring (Kv D v))
          (Genuine.galoisData X.E X.level X.M false).R
          (Genuine.galoisData X.E X.level X.M false).A
          (Genuine.tempV X.E X.level X.M false) (Genuine.tempV_comap X.E X.level X.M false))
        (galO (canonicalValuationSubring (Kv D v)) (Genuine.galoisData X.E X.level X.M false).R
          (Genuine.galoisData X.E X.level X.M false).A (Genuine.Ω X.E)),
        ∀ q, ∃ n, Nonempty (s n ⟶ q) := by
    rintro ⟨E, _, ℓ, M, pm⟩ hpm hX
    change pm = false at hpm
    subst hpm
    exact hX
  exact key (Xv D v) (Xv_pm D v) hc

/-- **`Π_v → G_v` in tfg's form at `V^bad`**, from the three inputs. -/
theorem tempPiv_quotient (hc : PivCountable D v) (hs : PivGalSurj D v) (hr : PivRatPoint D v) :
    Function.Surjective ((piToGk (DGv D v)).comp
        (TemperedFundamentalGroups.Kummer.tempToPi (DGv D v) (canonicalValuationSubring (Kv D v))
          (Vv D v) (Vv_comap D v))) ∧
      ∀ U : Subgroup (TempPiv D v), IsOpen (U : Set (TempPiv D v)) →
        IsOpen (U.map ((piToGk (DGv D v)).comp
          (TemperedFundamentalGroups.Kummer.tempToPi (DGv D v)
            (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v))) :
          Set (Gk (Kv D v) (Genuine.Ω (Xv D v).E))) := by
  haveI : Algebra.Smooth (Kv D v) (DGv D v).R := Pi1.Orbifold.GaloisData.smooth_R _
  haveI : IsDomain (DGv D v).R := inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)
  haveI : Finite (DGv D v).A := inferInstanceAs (Finite (Genuine.galoisData _ _ _ false).A)
  obtain ⟨x⟩ := hr
  exact tempQuotient_of_ratPoint (DGv D v) _ (Vv D v) (Vv_comap D v)
    (AdicCompletion.exists_prime_canonical (D.V.sectFin v).maximalIdeal)
    (Pi1.Orbifold.GaloisData.ringKrullDim_R _) (DGv_HL D v) x (hctbl_of_pivCountable D v hc) hs

/-- **H3 at `v ∈ V^bad` from `PivCountable`** (and `PivGalSurj`, `PivRatPoint`): `Π_v → G_v` is
surjective and maps open subgroups to open subgroups. -/
theorem piToGQuotient_of_pivCountable (hv : v ∈ D.VBad) (hc : PivCountable D v)
    (hs : PivGalSurj D v) (hr : PivRatPoint D v) : PiToGQuotient D v := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  have key := piTempToGX_quotient (pv D v) (Xv D v) (by
    rw [show (Xv D v).pm = false from Xv_pm D v]
    exact tempPiv_quotient D v hc hs hr)
  unfold PiToGQuotient piToG Piv piData
  rw [if_pos hv]
  exact key

end Theta

end PrimeStrip

end Multiradial

end Iut
