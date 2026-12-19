/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.Genuine.Theory
import Iut.Anabelian.Genuine.Orbifold

/-!
# The identifications of the genuine fundamental group on representatives

`pi1EquivOfEq_mk`, `pi1EquivC_mk`, `pi1Equiv_mk`, `pi1Equiv_symm_mk`: the isomorphisms
`Genuine.pi1EquivOfEq`, `Genuine.pi1EquivC`, `Genuine.pi1Equiv` on classes of representatives.

`Genuine.pi1EquivC` is a cast of the identity along `SgenC E ℓ M = Sgen E ℓ M`; it is handled
through `pi1EquivC_heq` (`HEq` with the identity) and lemmas for an abstract isomorphism
(`pi1_heq_refl_mk`, `pi1Of_heq_refl_mk`), never by unfolding the cast definitionally.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open Pi1.Orbifold

universe u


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
  have hσ : (⟨galEquivOfEq (rfl : F = F) σ.1, (hHH σ.1).1 σ.2⟩ : H) = σ := Subtype.ext (e σ.1)
  rw [hσ]
  rfl

/-- An isomorphism `GaloisPi1.pi1 H S ≃ₜ* GaloisPi1.pi1 H S'` (for `S = S'`) which is
heterogeneously equal to the identity, on representatives. -/
lemma pi1_heq_refl_mk {P : Type u} [Field P] [Algebra P Ω] [IsGalois P Ω]
    (H : Subgroup (Ω ≃ₐ[P] Ω)) (hH : IsClosed (H : Set (Ω ≃ₐ[P] Ω))) {S S' : Set (Ω ≃ₐ[P] Ω)}
    (hS : S = S') (e : GaloisPi1.pi1 H S hH ≃ₜ* GaloisPi1.pi1 H S' hH)
    (he : HEq e (ContinuousMulEquiv.refl (GaloisPi1.pi1 H S hH))) (σ : H) :
    e (QuotientGroup.mk σ : GaloisPi1.pi1 H S hH) =
      (QuotientGroup.mk σ : GaloisPi1.pi1 H S' hH) := by
  subst hS
  obtain rfl := eq_of_heq he
  rfl

end Transport

attribute [local instance low] Classical.propDecidable

variable {k : Type u} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]
  (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point) (pm : Bool)

/-- `pi1EquivC` is heterogeneously equal to the identity. -/
lemma pi1EquivC_heq :
    HEq (pi1EquivC E ℓ M pm) (ContinuousMulEquiv.refl
      (GaloisPi1.pi1 (Hgp E ℓ M pm) (Sgen E ℓ M) (isClosed_Hgp E ℓ M pm))) := by
  -- `pi1EquivC` is a cast (`Eq.mpr`) of the identity. Definitional unfolding of the cast makes
  -- the kernel compare `SgenC E ℓ M` and `Sgen E ℓ M` (K-like reduction of `Eq.rec`), which does
  -- not terminate in practice; so the cast is only ever matched syntactically (`cast_heq`).
  rw [pi1EquivC, id_eq, id_eq, eq_mpr_eq_cast]
  exact cast_heq _ _

/-- An isomorphism `pi1Of ≃ₜ* pi1C` heterogeneously equal to the identity, on representatives. -/
lemma pi1Of_heq_refl_mk (e : pi1Of E ℓ M pm ≃ₜ* pi1C E ℓ M pm)
    (he : HEq e
      (ContinuousMulEquiv.refl (GaloisPi1.pi1 (Hgp E ℓ M pm) (Sgen E ℓ M) (isClosed_Hgp E ℓ M pm))))
    (σ : Hgp E ℓ M pm) :
    e (QuotientGroup.mk σ : pi1Of E ℓ M pm) = (QuotientGroup.mk σ : pi1C E ℓ M pm) :=
  pi1_heq_refl_mk (Hgp E ℓ M pm) (isClosed_Hgp E ℓ M pm) (SgenC_of_charZero E ℓ M).symm e he σ

/-- `pi1EquivC` on representatives. -/
lemma pi1EquivC_mk (σ : Hgp E ℓ M pm) :
    pi1EquivC E ℓ M pm (QuotientGroup.mk σ : pi1Of E ℓ M pm) =
      (QuotientGroup.mk σ : pi1C E ℓ M pm) :=
  pi1Of_heq_refl_mk E ℓ M pm _ (pi1EquivC_heq E ℓ M pm) σ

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

end PrimeStrip

end Multiradial

end Iut
