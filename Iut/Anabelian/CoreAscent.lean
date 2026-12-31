/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import OrbicurveCores.Genuine.Transfer.SpreadDescent

/-!
# Ascent of the hemi-elliptic core along algebraic extensions

WIP.
-/

noncomputable section

open TensorProduct AffOrbicurve Polynomial OrbicurveCores OrbicurveCores.Genuine
  OrbicurveCores.Transfer

namespace Iut.Anabelian.CoreAscent

section Res

variable {k k' : Type} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']

/-- **Restriction of scalars** of an affine orbicurve along a finite extension `k'/k`: the same
coordinate ring and multiplicities, viewed over `k`. -/
abbrev res (Z : AffOrbicurve k') : AffOrbicurve k :=
  letI : Algebra k Z.A := ((algebraMap k' Z.A).comp (algebraMap k k')).toAlgebra
  haveI : IsScalarTower k k' Z.A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  { A := Z.A
    finiteType := Algebra.FiniteType.trans (S := k') inferInstance inferInstance
    not_isField := Z.not_isField
    mult := Z.mult
    mult_pos := Z.mult_pos
    finite_mult := Z.finite_mult }

/-- A finite étale morphism over `k'` is a finite étale morphism of the restrictions. -/
def resHom {Y C : AffOrbicurve k'} (q : Hom Y C) : Hom (res (k := k) Y) (res C) where
  f := { q.f.toRingHom with commutes' := fun c => q.f.commutes (algebraMap k k' c) }
  injective := q.injective
  isIntegral := q.isIntegral
  etale := q.etale

@[simp] lemma resHom_f_apply {Y C : AffOrbicurve k'} (q : Hom Y C) (a : C.A) :
    (resHom (k := k) q).f a = q.f a := rfl

end Res

/-- A formally unramified map of finite type has ramification index `1` at every prime. -/
lemma ramificationIdx_eq_one_of_formallyUnramified {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.FormallyUnramified) (hft : f.FiniteType) (w : Ideal B) [w.IsPrime] :
    (letI := f.toAlgebra; w.ramificationIdx A) = 1 := by
  letI := f.toAlgebra
  haveI : Algebra.FormallyUnramified A B := hf
  haveI : Algebra.FiniteType A B := hft
  exact Ideal.ramificationIdx_eq_one w A

section Compare

variable {k k' : Type} [Field k] [CharZero k] [Field k'] [CharZero k'] [Algebra k k']
  [FiniteDimensional k k']

/-- `a ↦ 1 ⊗ a`, `A → k' ⊗_k A`, is formally unramified and finite (base change of the finite
separable `k → k'`). -/
lemma includeRight_props (A : Type) [CommRing A] [Algebra k A] :
    (Algebra.TensorProduct.includeRight : A →ₐ[k] k' ⊗[k] A).toRingHom.FormallyUnramified ∧
      (Algebra.TensorProduct.includeRight : A →ₐ[k] k' ⊗[k] A).toRingHom.Finite := by
  haveI : Algebra.FormallyUnramified k k' := Algebra.FormallyUnramified.of_isSeparable k k'
  have heq : (Algebra.TensorProduct.includeRight : A →ₐ[k] k' ⊗[k] A).toRingHom =
      (Algebra.TensorProduct.comm k A k').toRingHom.comp (algebraMap A (A ⊗[k] k')) := by
    ext a
    simp
  rw [heq]
  refine ⟨?_, ?_⟩
  · exact (RingHom.FormallyUnramified.formallyUnramified_algebraMap.mpr inferInstance).comp
      (RingHom.FormallyUnramified.of_surjective (Algebra.TensorProduct.comm k A k').surjective)
  · exact (RingHom.Finite.of_surjective _ (Algebra.TensorProduct.comm k A k').surjective).comp
      (RingHom.finite_algebraMap.mpr inferInstance)

variable (k') in
/-- `a ↦ [1 ⊗ a]`, `A_Y → (k' ⊗_k A_Y)/𝔭`, for a minimal prime `𝔭`. -/
def rhoC (Y : AffOrbicurve k) (𝔭 : Ideal (k' ⊗[k] Y.A)) : Y.A →+* (k' ⊗[k] Y.A) ⧸ 𝔭 :=
  (Ideal.Quotient.mk 𝔭).comp (Algebra.TensorProduct.includeRight : Y.A →ₐ[k] k' ⊗[k] Y.A).toRingHom

lemma rhoC_injective (Y : AffOrbicurve k) {𝔭 : Ideal (k' ⊗[k] Y.A)}
    (h𝔭 : 𝔭 ∈ minimalPrimes (k' ⊗[k] Y.A)) : Function.Injective (rhoC k' Y 𝔭) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have h1 : (1 : k') ⊗ₜ[k] a ∈ 𝔭 := Ideal.Quotient.eq_zero_iff_mem.mp ha
  exact (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h𝔭).ne_of_mem h1
    (one_tmul_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha0)) rfl

lemma rhoC_props (Y : AffOrbicurve k) (𝔭 : Ideal (k' ⊗[k] Y.A)) :
    (rhoC k' Y 𝔭).FormallyUnramified ∧ (rhoC k' Y 𝔭).Finite := by
  obtain ⟨h1, h2⟩ := includeRight_props (k := k) (k' := k') Y.A
  exact ⟨h1.comp (RingHom.FormallyUnramified.of_surjective Ideal.Quotient.mk_surjective),
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp h2⟩

end Compare

end Iut.Anabelian.CoreAscent
