/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.IsmField
import Iut.Multiradial.LogShell.PacketIntegral

noncomputable section
namespace Iut.Multiradial.LogShell
open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.LocalConstruct
open scoped TensorProduct Pointwise

section Gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
/-- conj -/
def ismConj (σ : G ≃ₜ* G) (β : IsmG G) : IsmG G := ⟨ismMap σ β, ismMap_mem σ β.2⟩
end Gen

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv isAlgebraic_padicAlg LogLink.algKv
variable {D : InitialThetaData.{0}}
def kvIsm (v : Vnon D) (β : IsmG (Gv D v)) : Kv D v ≃+ Kv D v :=
  ismKummer (pv D v) (LogLink.gvEquivKv v) β

theorem ismKummer_conj' {p : ℕ} [hp : Fact p.Prime]
    {k : Type} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [CompleteSpace k] [CharZero k]
  {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] k Ω]
  [IsAlgClosed Ω] [IsGalois k Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (σ : G ≃ₜ* G) (β : IsmG G) (x : k) :
    kummerAct p ψ σ (ismKummer p ψ β (kummerAct p ψ σ.symm x)) =
      ismKummer p ψ (ismConj σ β) x :=
  ismKummer_conj ψ σ β x

set_option maxHeartbeats 50000 in
theorem kvIsm_conj (v : Vnon D) (σ : Gv D v ≃ₜ* Gv D v) (β : IsmG (Gv D v)) (x : Kv D v) :
    kvAct v σ (kvIsm v β (kvAct v σ.symm x)) = kvIsm v (ismConj σ β) x :=
  ismKummer_conj' (p := pv D v) (ψ := LogLink.gvEquivKv v) σ β x

set_option maxHeartbeats 50000 in
set_option maxRecDepth 20000 in
theorem kvIsm_conj2 (v : Vnon D) (σ : Gv D v ≃ₜ* Gv D v) (β : IsmG (Gv D v)) (x : Kv D v) :
    kvAct v σ (kvIsm v β (kvAct v σ.symm x)) = kvIsm v (ismConj σ β) x :=
  ismKummer_conj (p := pv D v) (ψ := LogLink.gvEquivKv v) σ β x

set_option maxHeartbeats 50000 in
theorem kvIsm_mul (v : Vnon D) (β β' : IsmG (Gv D v)) (x : Kv D v) :
    kvIsm v (β * β') x = kvIsm v β (kvIsm v β' x) :=
  ismKummer_mul (p := pv D v) (ψ := LogLink.gvEquivKv v) β β' x

variable {p : Nat.Primes}
set_option maxHeartbeats 50000 in
def kvIsmLin (v : Vp D p) (β : IsmG (Gv D v.1)) :
    letI := padicAlgebra (p := p) v.2
    Kv D v.1 ≃ₗ[ℚ_[p]] Kv D v.1 :=
  letI := padicAlgebra (p := p) v.2
  ismKummerLin (p := pv D v.1) (q := p) (continuous_padicEmb v.2)
    (norm_natCast_lt_one_completion v.2) (norm_pv_lt_one v.1) (LogLink.gvEquivKv v.1) β

set_option maxHeartbeats 50000 in
def factorIsm (v : Vp D p) (β : IsmG (Gv D v.1)) :
    Factor D.Kt p (placeOf v.1) ≃ₗ[ℚ_[p]] Factor D.Kt p (placeOf v.1) :=
  letI := padicAlgebra (p := p) v.2
  ((factorEquiv v).symm.trans (kvIsmLin v β)).trans (factorEquiv v)

set_option maxHeartbeats 50000 in
theorem factorIsm_factorMk (v : Vp D p) (β : IsmG (Gv D v.1)) (x : Kv D v.1) :
    factorIsm v β (factorMk p (placeOf v.1) x) = factorMk p (placeOf v.1) (kvIsm v.1 β x) := by
  letI := padicAlgebra (p := p) v.2
  change factorEquiv v (kvIsmLin v β ((factorEquiv v).symm (factorEquiv v x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 50000 in
theorem factorIsm_mem_iff (v : Vp D p) (β : IsmG (Gv D v.1)) (y : Factor D.Kt p (placeOf v.1)) :
    factorIsm v β y ∈ factorLogShell p (placeOf v.1) ↔ y ∈ factorLogShell p (placeOf v.1) := by
  sorry
end Iut.Multiradial.LogShell
