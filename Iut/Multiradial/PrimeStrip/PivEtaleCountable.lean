/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.Genuine.GeomConn
import Iut.Multiradial.PrimeStrip.EtaleCountableTFG
import Iut.Multiradial.PrimeStrip.PivLevelCofinalModels
import Iut.Util.SkipPremiseIndex

/-!
# `PivEtaleCountable` from two published finiteness theorems (WP-ETC)

PLACEHOLDER
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct WeierstrassCurve

universe u

/-! ### Geometric integrality of the model curves `(E, ℓ, M, false)` -/

namespace Iut.Anabelian.Genuine

section GeomInt

variable {k : Type u} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]

open scoped Classical in
/-- **The coordinate ring of the model curve `(E, ℓ, M, false)` lies in a copy `K = k(Q_ℓ)` of
`k(E)` in `Ω` with `K ⊗_k k̄` a domain** (`k̄` the algebraic closure of `k` in `Ω`). The field
`K` is the one of `exists_mem_Hgp_restrict`: every automorphism of `Ω` over `K` lies in
`Aut(Ω / L_X)`, so the function field `L_X = Ω^{Aut(Ω / L_X)}` lies in `Ω^{Aut(Ω / K)} = K`
(infinite Galois theory, `InfiniteGalois.mem_range_algebraMap_iff_fixed`). -/
theorem exists_field_isDomain_tensor (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point) :
    ∃ K : IntermediateField k (Ω E), IsDomain (K ⊗[k] algebraicClosure k (Ω E)) ∧
      ∀ a : (galoisData E ℓ M false).R,
        algebraMap (galoisData E ℓ M false).R (Ω E) a ∈ K := by
  have hQ := effLevel_smul_Qpt E (compatible_divSys_of_charZero E) ℓ
  rcases hQq : Qpt E ℓ with _ | ⟨xQ, yQ, hQns⟩
  · rw [hQq] at hQ
    exact absurd (hQ.symm.trans (smul_zero _)) (Affine.Point.some_ne_zero (nonsingular_generic E))
  rw [hQq] at hQ
  have hxQ : Transcendental k xQ :=
    transcendental_of_nsmul_eq_some E hQns _ (nonsingular_generic E) hQ (transcendental_xG E)
  set φ := ffEmb E hQns.1 hxQ
  set K := φ.fieldRange
  have hmem := mem_fieldRange_ffEmb E hQns.1 hxQ
  have hxG : xG E ∈ K :=
    (mem_of_nsmul_eq_some E K hQns hmem.1 hmem.2 _ (nonsingular_generic E) hQ).1
  haveI : Algebra.IsAlgebraic K (Ω E) := ⟨fun z => by
    have hle : (xLine E).toSubalgebra ≤ K.toSubalgebra := by
      intro a ha
      have : xLine E ≤ K := by
        rw [xLine, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact hxG
      exact this ha
    exact (Algebra.IsAlgebraic.isAlgebraic (R := xLine E) z).tower_top_of_subalgebra_le hle⟩
  haveI : Normal K (Ω E) := { splits' := fun _ => IsAlgClosed.splits _ }
  haveI : IsGalois K (Ω E) := { to_isSeparable := inferInstance, to_normal := inferInstance }
  refine ⟨K, isDomain_tensor_ffEmb E hQns.1 hxQ, fun a => ?_⟩
  set z := algebraMap (galoisData E ℓ M false).R (Ω E) a
  have hz : z ∈ (galoisData E ℓ M false).L := Pi1.Orbifold.CoordRing.algebraMap_mem a
  -- every automorphism of `Ω` over `K` fixes `z`
  have hfix : ∀ σ : Ω E ≃ₐ[K] Ω E, σ z = z := fun σ => by
    have hH : galOfFix E K hxG σ ∈ Hgp E ℓ M false := by
      refine ⟨1, Or.inl rfl, ?_⟩
      have hf : act E (galOfFix E K hxG σ) (Qpt E ℓ) = Qpt E ℓ := by
        rw [hQq]
        exact act_eq_self_of_fix E _ _ (σ.commutes ⟨xQ, hmem.1⟩) (σ.commutes ⟨yQ, hmem.2⟩)
      rw [hf, one_smul, sub_self]
      exact zero_mem _
    have hHL : galEquiv E (galOfFix E K hxG σ) ∈ (galoisData E ℓ M false).HL := by
      change galHom E (galEquiv E (galOfFix E K hxG σ)) ∈ Hgp E ℓ M false
      rw [galHom_galEquiv]
      exact hH
    have := (IntermediateField.mem_fixedField_iff _ _).1 hz _ hHL
    rwa [galEquiv_apply, galOfFix_apply] at this
  obtain ⟨w, hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) z).2 hfix
  rw [← hw]
  exact w.2

open scoped Classical in
/-- **Geometric integrality of the model curves**: `k̄ ⊗_k R` is a domain for the coordinate ring
`R` of `(E, ℓ, M, false)` and the algebraic closure `k̄` of `k` in `Ω` (proved; from
`exists_field_isDomain_tensor` and flatness over `k`). -/
theorem isDomain_algebraicClosure_tensor (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point) :
    IsDomain (algebraicClosure k (Ω E) ⊗[k] (galoisData E ℓ M false).R) := by
  obtain ⟨K, hK, hR⟩ := exists_field_isDomain_tensor E ℓ M
  let ψ : (galoisData E ℓ M false).R →ₐ[k] K :=
    (IsScalarTower.toAlgHom k (galoisData E ℓ M false).R (Ω E)).codRestrict K.toSubalgebra hR
  have hψ : Function.Injective ψ := fun a b hab => by
    have h2 : algebraMap (galoisData E ℓ M false).R (Ω E) a =
        algebraMap (galoisData E ℓ M false).R (Ω E) b :=
      congrArg (fun w : K => (w : Ω E)) hab
    exact Pi1.Orbifold.CoordRing.algebraMap_injective h2
  let f := (Algebra.TensorProduct.comm k (algebraicClosure k (Ω E)) K).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k (algebraicClosure k (Ω E))) ψ)
  haveI : Module.Flat k (algebraicClosure k (Ω E)) :=
    @Module.Flat.of_free _ _ _ _ _ (Module.Free.of_divisionRing k _)
  have hf : Function.Injective f :=
    (Algebra.TensorProduct.comm k _ K).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap (M := algebraicClosure k (Ω E))
        ψ.toLinearMap hψ)
  exact hf.isDomain f.toRingHom

end GeomInt

end Iut.Anabelian.Genuine
