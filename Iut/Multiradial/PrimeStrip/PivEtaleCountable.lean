/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.Genuine.GeomConn
import Iut.Multiradial.PrimeStrip.EtaleCountableTFG
import Iut.Multiradial.PrimeStrip.PivLevelCofinalModels
import Iut.Util.SkipPremiseIndex
import TemperedFundamentalGroups.Setup.NoetherLine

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

/-! ### The named published inputs and `PivEtaleCountable` -/

namespace Iut.Multiradial.PrimeStrip

open NumberField Pi1.Orbifold

/-- Krull dimension is unchanged by an algebraic base change of fields (proved; going up and
incomparability for the integral extension `R → R ⊗[k] Ω`, tfg's `NoetherLine` lemmas). -/
lemma ringKrullDim_tensor_of_isAlgebraic {k Ω R : Type u} [Field k] [Field Ω] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] [CommRing R] [Algebra k R] :
    ringKrullDim (Ω ⊗[k] R) = ringKrullDim R := by
  rw [ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm k Ω R).toRingEquiv]
  haveI : Module.Flat k R := @Module.Flat.of_free _ _ _ _ _ (Module.Free.of_divisionRing k _)
  have hinj : Function.Injective (algebraMap R (R ⊗[k] Ω)) :=
    Algebra.TensorProduct.includeLeft_injective (S := R) (algebraMap k Ω).injective
  exact le_antisymm (TemperedFundamentalGroups.NoetherLine.ringKrullDim_le_of_isIntegral' (A := R))
    (TemperedFundamentalGroups.NoetherLine.ringKrullDim_le_of_isIntegral hinj)

/-- **Named statement: the absolute Galois group is topologically finitely generated.**
`Gal(Ω / k)` is topologically finitely generated for every algebraic closure `Ω` of `k`. For `k`
a finite extension of `ℚ_p` this is a theorem of Jannsen–Wingberg (*Die Struktur der absoluten
Galoisgruppe `p`-adischer Zahlkörper*, Invent. Math. 70 (1982), `p ≠ 2`) and Diekert (*Über die
absolute Galoisgruppe dyadischer Zahlkörper*, J. reine angew. Math. 350 (1984), `p = 2`): `G_k` is
generated by `[k : ℚ_p] + 3` elements; see also [NSW] *Cohomology of Number Fields*, 2nd ed.,
Thm. 7.5.14 (numbering to be checked). (The statement for all algebraic closures is equivalent to
the one for a single closure, as the Galois groups are isomorphic as topological groups.) -/
def AbsGaloisTFG (k : Type u) [Field k] : Prop :=
  ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω],
    Belyi.TopologicallyFinitelyGenerated (Ω ≃ₐ[k] Ω)

/-- **Named statement: the étale fundamental group of a smooth affine curve over an algebraically
closed field of characteristic `0` is topologically finitely generated.** For every algebraically
closed field `Ω` of characteristic `0` and every smooth `Ω`-algebra `A` which is a domain of Krull
dimension `1` (a smooth connected affine curve `Spec A`), `π₁ᵉᵗ(Spec A, x)` is topologically
finitely generated at every `Ω`-rational geometric point `x`. Source: [SGA1] Exp. XIII,
Cor. 2.12 (the tame fundamental group of the complement of a divisor with normal crossings in a
smooth proper scheme is topologically finitely presented), applied to the smooth
compactification of `Spec A`, where in characteristic `0` every finite étale cover is tame; over
`ℂ` it is also the classical consequence of the Riemann existence theorem ([SGA1] Exp. XII,
Cor. 5.2) and the finite presentation of the fundamental group of a punctured compact Riemann
surface. (Numbering to be checked.) -/
def SmoothCurvePi1TFG : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra Ω A] [Algebra.Smooth Ω A], ringKrullDim A = 1 →
    ∀ x : Spec (.of Ω) ⟶ Spec (.of A),
      x ≫ Spec.map (CommRingCat.ofHom (algebraMap Ω A)) =
        Spec.map (CommRingCat.ofHom (algebraMap Ω Ω)) →
      Belyi.TopologicallyFinitelyGenerated (Aut (FiniteEtale.fiber x))

open scoped Classical in
/-- **Countably many connected finite étale covers of a model curve `(E, ℓ, M, false)`** over a
field `k` of characteristic `0`, from the two named published statements (proved). With `k̄` the
algebraic closure of `k` in `Ω` and `R` the coordinate ring: `k̄ ⊗_k R` is a domain
(`Genuine.isDomain_algebraicClosure_tensor`), smooth over `k̄` of Krull dimension `1`
(`ringKrullDim_tensor_of_isAlgebraic`, `GaloisData.ringKrullDim_R`), so `Δ_X` is topologically
finitely generated (`SmoothCurvePi1TFG`), and `exists_countable_etaleCodes_of_geom` (homotopy
exact sequence, belyi's finiteness of covers of bounded degree) applies. -/
theorem etaleCountable_of_published {k : Type u} [Field k] [CharZero k] (E : WeierstrassCurve k)
    [E.IsElliptic] (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point) (hG : AbsGaloisTFG k)
    (hC : SmoothCurvePi1TFG.{u}) : EtaleCountable (Iut.Anabelian.Genuine.galoisData E ℓ M false).R := by
  let kb := algebraicClosure k (Iut.Anabelian.Genuine.Ω E)
  haveI : Algebra.Smooth k (Iut.Anabelian.Genuine.galoisData E ℓ M false).R := GaloisData.smooth_R _
  haveI : IsDomain (kb ⊗[k] (Iut.Anabelian.Genuine.galoisData E ℓ M false).R) :=
    Iut.Anabelian.Genuine.isDomain_algebraicClosure_tensor E ℓ M
  haveI : Algebra.IsSeparable k kb := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : IsGalois k kb := { to_isSeparable := inferInstance, to_normal := IsAlgClosure.normal k kb }
  have hdim : ringKrullDim (kb ⊗[k] (Iut.Anabelian.Genuine.galoisData E ℓ M false).R) = 1 := by
    rw [ringKrullDim_tensor_of_isAlgebraic]
    exact GaloisData.ringKrullDim_R _
  obtain ⟨S, hS, hall⟩ := exists_countable_etaleCodes_of_geom (k := k) (Ω := kb)
    (R := (Iut.Anabelian.Genuine.galoisData E ℓ M false).R)
    (fun x hx => hC kb (kb ⊗[k] (Iut.Anabelian.Genuine.galoisData E ℓ M false).R) hdim x hx) (hG kb)
  exact ⟨S, hS, fun B _ _ _ _ _ => hall B⟩

section Theta

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **Named debt `PivAbsGaloisTFG`** (WP-ETC): `AbsGaloisTFG` for the `p`-adic field `K_v`
(Jannsen–Wingberg, Diekert; see `AbsGaloisTFG`). -/
def PivAbsGaloisTFG : Prop := AbsGaloisTFG (Kv D v)

/-- **`PivEtaleCountable D v` from the two named published statements** (proved;
`etaleCountable_of_published` at `K_v`, `E_v` and the data `(ℓ, M)` of `X̲_v`). Inputs:
`PivAbsGaloisTFG D v` and `SmoothCurvePi1TFG` (at universe `0`). Depends on `D` only through
`K_v`, `E_v` and `(ℓ, M)`. -/
theorem pivEtaleCountable_of_published (hG : PivAbsGaloisTFG D v)
    (hC : SmoothCurvePi1TFG.{0}) : PivEtaleCountable D v :=
  etaleCountable_of_published (Xv D v).E (Xv D v).level (Xv D v).M hG hC

end Theta

end Iut.Multiradial.PrimeStrip

skip_premise_index
