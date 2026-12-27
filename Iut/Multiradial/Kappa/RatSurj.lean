/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.KappaSol
import Iut.Reconstruction.Cusp.GaloisConj

/-!
# Comparing `Gal(\bar{L}_C / L(x))` with a Galois group `Gal(Ω / L(t))` (MR30 WP-SGA)

Let `k` be an algebraic closure of a field `L` of characteristic `0`, `\bar{L}_C = Om k` the
algebraic closure of `k(x)` used in `KSol` (`GalLC L k = Gal(\bar{L}_C / L(x))`), and let `Ω` be
any algebraically closed `L`-algebra together with an element `t ∈ Ω` transcendental over `L`,
such that `Ω` is algebraic over `L(t) = K₀ L t`, and an `L`-embedding `ι : k → Ω`.

* `ratLift ι t : k(x) →+* Ω`, `c ↦ ι c`, `x ↦ t` (well defined since `t` is transcendental over
  `ι(k)`, which is algebraic over `L`);
* `omEquiv ι t : \bar{L}_C ≃+* Ω`, an extension of `ratLift ι t` (both fields are algebraic
  closures of `k(x)`, Mathlib's `IsAlgClosure.equiv`); it is **a choice** (any extension works);
* `omEquiv_mem_range_iff`: `omEquiv` maps `L(x) ⊆ \bar{L}_C` onto `L(t) ⊆ Ω`;
* **`galLCEquiv ι t : Gal(\bar{L}_C / L(x)) ≃ₜ* Gal(Ω / L(t))`**, conjugation by `omEquiv`
  (`Iut.Reconstruction.HemiGenuine.galConj`, Krull topologies on both sides);
* `galLCEquiv_apply_ι`: `(galLCEquiv σ)(ι c) = ι (coef σ c)`, i.e. `galLCEquiv` is compatible
  with the restrictions to the constants `k` and `ι(k)`.

Everything here is proved; the only choice is the extension `omEquiv` of `ratLift`.
This is used in `Kappa/Thm311iiid.lean` to construct the natural surjection
`Gal(\bar{L}_C / F_mod(x)) ↠ π₁(C_{F_mod})` (the former named input `AbsTopIIIThm19Rat`).
-/

noncomputable section

namespace Iut.Multiradial.Kappa.KSol

open Polynomial AffOrbicurve Iut.Reconstruction.HemiGenuine

attribute [local instance] ratAlg

universe u

variable {L k Ω : Type u} [Field L] [Field k] [Field Ω] [Algebra L k] [Algebra L Ω]
  [Algebra.IsAlgebraic L k] (ι : k →ₐ[L] Ω) {t : Ω}

/-- `t` is transcendental over `ι(k)`: `eval₂ ι t` is injective on `k[X]`. Proved (a nonzero `p`
with `p(t) = 0` makes `t` algebraic over `ι(k)`, hence over `L`). -/
lemma eval₂_injective (ht : Transcendental L t) :
    Function.Injective (eval₂RingHom (ι : k →+* Ω) t) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  apply ht
  let M := ι.fieldRange
  let e : k ≃ₐ[L] M := AlgEquiv.ofInjectiveField ι
  haveI : Algebra.IsAlgebraic L M := e.isAlgebraic
  have hM : IsAlgebraic M t := by
    refine ⟨p.map (e : k →+* M), (Polynomial.map_ne_zero_iff e.injective).2 hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    exact hp
  exact hM.restrictScalars L

/-- **`k(x) → Ω`, `c ↦ ι c`, `x ↦ t`.** -/
def ratLift (ht : Transcendental L t) : RatFunc k →+* Ω :=
  RatFunc.liftRingHom (eval₂RingHom (ι : k →+* Ω) t)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (eval₂_injective ι ht))

lemma ratLift_algebraMap (ht : Transcendental L t) (p : k[X]) :
    ratLift ι ht (algebraMap k[X] (RatFunc k) p) = eval₂ (ι : k →+* Ω) t p :=
  RatFunc.liftRingHom_algebraMap _ _ p

lemma ratLift_C (ht : Transcendental L t) (c : k) :
    ratLift ι ht (algebraMap k (RatFunc k) c) = ι c := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ratLift_algebraMap, eval₂_C]
  rfl

lemma ratLift_X (ht : Transcendental L t) : ratLift ι ht RatFunc.X = t := by
  rw [← RatFunc.algebraMap_X, ratLift_algebraMap, eval₂_X]

/-- `k(x) → Ω` restricted to `L(x)`: the `L`-algebra map `L(x) → Ω`, `x ↦ t`. -/
def ratLiftL (ht : Transcendental L t) : RatFunc L →ₐ[L] Ω where
  toRingHom := (ratLift ι ht).comp (algebraMap (RatFunc L) (RatFunc k))
  commutes' c := by
    change ratLift ι ht (algebraMap (RatFunc L) (RatFunc k) (algebraMap L (RatFunc L) c)) = _
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply L k (RatFunc k),
      ratLift_C, AlgHom.commutes]

lemma ratLiftL_apply (ht : Transcendental L t) (f : RatFunc L) :
    ratLiftL ι ht f = ratLift ι ht (algebraMap (RatFunc L) (RatFunc k) f) := rfl

lemma ratLiftL_algebraMap (ht : Transcendental L t) (p : L[X]) :
    ratLiftL ι ht (algebraMap L[X] (RatFunc L) p) = aeval t p := by
  have h : (ratLiftL ι ht).comp (IsScalarTower.toAlgHom L L[X] (RatFunc L)) = aeval t := by
    refine Polynomial.algHom_ext ?_
    rw [aeval_X, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', RatFunc.algebraMap_X,
      ratLiftL_apply, ratAlg_X, ratLift_X]
  exact DFunLike.congr_fun h p

/-- **`ratLift` maps `L(x)` onto `L(t) = K₀ L t`.** Proved. -/
lemma K₀_eq_fieldRange (ht : Transcendental L t) : K₀ L t = (ratLiftL ι ht).fieldRange := by
  refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
    ⟨RatFunc.X, by change ratLiftL ι ht _ = t; rw [ratLiftL_apply, ratAlg_X, ratLift_X]⟩) ?_
  rintro _ ⟨f, rfl⟩
  change ratLiftL ι ht f ∈ K₀ L t
  rw [← RatFunc.num_div_denom f, map_div₀, ratLiftL_algebraMap, ratLiftL_algebraMap]
  have hmem : ∀ p : L[X], aeval t p ∈ K₀ L t := fun p =>
    IntermediateField.algebra_adjoin_le_adjoin L {t} (Polynomial.aeval_mem_adjoin_singleton L t)
  exact div_mem (hmem _) (hmem _)

variable [Algebra.IsAlgebraic (K₀ L t) Ω]

/-- **`Ω` is algebraic over `k(x)`** (via `ratLift`). Proved: `Ω` is algebraic over
`L(t) ≅ L(x)`, hence over `k(x) ⊇ L(x)`. -/
lemma isAlgebraic_ratLift (ht : Transcendental L t) :
    @Algebra.IsAlgebraic (RatFunc k) Ω _ _ (ratLift ι ht).toAlgebra := by
  letI : Algebra (RatFunc k) Ω := (ratLift ι ht).toAlgebra
  letI : Algebra (RatFunc L) Ω := (ratLiftL ι ht).toRingHom.toAlgebra
  haveI : IsScalarTower (RatFunc L) (RatFunc k) Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : RatFunc L ≃+* K₀ L t :=
    ((AlgEquiv.ofInjectiveField (ratLiftL ι ht)).trans
      (IntermediateField.equivOfEq (K₀_eq_fieldRange ι ht).symm)).toRingEquiv
  have he : ∀ y : K₀ L t, ratLiftL ι ht (e.symm y) = y := by
    intro y
    obtain ⟨f, rfl⟩ := e.surjective y
    rw [RingEquiv.symm_apply_apply]
    rfl
  refine ⟨fun z => ?_⟩
  have hz : IsAlgebraic (K₀ L t) z := Algebra.IsAlgebraic.isAlgebraic z
  have hz' : IsAlgebraic (RatFunc L) z :=
    (isAlgebraic_ringHom_iff_of_comp_eq e.symm (RingHom.id Ω) Function.injective_id
      (RingHom.ext fun y => he y)).2 hz
  exact hz'.tower_top (RatFunc k)

variable [CharZero k] [IsAlgClosed Ω]

/-- **`\bar{L}_C ≃ Ω`**: an extension of `ratLift ι ht : k(x) → Ω` to the algebraic closures
(Mathlib's `IsAlgClosure.equiv`; a choice). -/
def omEquiv (ht : Transcendental L t) : Om k ≃+* Ω :=
  letI : Algebra (RatFunc k) Ω := (ratLift ι ht).toAlgebra
  haveI : IsAlgClosure (RatFunc k) Ω := ⟨inferInstance, isAlgebraic_ratLift ι ht⟩
  (IsAlgClosure.equiv (RatFunc k) (Om k) Ω).toRingEquiv

lemma omEquiv_algebraMap (ht : Transcendental L t) (h : RatFunc k) :
    omEquiv ι ht (algebraMap (RatFunc k) (Om k) h) = ratLift ι ht h := by
  letI : Algebra (RatFunc k) Ω := (ratLift ι ht).toAlgebra
  haveI : IsAlgClosure (RatFunc k) Ω := ⟨inferInstance, isAlgebraic_ratLift ι ht⟩
  exact (IsAlgClosure.equiv (RatFunc k) (Om k) Ω).commutes h

lemma omEquiv_algebraMap_k (ht : Transcendental L t) (c : k) :
    omEquiv ι ht (algebraMap k (Om k) c) = ι c := by
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) (Om k), omEquiv_algebraMap, ratLift_C]

/-- **`omEquiv` maps `L(x) ⊆ \bar{L}_C` onto `L(t) ⊆ Ω`.** Proved. -/
lemma omEquiv_mem_range_iff (ht : Transcendental L t) (z : Om k) :
    z ∈ (algebraMap (RatFunc L) (Om k)).range ↔
      omEquiv ι ht z ∈ (algebraMap (K₀ L t) Ω).range := by
  have hK : ∀ y : Ω, y ∈ (algebraMap (K₀ L t) Ω).range ↔ y ∈ K₀ L t :=
    fun y => ⟨by rintro ⟨c, rfl⟩; exact c.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩
  have hf : ∀ f : RatFunc L, omEquiv ι ht (algebraMap (RatFunc L) (Om k) f) = ratLiftL ι ht f :=
    fun f => by
      rw [IsScalarTower.algebraMap_apply (RatFunc L) (RatFunc k) (Om k), omEquiv_algebraMap]
      rfl
  rw [hK, K₀_eq_fieldRange ι ht]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f, (hf f).symm⟩
  · rintro ⟨f, hf'⟩
    refine ⟨f, (omEquiv ι ht).injective ?_⟩
    rw [hf]
    exact hf'

variable [CharZero L] [IsAlgClosed k]

/-- **`Gal(\bar{L}_C / L(x)) ≃ₜ* Gal(Ω / L(t))`**: conjugation by `omEquiv ι ht` (Krull
topologies). -/
def galLCEquiv (ht : Transcendental L t) : GalLC L k ≃ₜ* (Ω ≃ₐ[K₀ L t] Ω) :=
  galConj (omEquiv ι ht) (omEquiv_mem_range_iff ι ht)

/-- **`galLCEquiv` is compatible with the restrictions to the constants**:
`(galLCEquiv σ)(ι c) = ι (coef σ c)`. Proved. -/
lemma galLCEquiv_apply_ι (ht : Transcendental L t) (σ : GalLC L k) (c : k) :
    galLCEquiv ι ht σ (ι c) = ι (coef σ c) := by
  rw [← omEquiv_algebraMap_k ι ht, galLCEquiv, galConj_apply', ← coef_commutes,
    omEquiv_algebraMap_k]

end Iut.Multiradial.Kappa.KSol

namespace Iut.Multiradial.Kappa.KSol

/-! ### Mapping to a Galois-theoretic `π₁ = H ⧸ ⟨⟨S⟩⟩` with `H` the whole Galois group -/

universe v

variable {G : Type v} [Group G] [TopologicalSpace G] {P Ω : Type u} [Field P] [Field Ω]
  [Algebra P Ω] [IsGalois P Ω] (e : G ≃ₜ* (Ω ≃ₐ[P] Ω)) {H : Subgroup (Ω ≃ₐ[P] Ω)}
  (S : Set (Ω ≃ₐ[P] Ω)) (hHc : IsClosed (H : Set (Ω ≃ₐ[P] Ω))) (hH : ∀ σ, σ ∈ H)

/-- **`G ≅ Gal(Ω/P) = H ↠ H ⧸ ⟨⟨S⟩⟩`** (for `H` the whole Galois group): the quotient map
composed with `e`. -/
def toPi1 : G →* GaloisPi1.pi1 H S hHc :=
  (QuotientGroup.mk' (GaloisPi1.kernel H S)).comp (e.toMonoidHom.codRestrict H fun g => hH (e g))

lemma toPi1_apply (g : G) :
    toPi1 e S hHc hH g = (QuotientGroup.mk ⟨e g, hH _⟩ : H ⧸ GaloisPi1.kernel H S) := rfl

/-- `toPi1` is continuous (Krull topology, quotient topology). Proved. -/
lemma continuous_toPi1 : Continuous (toPi1 e S hHc hH) :=
  QuotientGroup.continuous_mk.comp (e.continuous.subtype_mk _)

/-- `toPi1` is surjective. Proved. -/
lemma toPi1_surjective : Function.Surjective (toPi1 e S hHc hH) := by
  intro x
  obtain ⟨⟨τ, hτ⟩, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g, rfl⟩ := e.surjective τ
  exact ⟨g, rfl⟩

end Iut.Multiradial.Kappa.KSol
