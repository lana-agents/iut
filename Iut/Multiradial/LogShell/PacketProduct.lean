/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.PacketHaar

/-!
# Packet log-volumes of product regions (IUT III, Rem 3.9.4 (i), (v); WP-P39b)

IUT III, Remark 3.9.4 (v) (`references/iut3.txt` l.7263–7307) explains how the log-link
compatibility of log-volumes of Proposition 3.9 (iv) is to be read for a packet with several labels:

"we observe that the discussion of (iii), (iv), may be extended to topological tensor products of
the form `k_{i_A} = ⊗_{α∈A} k_{i_α}` [...] Indeed, each of the direct summand fields of `k_{i_A}`
[...] may be taken to be a [finite extension of a] "`k`" as in (iii), (iv). In particular, the
measure space `k_{i_A}` may be regarded as a product measure space of [finite extensions of] "`k`"
as in (iii), (iv), so one may extend (iii), (iv) to `k_{i_A}` by applying (iii), (iv) to each
factor of this product measure space [...] for each `α ∈ A`, the natural structure of `k_{i_A}` as a
`k_{i_α}`-algebra determines natural `ℝ_{>0}`-equivariant isomorphisms of monoids
`R^ss(ℚ_{p_v})^{⊗ d_A} ⥲ R^ss(k_{i_α})^{⊗ d_α} ⥲ R^ss(k_{i_A})` [...] In particular, the log-link
compatibility of log-volumes [...] for the realified semi-simplification `R^ss(k_{i_A})` of the
topological tensor product `k_{i_A}` may be understood, for any `α ∈ A`, as the [functorially
induced!] `d_α`-th tensor power of the log-link compatibility of log-volumes for the realified
semi-simplification `R^ss(k_{i_α})` of `k_{i_α}`".

The product measure spaces enter through Remark 3.9.4 (i) (l.6999–7012): "there is a natural map
`Sub(M₁) × Sub(M₂) → Sub(M₁ × M₂)` that maps `(S₁, S₂) ↦ S₁ × S₂` and induces a natural
`ℝ_{>0}`-equivariant isomorphism of monoids `R^ss(M₁) ⊗ R^ss(M₂) ⥲ R^ss(M₁ × M₂)`".

This file formalises the measure-theoretic part, generically: a packet `T = ⊗_t K_{c t}` at `p` (the
concrete packets of `Concrete/LocalConstruct`, with WP-A3's packet log-volume `componentVol`), a
proper normed field `k` finite over `ℚ_p` (in the application one factor `K_{c α}` of `T`), a finite
index set `σ` and **any** `ℚ_p`-linear isomorphism `Φ : k^σ ≅ T` (in the application: coordinates
of `T` with respect to a basis of `T` over `k`, `T` a `k`-algebra through the factor `α`; see
`Kummer/PacketLogLinkMulti.lean`). The product regions are `Φ(∏_i A_i)`.

## Main results (proved, no named hypothesis)

* **`haar_image_pi`**: the Haar measure of `T` on product regions is a product,
  `μ_T(Φ(∏_i A_i)) = κ_Φ · ∏_i μ_k(A_i)` for every family of sets `A_i ⊆ k` (no measurability
  needed), with `κ_Φ ≠ 0` (`prodScalar_ne_zero`) depending only on `Φ`. Input: uniqueness of Haar
  measures (`Measure.isAddLeftInvariant_eq_smul`) and Mathlib's `Measure.pi_pi`. This is the
  "product measure space" of Rem 3.9.4 (i), (v).
* **`componentVol_image_pi_congr`**: if `μ_k(B_i) = μ_k(A_i)` for every `i`, then
  `componentVol (Φ(∏ B_i)) = componentVol (Φ(∏ A_i))`. With `B_i = log A_i` this is the factorwise
  log-link compatibility ("the `d_α`-th tensor power").
* **`componentVol_image_pi`**: if every `A_i` has positive finite Haar measure,
  `componentVol (Φ(∏ A_i)) = componentVol (Φ(O_k^σ)) + (Σ_i logVol_k(A_i)) / [T : ℚ_p]`
  (`logVol_k` the Haar log-volume of `ModFrob/Haar.lean`, normalised by `O_k`). This is the
  compatibility of the isomorphism `R^ss(k)^{⊗ σ} ≅ R^ss(T)` with the log-volume maps, up to the
  normalising term `componentVol (Φ(O_k^σ))`, which depends on `Φ` only through the lattice
  `Φ(O_k^σ)` (it vanishes when `Φ(O_k^σ)` is the maximal order of `T`).

**Inputs used.** Only `T` as a finite-dimensional `ℚ_p`-vector space with its Haar measure and its
integral structure, `k` as a normed `ℚ_p`-algebra, and `Φ`. Nothing from the `D`-data or from IUT.
The theorems hold for every `Φ`; no choice of `Φ` is singled out here.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.LogShell

open MeasureTheory Metric NumberField Iut.LocalConstruct Iut.Multiradial.ModFrob
open scoped TensorProduct Pointwise NNReal ENNReal

section Product

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {ι : Type} [Fintype ι]
  {c : ι → Iut.Place K} {k : Type*} [NormedField k] [ProperSpace k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [ContinuousSMul ℚ_[p] k]
  [MeasurableSpace k] [BorelSpace k] {σ : Type} [Finite σ]
  (Φ : (σ → k) ≃ₗ[ℚ_[p]] Tensor K (.finite p) c)

/-- `Φ` as a continuous linear equivalence (finite dimension). -/
def piContEquiv : (σ → k) ≃L[ℚ_[p]] Tensor K (.finite p) c :=
  { Φ with
    continuous_toFun := LinearMap.continuous_of_finiteDimensional Φ.toLinearMap
    continuous_invFun := LinearMap.continuous_of_finiteDimensional Φ.symm.toLinearMap }

/-- The Haar measure of the packet transported to `k^σ` along `Φ`. -/
def piMeasure : Measure (σ → k) := (haar (.finite p) c).map (piContEquiv Φ).symm

lemma piMeasure_apply (U : Set (σ → k)) : piMeasure Φ U = haar (.finite p) c (Φ '' U) := by
  change Measure.map (piContEquiv Φ).symm.toHomeomorph.toMeasurableEquiv (haar (.finite p) c) U = _
  rw [MeasurableEquiv.map_apply]
  congr 1
  exact (Φ.image_eq_preimage_symm U).symm

instance : (piMeasure Φ).IsAddHaarMeasure := by
  unfold piMeasure
  infer_instance

/-- **The scalar `κ_Φ`** comparing the Haar measure of the packet, read through `Φ`, with the
product of the Haar measures of the factors `k`. -/
def prodScalar [Fintype σ] : ℝ≥0 :=
  Measure.addHaarScalarFactor (piMeasure Φ) (Measure.pi fun _ : σ => (Measure.addHaar : Measure k))

lemma piMeasure_eq [Fintype σ] : piMeasure Φ =
    prodScalar Φ • Measure.pi fun _ : σ => (Measure.addHaar : Measure k) :=
  Measure.isAddLeftInvariant_eq_smul _ _

/-- **The Haar measure of the packet on product regions**:
`μ_T(Φ(∏_i A_i)) = κ_Φ · ∏_i μ_k(A_i)` (Rem 3.9.4 (i), (v): `T` read through `Φ` is a product
measure space). -/
theorem haar_image_pi [Fintype σ] (A : σ → Set k) :
    haar (.finite p) c (Φ '' Set.univ.pi A) =
      (prodScalar Φ : ℝ≥0∞) * ∏ i, (Measure.addHaar : Measure k) (A i) := by
  rw [← piMeasure_apply, piMeasure_eq, Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def,
    smul_eq_mul]

lemma prodScalar_ne_zero [Fintype σ] : prodScalar Φ ≠ 0 := by
  intro h0
  have h := piMeasure_eq Φ
  rw [h0, zero_smul] at h
  exact (NeZero.ne (piMeasure Φ)) h

/-- **Factorwise volume compatibility** ("the `d_α`-th tensor power", Rem 3.9.4 (v)): if the
factors `B_i`, `A_i ⊆ k` have the same Haar measures, the product regions `Φ(∏ B_i)`, `Φ(∏ A_i)`
have the same packet log-volume. -/
theorem componentVol_image_pi_congr (A B : σ → Set k)
    (h : ∀ i, (Measure.addHaar : Measure k) (B i) = (Measure.addHaar : Measure k) (A i)) :
    componentVol (.finite p) c (Φ '' Set.univ.pi B) =
      componentVol (.finite p) c (Φ '' Set.univ.pi A) := by
  haveI := Fintype.ofFinite σ
  unfold componentVol
  rw [haar_image_pi, haar_image_pi]
  simp only [h]

/-- **The packet log-volume of a product region**: for sets `A_i ⊆ k` of positive finite Haar
measure, `componentVol (Φ(∏ A_i)) = componentVol (Φ(O_k^σ)) + (Σ_i logVol_k(A_i)) / [T : ℚ_p]`.
So `Φ` induces, on product regions, the sum of the log-volumes of the factors, up to the
normalising term `componentVol (Φ(O_k^σ))`. -/
theorem componentVol_image_pi [Fintype σ] (A : σ → Set k)
    (h0 : ∀ i, (Measure.addHaar : Measure k) (A i) ≠ 0)
    (htop : ∀ i, (Measure.addHaar : Measure k) (A i) ≠ ⊤) :
    componentVol (.finite p) c (Φ '' Set.univ.pi A) =
      componentVol (.finite p) c (Φ '' Set.univ.pi fun _ => closedBall 0 1) +
        (∑ i, logVol k (A i)) / Module.finrank ℚ_[p] (Tensor K (.finite p) c) := by
  set μ : Measure k := Measure.addHaar
  set hI := (haar (.finite p) c (integralAt (.finite p) c)).toReal
  have hIpos : 0 < hI := toReal_haar_integralAt_pos
  have hO : 0 < (μ (closedBall 0 1)).toReal := toReal_addHaar_unitBall_pos k
  have hA : ∀ i, 0 < (μ (A i)).toReal := fun i => ENNReal.toReal_pos (h0 i) (htop i)
  have hκ : (0 : ℝ) < (prodScalar Φ : ℝ) := by
    have := prodScalar_ne_zero Φ
    positivity
  have hprodA : 0 < ∏ i, (μ (A i)).toReal := Finset.prod_pos fun i _ => hA i
  have hprodO : 0 < ∏ _i : σ, (μ (closedBall 0 1)).toReal := Finset.prod_pos fun _ _ => hO
  have hsplit : (prodScalar Φ : ℝ) * (∏ i, (μ (A i)).toReal) / hI =
      ((prodScalar Φ : ℝ) * (∏ _i : σ, (μ (closedBall 0 1)).toReal) / hI) *
        ∏ i, ((μ (A i)).toReal / (μ (closedBall 0 1)).toReal) := by
    rw [Finset.prod_div_distrib]
    field_simp
  unfold componentVol
  rw [haar_image_pi, haar_image_pi, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_prod, ENNReal.coe_toReal, hsplit,
    Real.log_mul (by positivity) (Finset.prod_pos fun i _ => div_pos (hA i) hO).ne',
    Real.log_prod (fun i _ => (div_pos (hA i) hO).ne'), add_div]
  rfl

end Product

/-! ### Coordinates of a packet over one factor (Rem 3.9.4 (v): `k_{i_A}` as a `k_{i_α}`-algebra) -/

section Coords

/-- **Coordinates over a subfield**: for a `F`-algebra homomorphism `φ : k → T` from a field `k`
to a finite-dimensional `F`-algebra `T`, there are `d` and an `F`-linear isomorphism
`Φ : k^d ≅ T` which is `k`-linear for the `k`-module structure of `T` through `φ`
(`Φ(x • v) = φ(x) Φ(v)`), with `[k : F] · d = [T : F]`. (`Φ` = coordinates of a basis of `T`
over `k`; it is not unique, and the results of this file hold for every such `Φ`.) -/
theorem exists_semilinear_coords {F k T : Type*} [Field F] [Field k] [Ring T] [Algebra F k]
    [Algebra F T] [FiniteDimensional F k] [FiniteDimensional F T] (φ : k →ₐ[F] T) :
    ∃ (d : ℕ) (Φ : (Fin d → k) ≃ₗ[F] T), (∀ (x : k) (y : Fin d → k), Φ (x • y) = φ x * Φ y) ∧
      Module.finrank F k * d = Module.finrank F T := by
  letI : Module k T := Module.compHom T φ.toRingHom
  haveI : IsScalarTower F k T := ⟨fun r x y => by
    change φ (r • x) * y = r • (φ x * y)
    rw [map_smul, smul_mul_assoc]⟩
  haveI : Module.Finite k T := Module.Finite.of_restrictScalars_finite F k T
  let b := Module.finBasis k T
  refine ⟨Module.finrank k T, b.equivFun.symm.restrictScalars F, fun x y => ?_,
    Module.finrank_mul_finrank F k T⟩
  change b.equivFun.symm (x • y) = φ x * b.equivFun.symm y
  rw [map_smul]
  rfl

variable {K : Type} [Field K] [NumberField K] (p : Nat.Primes) {ι : Type} [Fintype ι]
  [DecidableEq ι] (c : ι → Iut.Place K)

/-- **The factor inclusion** `K_{c i} → ⊗_t K_{c t}`, `x ↦ 1 ⊗ ⋯ ⊗ x ⊗ ⋯ ⊗ 1` (Mathlib's
`PiTensorProduct.singleAlgHom`); it makes the packet a `K_{c i}`-algebra. -/
def factorAlgHom (i : ι) : Factor K p (c i) →ₐ[ℚ_[p]] Tensor K (.finite p) c :=
  PiTensorProduct.singleAlgHom (R := ℚ_[p]) (A := fun t => Factor K p (c t)) i

end Coords

end Iut.Multiradial.LogShell
