/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TempPointSection

/-!
# The section of a place over a point that need not be rational (MR30 Phase I, WP-DV)

`EtaleTheta/TempPointSection.lean` (WP-B2c) builds the section `s_x : G_k → Π^tp` of a
`k`-rational point `x`, as the descent of `galA : D_A → Π^tp` along `D_A ↠ G_k` (`A` a place of
`Ω` over `x`, the base point `V ≤ A`). The evaluation points of the theta function are rational
only over finite extensions `k'/k` (WP-PSI5, `EtaleTheta/ThetaExtPoints.lean`), where `D_A → G_k`
is no longer onto. This file drops the rationality hypothesis `hrat` and descends `galA` to the
**image** `H_A = im(D_A → G_k)` instead:

* **`tempPlaceSection : H_A →* Π^tp`**, with `augT_tempPlaceSection` (a section of `augT` over
  `H_A`: `augT ∘ s = incl`) and `tempPlaceSection_decompToGk` (its value at the image of
  `σ ∈ D_A` is `galA σ`, independently of the lift). Construction: `liftOfSurjective` of
  `D_A ↠ H_A`, whose kernel (the inertia) dies in `Π^tp` — WP-B2c's `ker_decompToGk_le`
  (continuous-kummer-theory's `ker_decompositionMap_le_ker_decompToPi`), which does not use `hrat`.
* `mem_range_decompToGk_of_decompAToV`: every Galois element `τ ∈ D_V` (over `R`) that also lies
  in `D_A` maps into `H_A`, and `tempPlaceSection` sends its image to `galoisToTempered τ`
  (`tempPlaceSection_galoisToTempered`).

Everything is generic and proved; no hypothesis is added. The image `H_A` contains `G_{k'}` for the
residue field `k' = κ(A) ∩ k̄` when `A` is over a `k'`-point (not needed here: the consumers
produce elements of `H_A` directly, `MonoTheta/EvalSectionPl.lean`).
-/

universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold IsLocalRing KummerTheory KummerTheory.Curve
  AffOrbicurve

open scoped Pointwise

noncomputable section

namespace TemperedFundamentalGroups

namespace Kummer

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  (O : ValuationSubring k) (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)
  (A : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ A) [Algebra k (ResidueField A)]
  (hkres : ∀ c : k, residue A ⟨algebraMap k Ω c, hk c⟩ = algebraMap k (ResidueField A) c)
  [Algebra.IsIntegral k (ResidueField A)]
  (hHL : D.HL = D.H) (hVA : V ≤ A) (ht : t ∈ A)
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]

/-- **The section of the place `A` over the image `H_A` of `D_A → G_k`** (no rationality):
the descent of `galA` along `D_A ↠ H_A`, whose kernel dies in `Π^tp` (`ker_decompToGk_le`). -/
def tempPlaceSection : (decompToGk D O V hV A hk hkres hHL hVA).range →* TempPi D O V hV :=
  (decompToGk D O V hV A hk hkres hHL hVA).rangeRestrict.liftOfSurjective
    (decompToGk D O V hV A hk hkres hHL hVA).rangeRestrict_surjective
    ⟨galA D O V hV A hk hkres hHL hVA, by
      rw [MonoidHom.ker_rangeRestrict]
      exact ker_decompToGk_le D O V hV A hk hkres hHL hVA ht⟩

/-- **The values of `tempPlaceSection` are the Galois elements of `D_A`**: at the image of
`σ ∈ D_A` it is `galA σ` (independently of the lift). -/
theorem tempPlaceSection_decompToGk (σ : A.decompositionSubgroup (F D)) :
    tempPlaceSection D O V hV A hk hkres hHL hVA ht
        ((decompToGk D O V hV A hk hkres hHL hVA).rangeRestrict σ) =
      galA D O V hV A hk hkres hHL hVA σ :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ σ

/-- **`tempPlaceSection` is a section of `augT` over `H_A`**: `augT ∘ s = incl`. -/
theorem augT_tempPlaceSection (g : (decompToGk D O V hV A hk hkres hHL hVA).range) :
    Iut.EtaleTheta.Env.augT D O V hV (tempPlaceSection D O V hV A hk hkres hHL hVA ht g) = g := by
  obtain ⟨σ, rfl⟩ := (decompToGk D O V hV A hk hkres hHL hVA).rangeRestrict_surjective g
  rw [tempPlaceSection_decompToGk]
  rfl

/-- **`tempPlaceSection` is continuous** (`D_A` is compact, continuous-kummer-theory
`compactSpace_decompositionSubgroup`, so `D_A ↠ H_A` is a quotient map, and the composite
with it is the continuous `galA`). -/
theorem continuous_tempPlaceSection
    [CompactSpace (A.decompositionSubgroup (F D))] :
    Continuous (tempPlaceSection D O V hV A hk hkres hHL hVA ht) := by
  have hc : Continuous (decompToGk D O V hV A hk hkres hHL hVA).rangeRestrict :=
    (continuous_decompToGk D O V hV A hk hkres hHL hVA).subtype_mk _
  have hq := IsClosedMap.isQuotientMap hc.isClosedMap hc
    (decompToGk D O V hV A hk hkres hHL hVA).rangeRestrict_surjective
  rw [hq.continuous_iff]
  have : (⇑(tempPlaceSection D O V hV A hk hkres hHL hVA ht) ∘
      ⇑(decompToGk D O V hV A hk hkres hHL hVA).rangeRestrict) =
        ⇑(galA D O V hV A hk hkres hHL hVA) :=
    funext (tempPlaceSection_decompToGk D O V hV A hk hkres hHL hVA ht)
  rw [this]
  exact continuous_galA D O V hV A hk hkres hHL hVA

/-- **Galois elements of `D_V` that preserve `A`, as elements of `D_A`**: for `τ ∈ D_V` (over `R`)
with `τ(A) = A`, the element `τ ∈ Gal(Ω/F)` (`toGalF ∘ galoisToH`) lies in `D_A`, and
`decompAToV` sends it back to `τ`. -/
def decompOfV (τ : decompositionGroup D.R V)
    (hτA : ∀ z : Ω, (τ : Ω ≃ₐ[D.R] Ω) z ∈ A ↔ z ∈ A) : A.decompositionSubgroup (F D) :=
  ⟨toGalF D (galoisToH (τ : Ω ≃ₐ[D.R] Ω)), by
    rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff]
    ext z
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    have h := hτA ((toGalF D (galoisToH (τ : Ω ≃ₐ[D.R] Ω)))⁻¹ • z)
    have e : (τ : Ω ≃ₐ[D.R] Ω) ((toGalF D (galoisToH (τ : Ω ≃ₐ[D.R] Ω)))⁻¹ • z) = z :=
      (toGalF D (galoisToH (τ : Ω ≃ₐ[D.R] Ω))).apply_symm_apply z
    rw [e] at h
    exact h.symm⟩

omit [CharZero k] [IsAlgClosed Ω] in
theorem decompAToV_decompOfV (τ : decompositionGroup D.R V)
    (hτA : ∀ z : Ω, (τ : Ω ≃ₐ[D.R] Ω) z ∈ A ↔ z ∈ A) :
    decompAToV D O V hV A hk hkres hHL hVA (decompOfV D V A τ hτA) = τ :=
  Subtype.ext (AlgEquiv.ext fun z => by
    change toGalF D (galoisToH (τ : Ω ≃ₐ[D.R] Ω)) z = _
    rw [toGalF_apply]
    rfl)

/-- **The section at the image of a Galois element of `D_V` preserving `A`** is that element
in `Π^tp`: `s_A(augT τ) = galoisToTempered τ` (`tempPlaceSection_decompToGk`,
`decompAToV_decompOfV`). -/
theorem tempPlaceSection_galoisToTempered (τ : decompositionGroup D.R V)
    (hτA : ∀ z : Ω, (τ : Ω ≃ₐ[D.R] Ω) z ∈ A ↔ z ∈ A) :
    tempPlaceSection D O V hV A hk hkres hHL hVA ht
        ((decompToGk D O V hV A hk hkres hHL hVA).rangeRestrict (decompOfV D V A τ hτA)) =
      galoisToTempered O D.R D.A hV τ := by
  rw [tempPlaceSection_decompToGk]
  exact congrArg (galoisToTempered O D.R D.A hV)
    (decompAToV_decompOfV D O V hV A hk hkres hHL hVA τ hτA)

end Kummer

end TemperedFundamentalGroups
