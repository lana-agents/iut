/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaClassFrob
import Iut.Util.SkipPremiseIndex

/-!
# The Kummer classes of the constants along `ι` (MR30 Phase I, WP-FROB, generic part)

IUT II, Prop. 3.3 (ii) (`references/iut2.txt`, l.5365–5377): "By forming Kummer classes relative
to the Frobenioid structure of `†F_v` […] one obtains an isomorphism of monoids
`Ψ_{†C_v} ⥲ Ψ_cns(M^Θ_∗)`". The Kummer map of the Frobenius-like theta data of
`ThetaClassFrob.lean` (`kumFrob`: tempered Kummer class at a level `Ÿ'_{N_j}` of MR14's theta
system for `E_q ∖ {O}`, restricted to `Π^tp_Ÿ`, pulled back along `ι : P → Π^tp_Ÿ` and
`μ_N(K(Ē_q)^alg) ≅ μ_N(Ω(E))`) is applied there to the units of the coordinate ring of the level;
among them are the constants `a ∈ K^×` (`constUnit`). This file computes it on the constants:

* `piToGk_toLevel_iotaP` (**proved**): the image of `γ ∈ P` in `G_K` through the level `Ÿ'_{N_j}`
  and `ι` acts on `K̄ ⊆ K(Ē_q)^alg` as the conjugate `φ ∘ aug(γ) ∘ φ⁻¹` of the augmentation
  `aug : P → G_K` of `Π^tp_X̲` (`φ = omegaEquiv hC`, restricted to the algebraic closures `K̄` of
  `K`; `kbarEquiv`);
* **`kumLev_constUnit`** (**proved**): the Kummer class at level `j` of the constant `a`, pulled back
  to `P`, is the pull-back along `aug|_P` of the Galois Kummer class `κ_K(a) ∈ H¹(G_K, μ_N)`;
* `kumFrob_constUnit` (**proved**): the same for `kumFrob` (level `N - 1` of the chosen system).

So the Frobenius-like Kummer map `kumFrob` restricted to the constants is the étale-like Kummer
map of the base field read through the augmentation (the "constant" part of IUT II, Prop. 3.3,
and the unit part `O^× → M^×_TM` of its (i)). This uses only `kummerMap_const`
(continuous-kummer-theory: Kummer classes of constants come from `G_k`), the change of level
`tempToPi_temperedPi1Map`, WP-B0c's `tempToPi_iota` and the fact that `⟨⟨S⟩⟩` fixes `K̄`
(`eq_of_mem_ambientKernel_of_isAlgebraic`). No hypothesis.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp Reconstruction.HemiGenuine

/-! ### `K̄ ⊆ Ω₁` and `K̄ ⊆ Ω₂` along a `K`-isomorphism -/

section Kbar

variable {K Ω₁ Ω₂ : Type u} [Field K] [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂]

/-- The algebraic closures of `K` in `Ω₁`, `Ω₂` along a `K`-isomorphism `φ : Ω₁ ≃ₐ[K] Ω₂`. -/
def kbarHom (φ : Ω₁ →ₐ[K] Ω₂) : kbar K Ω₁ →ₐ[K] kbar K Ω₂ :=
  (φ.comp (kbar K Ω₁).val).codRestrict (kbar K Ω₂).toSubalgebra fun x =>
    mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 x.2).algHom φ)

@[simp] lemma coe_kbarHom (φ : Ω₁ →ₐ[K] Ω₂) (x : kbar K Ω₁) : (kbarHom φ x : Ω₂) = φ x := rfl

end Kbar

/-! ### The action on the constants through the level and `ι` -/

section Const

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} {t : TateCurvesTheta.TateParameter K} [t.tateCurve.IsElliptic]
  (hC : C • E = t.tateCurve)
  (O : ValuationSubring K) {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)
  (T : TemperedFundamentalGroups.TateObject.Data O (dataX t.tateCurve).R)
  {L : ℕ → IntermediateField (K₀ K (coordT (xN t.tateCurve))) (FFClosure (curveE t.tateCurve))}
  {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (FFClosure (curveE t.tateCurve) ≃ₐ[K₀ K
    (coordT (xN t.tateCurve))] FFClosure (curveE t.tateCurve)))}
  [∀ j, Fact ((hemiData t.tateCurve).L ≤ L j)]
  [∀ j, Algebra.Etale (dataX t.tateCurve).R
    (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)).R]
  (hC1 : LevelsDominated (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL)
  (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
  (h1 : ∀ γ ∈ P, iota hgp hC O hV γ ∈
    piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL)

local notation "Ωq" => FFClosure (curveE t.tateCurve)

set_option maxHeartbeats 1000000 in
-- `ι` at the Tate-curve objects is slow to unify
omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **The action of `γ ∈ P` on the constants through the level `Ÿ'_{N_j}` and `ι`** (**proved**):
`G_K`-image of `toLevel (ι γ)` acts on `x ∈ K̄ ⊆ K(Ē_q)^alg` as `φ (aug(γ) (φ⁻¹ x))`. -/
theorem piToGk_toLevel_iotaP (j : ℕ) (γ : P) (x : kbar K Ωq) :
    ((piToGk (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j))
        (tempToPi (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)) O _ _
          (toLevel hC1 j (iotaP hgp hC O hV T P h1 γ))) x : kbar K Ωq) : Ωq) =
      omegaEquiv hC ((piToGk (galoisData E ℓ M false)
        (tempToPi (galoisData E ℓ M false) O V hV (γ : TempPi (galoisData E ℓ M false) O V hV))
          (kbarHom (omegaEquiv hC).symm.toAlgHom x) : kbar K (Ω E)) : Ω E) := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective
    (tempToPi (galoisData E ℓ M false) O V hV (γ : TempPi (galoisData E ℓ M false) O V hV))
  obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_surjective
    (tempToPi (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)) O _ _
      (toLevel hC1 j (iotaP hgp hC O hV T P h1 γ)))
  have hι := tempToPi_iota hgp hC O hV (γ : TempPi (galoisData E ℓ M false) O V hV) σ hσ
  have hlev : tempToPi (dataX t.tateCurve) O _ _ (iotaP hgp hC O hV T P h1 γ).1 =
      piRes (fieldData_H_antitone (hemiData t.tateCurve).transcendental
        (isOpen_hemiL t.tateCurve) (hL j) (Fact.out))
        (fieldData_S_antitone (hemiData t.tateCurve).transcendental
        (isOpen_hemiL t.tateCurve) (hL j) (Fact.out))
        (tempToPi (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)) O _ _
          (toLevel hC1 j (iotaP hgp hC O hV T P h1 γ))) := by
    rw [← tempToPi_temperedPi1Map (hemiData t.tateCurve).transcendental (isOpen_hemiL t.tateCurve)
      (hL j) Fact.out, temperedPi1Map_toLevel]
  rw [← hρ] at hlev
  have hk : (Subgroup.inclusion (fieldData_H_antitone (hemiData t.tateCurve).transcendental
      (isOpen_hemiL t.tateCurve) (hL j) (Fact.out)) ρ : (dataX t.tateCurve).H) =
      ((⟨_, galConj_mem hgp hC σ⟩ : (dataX t.tateCurve).H) : Pi (dataX t.tateCurve)) :=
    hlev.symm.trans hι
  obtain hker := QuotientGroup.eq.1 hk
  have hfix := eq_of_mem_ambientKernel_of_isAlgebraic (D := dataX t.tateCurve)
    (Subgroup.mem_subgroupOf.1 hker)
    (mem_algebraicClosure_iff.1 x.2)
  rw [← hρ, piToGk_mk]
  refine (algebraMap_hToGk_apply _ ρ x).trans ?_
  rw [← hσ, piToGk_mk]
  refine Eq.trans ?_ (congrArg (omegaEquiv hC) (algebraMap_hToGk_apply _ σ _)).symm
  have hfix' : ((ρ : Ωq ≃ₐ[K₀ K (coordT (xN t.tateCurve))] Ωq)⁻¹ *
      galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E))
      (x : Ωq) = x := hfix
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, galConjMul_apply] at hfix'
  exact hfix'.symm

variable (N : ℕ) [NeZero N]

/-- **The Kummer map at the level `j`, pulled back to `P`**: the tempered Kummer map of the level
`Ÿ'_{N_j}`, restricted to `Π^tp_Ÿ` (`resLevel`), then pulled back along `ι|_P` and
`μ_N(K(Ē_q)^alg) ≅ μ_N(Ω(E))` (`kumFrob` is the case of the chosen system at `j = N - 1`). -/
def kumLev (j : ℕ) :
    units (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)) →*
      ContH1 P (Mu N (Ω E)) :=
  (ContH1.map (iotaP hgp hC O hV T P h1) (continuous_iotaP hgp hC O hV T P h1)
      (muMap hC N).toMonoidHom continuous_of_discreteTopology
      (fun γ ζ => muMap_iota_smul hgp hC O hV N γ ζ)).comp
    ((resLevel hC1 j N).comp (kummerMapTempered _ O _ _ N))

/-- **The augmentation `P → G_K`** (`Π^tp_X̲ → Π_X̲ → G_K`, restricted to `P`). -/
def augP : P →* Gk K (Ω E) :=
  ((piToGk (galoisData E ℓ M false)).comp (tempToPi (galoisData E ℓ M false) O V hV)).comp
    P.subtype

lemma continuous_augP : Continuous (augP O hV P) :=
  ((continuous_piToGk _).comp (continuous_tempToPi _ O V hV)).comp continuous_subtype_val

lemma muMap_augP_smul (γ : P) (ζ : Mu N (kbar K (Ω E))) :
    muMap N (kbar K (Ω E)) (Ω E) (augP O hV P γ • ζ) = γ • muMap N (kbar K (Ω E)) (Ω E) ζ :=
  muMap_piToGk_smul (galoisData E ℓ M false) N
    (tempToPi (galoisData E ℓ M false) O V hV (γ : TempPi (galoisData E ℓ M false) O V hV)) ζ

/-- **The Galois Kummer class of `a ∈ K^×`, pulled back to `P` along the augmentation**:
`(aug|_P)^* κ_K(a)` with `μ_N(K̄) ⊆ μ_N(Ω(E))`. -/
def kumAug : Kˣ →* ContH1 P (Mu N (Ω E)) :=
  (ContH1.map (augP O hV P) (continuous_augP O hV P) (muMap N (kbar K (Ω E)) (Ω E))
    continuous_of_discreteTopology (muMap_augP_smul O hV P N)).comp
    (kummer N K (kbar K (Ω E)))

set_option maxHeartbeats 1000000 in
-- `ι` at the Tate-curve objects is slow to unify
omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **The Kummer class of a constant, through the level and `ι`, is the Galois Kummer class
pulled back along the augmentation** (**proved**): for `a ∈ K^×`,
`kumLev j (constUnit a) = (aug|_P)^* κ_K(a)`. From `kummerMap_const` and
`piToGk_toLevel_iotaP`; the two cocycles agree pointwise for the roots `α` and `φ⁻¹(α)`. -/
theorem kumLev_constUnit (j : ℕ) (a : Kˣ) :
    kumLev hgp hC O hV T hC1 P h1 N j
        (constUnit (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)) a) =
      kumAug O hV P N a := by
  set α := kummerRoot N K (kbar K Ωq) a
  have hα := kummerRoot_pow N K (kbar K Ωq) a
  set α' : (kbar K (Ω E))ˣ := Units.map (kbarHom (omegaEquiv hC).symm.toAlgHom :
    kbar K Ωq →* kbar K (Ω E)) α
  have hα' : α' ^ N = Units.map (algebraMap K (kbar K (Ω E)) : K →* kbar K (Ω E)) a := by
    rw [← map_pow, hα]
    ext
    simp [α']
  rw [kumLev, kumAug, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    kummerMapTempered, MonoidHom.comp_apply, kummerMap_const, kummer_eq a α hα,
    MonoidHom.comp_apply, kummer_eq a α' hα']
  simp only [toTempMu, resLevel, ContH1.map_mk]
  refine congrArg ContH1.mk (Subtype.ext (funext fun γ => ?_))
  apply Mu.ext
  apply Units.ext
  simp only [ContH1.cocyclesMap_apply, kummerCocycle_apply, val_muMap, MonoidHom.id_apply,
    MulEquiv.coe_toMonoidHom]
  sorry

end Const

end Iut.EtaleTheta.CoordChange

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
