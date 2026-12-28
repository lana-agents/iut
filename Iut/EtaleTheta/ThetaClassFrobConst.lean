/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.ThetaSystem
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
* **`kumLev_constUnit`** (**proved**): the Kummer class at level `j` of `a ∈ K^×`, pulled back
  to `P`, is the pull-back along `aug|_P` of the Galois Kummer class `κ_K(a) ∈ H¹(G_K, μ_N)`;
* `kumFrob_constUnit` (**proved**): the same for `kumFrob` (level `N - 1` of the chosen system).

So the Frobenius-like Kummer map `kumFrob` restricted to the constants is the étale-like Kummer
map of the base field read through the augmentation (the part of IUT II, Prop. 3.3, on the
constants, and the unit part `O^× → M^×_TM` of its (i)). This uses only `kummerMap_const`
(continuous-kummer-theory: Kummer classes of constants come from `G_k`), the change of level
`tempToPi_temperedPi1Map`, WP-B0c's `tempToPi_iota` and the fact that `⟨⟨S⟩⟩` fixes `K̄`
(`eq_of_mem_ambientKernel_of_isAlgebraic`). No hypothesis.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

/-! ### Representatives of products and of the unit -/

namespace Iut.EtaleTheta.Env

variable {P M : Type*} [Group P] [TopologicalSpace P] [CommGroup M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MulDistribMulAction P M] (φ : P →* MulAut M)
  (hφ : ∀ g m, φ g m = g • m)

include hφ in
/-- Cocycles with the same class are cohomologous (`Cohomologous` for any description `φ` of the
action). -/
lemma cohomologous_of_mk_eq_frob {c d : ContH1.cocycles P M} (h : ContH1.mk c = ContH1.mk d) :
    Cohomologous φ c d := by
  obtain ⟨m, hm⟩ := (ContH1.mk_eq_mk_iff c d).1 h
  refine ⟨m, fun g => ?_⟩
  have e := hm g
  rw [hφ]
  rw [div_eq_div_iff_mul_eq_mul] at e
  rw [eq_mul_inv_iff_mul_eq, mul_comm m, mul_comm _ (g • m), ← e, mul_comm]

include hφ in
/-- The representative of `x · y` is cohomologous to the product of the representatives. -/
lemma cohomologous_repCocycle_mul (x y : ContH1 P M) :
    Cohomologous φ (repCocycle (x * y)) (fun g => repCocycle x g * repCocycle y g) :=
  cohomologous_of_mk_eq_frob φ hφ (c := Quotient.out (x * y)) (d := Quotient.out x * Quotient.out y)
    (by rw [map_mul, mk_repCocycle, mk_repCocycle, mk_repCocycle])

include hφ in
/-- The representative of `1` is cohomologous to `1`. -/
lemma cohomologous_repCocycle_one :
    Cohomologous φ (repCocycle (1 : ContH1 P M)) (fun _ => 1) :=
  cohomologous_of_mk_eq_frob φ hφ (c := Quotient.out (1 : ContH1 P M)) (d := 1)
    (by rw [map_one, mk_repCocycle])

/-- **Four pull-backs of a cocycle class** (generic, `ContH1.map_mk` four times): the class
of `c` pulled back along `f₁, …, f₄` (with `ρ₁`, `id`, `id`, `ρ₄` on coefficients) is the class of
any cocycle `d` agreeing pointwise with the composite. -/
theorem map_map_map_map_mk {G₀ G₁ G₂ G₃ G₄ M₀ M₁ M₄ : Type*} [Group G₀] [TopologicalSpace G₀]
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂] [Group G₃]
    [TopologicalSpace G₃] [Group G₄] [TopologicalSpace G₄] [CommGroup M₀] [TopologicalSpace M₀]
    [IsTopologicalGroup M₀] [CommGroup M₁] [TopologicalSpace M₁] [IsTopologicalGroup M₁]
    [CommGroup M₄] [TopologicalSpace M₄] [IsTopologicalGroup M₄] [MulDistribMulAction G₀ M₀]
    [MulDistribMulAction G₁ M₁] [MulDistribMulAction G₂ M₁] [MulDistribMulAction G₃ M₁]
    [MulDistribMulAction G₄ M₄]
    (f₁ : G₁ →* G₀) (hf₁ : Continuous f₁) (ρ₁ : M₀ →* M₁) (hρ₁ : Continuous ρ₁)
    (h₁ : ∀ g m, ρ₁ (f₁ g • m) = g • ρ₁ m)
    (f₂ : G₂ →* G₁) (hf₂ : Continuous f₂) (h₂ : ∀ g m, MonoidHom.id M₁ (f₂ g • m) = g • m)
    (f₃ : G₃ →* G₂) (hf₃ : Continuous f₃) (h₃ : ∀ g m, MonoidHom.id M₁ (f₃ g • m) = g • m)
    (f₄ : G₄ →* G₃) (hf₄ : Continuous f₄) (ρ₄ : M₁ →* M₄) (hρ₄ : Continuous ρ₄)
    (h₄ : ∀ g m, ρ₄ (f₄ g • m) = g • ρ₄ m)
    (c : ContH1.cocycles G₀ M₀) (d : ContH1.cocycles G₄ M₄)
    (h : ∀ g, ρ₄ (ρ₁ (c (f₁ (f₂ (f₃ (f₄ g)))))) = d g) :
    ContH1.map f₄ hf₄ ρ₄ hρ₄ h₄ (ContH1.map f₃ hf₃ (MonoidHom.id M₁) continuous_id h₃
      (ContH1.map f₂ hf₂ (MonoidHom.id M₁) continuous_id h₂
        (ContH1.map f₁ hf₁ ρ₁ hρ₁ h₁ (ContH1.mk c)))) = ContH1.mk d :=
  congrArg ContH1.mk (Subtype.ext (funext h))

end Iut.EtaleTheta.Env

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

/-- `kbarHom` maps `N`-th roots of `a` to `N`-th roots of `a`. -/
lemma kbarHom_pow (φ : Ω₁ →ₐ[K] Ω₂) {N : ℕ} {a : Kˣ} {α : (kbar K Ω₁)ˣ}
    (h : α ^ N = Units.map (algebraMap K (kbar K Ω₁) : K →* kbar K Ω₁) a) :
    Units.map (kbarHom φ : kbar K Ω₁ →* kbar K Ω₂) α ^ N =
      Units.map (algebraMap K (kbar K Ω₂) : K →* kbar K Ω₂) a := by
  rw [← map_pow, h]
  ext
  simp

set_option synthInstance.maxHeartbeats 400000 in
-- the actions of `G_K` on `K̄^×` are found slowly
/-- **Kummer cocycles along a `K`-isomorphism `φ : Ω₁ ≃ Ω₂`**: if `g ∈ G_K(Ω₂)` acts on `K̄` as
`φ σ φ⁻¹`, then `φ⁻¹` maps the Kummer cocycle of the root `α` at `g` to that of `φ⁻¹(α)` at
`σ`. -/
lemma muEquiv_kummerFun (φ : Ω₁ ≃ₐ[K] Ω₂) (N : ℕ) [NeZero N] (a : Kˣ) (α : (kbar K Ω₂)ˣ)
    (hα : α ^ N = Units.map (algebraMap K (kbar K Ω₂) : K →* kbar K Ω₂) a)
    (g : Gk K Ω₂) (σ : Gk K Ω₁)
    (hg : ∀ x : kbar K Ω₂, (g x : Ω₂) = φ (σ (kbarHom φ.symm.toAlgHom x) : Ω₁)) :
    muEquiv φ.toRingEquiv N (KummerTheory.muMap N (kbar K Ω₂) Ω₂
        (kummerFun α (smul_pow_of_pow_eq hα) g)) =
      KummerTheory.muMap N (kbar K Ω₁) Ω₁
        (kummerFun (Units.map (kbarHom φ.symm.toAlgHom : kbar K Ω₂ →* kbar K Ω₁) α)
          (smul_pow_of_pow_eq (kbarHom_pow _ hα)) σ) := by
  apply Mu.ext
  apply Units.ext
  change φ.symm (((g • α / α : (kbar K Ω₂)ˣ) : kbar K Ω₂) : Ω₂) =
    (((σ • Units.map (kbarHom φ.symm.toAlgHom : kbar K Ω₂ →* kbar K Ω₁) α /
      Units.map (kbarHom φ.symm.toAlgHom : kbar K Ω₂ →* kbar K Ω₁) α : (kbar K Ω₁)ˣ) :
        kbar K Ω₁) : Ω₁)
  simp only [Units.val_div_eq_div_val, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_coe, IntermediateField.coe_div, map_div₀]
  congr 1
  · change φ.symm ((g (α : kbar K Ω₂) : kbar K Ω₂) : Ω₂) = _
    rw [hg, AlgEquiv.symm_apply_apply]

end Kbar

section KumConst

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]

/-- `kummerMap_const` with the Kummer class of `c` written with a given root `α`. -/
lemma kummerMap_constUnit_eq (n : ℕ) [NeZero n] (c : kˣ) (α : (kbar k Ω)ˣ)
    (hα : α ^ n = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) c) :
    kummerMap D n (constUnit D c) =
      ContH1.map (piToGk D) (continuous_piToGk D) (KummerTheory.muMap n (kbar k Ω) Ω)
        continuous_of_discreteTopology (muMap_piToGk_smul D n)
        (ContH1.mk (kummerCocycle α (smul_pow_of_pow_eq hα))) := by
  rw [kummerMap_const, kummer_eq c α hα]

variable (n : ℕ) [NeZero n] {P' : Type u} [Group P'] [TopologicalSpace P']
  [MulDistribMulAction P' (Mu n Ω)] (φ : P' →* Gk k Ω) (hφ : Continuous φ)
  (hcomp : ∀ (g : P') (ζ : Mu n (kbar k Ω)),
    KummerTheory.muMap n (kbar k Ω) Ω (φ g • ζ) = g • KummerTheory.muMap n (kbar k Ω) Ω ζ)

omit [IsGalois (K₀ k t) Ω] in
variable (k) in
/-- **The Galois Kummer map pulled back along `φ : P' → G_k`**: `c ↦ φ^* κ_k(c)`, with
`μ_n(k̄) ⊆ μ_n(Ω)`. -/
def kumPull : kˣ →* ContH1 P' (Mu n Ω) :=
  (ContH1.map φ hφ (KummerTheory.muMap n (kbar k Ω) Ω) continuous_of_discreteTopology hcomp).comp
    (kummer n k (kbar k Ω))

omit [IsGalois (K₀ k t) Ω] in
/-- `kumPull` with the Kummer class written with a given root `α`. -/
lemma kumPull_eq (c : kˣ) (α : (kbar k Ω)ˣ)
    (hα : α ^ n = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) c) :
    kumPull k n φ hφ hcomp c = ContH1.mk (ContH1.cocyclesMap φ hφ
      (KummerTheory.muMap n (kbar k Ω) Ω) continuous_of_discreteTopology hcomp
      (kummerCocycle α (smul_pow_of_pow_eq hα))) := by
  rw [kumPull, MonoidHom.comp_apply, kummer_eq c α hα, ContH1.map_mk]

omit [IsGalois (K₀ k t) Ω] in
/-- **A representative of `kumPull c`**: cohomologous to `g ↦ φ(g)(α)/α`. -/
lemma cohomologous_repCocycle_kumPull (ψ : P' →* MulAut (Mu n Ω)) (hψ : ∀ g m, ψ g m = g • m)
    (c : kˣ) (α : (kbar k Ω)ˣ)
    (hα : α ^ n = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) c) :
    Cohomologous ψ (Env.repCocycle (kumPull k n φ hφ hcomp c))
      (fun g => KummerTheory.muMap n (kbar k Ω) Ω (kummerFun α (smul_pow_of_pow_eq hα) (φ g))) :=
  Env.cohomologous_of_mk_eq_frob ψ hψ (c := Quotient.out (kumPull k n φ hφ hcomp c))
    (d := ContH1.cocyclesMap φ hφ (KummerTheory.muMap n (kbar k Ω) Ω)
      continuous_of_discreteTopology hcomp (kummerCocycle α (smul_pow_of_pow_eq hα)))
    ((Env.mk_repCocycle _).trans (kumPull_eq n φ hφ hcomp c α hα))

end KumConst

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

/-- **The augmentation `P → G_K`** (`augT`: `Π^tp_X̲ → Π_X̲ → G_K`, restricted to `P`). -/
def augP : P →* Gk K (Ω E) :=
  (Env.augT (galoisData E ℓ M false) O V hV).comp P.subtype

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma augP_apply (γ : P) :
    augP O hV P γ = Env.augT (galoisData E ℓ M false) O V hV (γ : TempPi _ O V hV) :=
  rfl

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma continuous_augP : Continuous (augP O hV P) :=
  (Env.continuous_augT _ O V hV).comp continuous_subtype_val

/-- **The Galois Kummer class of `a ∈ K^×`, pulled back to `P` along the augmentation**:
`(aug|_P)^* κ_K(a)` with `μ_N(K̄) ⊆ μ_N(Ω(E))`. -/
def kumAug : Kˣ →* ContH1 P (Mu N (Ω E)) :=
  kumPull K N (augP O hV P) (continuous_augP O hV P) fun γ ζ =>
    muMap_piToGk_smul (galoisData E ℓ M false) N
      (tempToPi (galoisData E ℓ M false) O V hV (γ : TempPi (galoisData E ℓ M false) O V hV)) ζ

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `kumAug` with the Kummer class written with a given root `α` (`kumPull_eq`). -/
lemma kumAug_eq (a : Kˣ) (α : (kbar K (Ω E))ˣ)
    (hα : α ^ N = Units.map (algebraMap K (kbar K (Ω E)) : K →* kbar K (Ω E)) a) :
    kumAug O hV P N a =
      ContH1.mk (ContH1.cocyclesMap (augP O hV P) (continuous_augP O hV P)
        (KummerTheory.muMap N (kbar K (Ω E)) (Ω E)) continuous_of_discreteTopology
        (fun γ ζ => muMap_piToGk_smul (galoisData E ℓ M false) N
          (tempToPi (galoisData E ℓ M false) O V hV (γ : TempPi (galoisData E ℓ M false) O V hV))
            ζ) (kummerCocycle α (smul_pow_of_pow_eq hα))) :=
  kumPull_eq _ _ _ _ a α hα

set_option maxHeartbeats 1000000 in
-- `ι` at the Tate-curve objects is slow to unify
omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **The Kummer class of `a ∈ K^×`, through the level and `ι`, is the Galois Kummer class
pulled back along the augmentation** (**proved**): for `a ∈ K^×`,
`kumLev j (constUnit a) = (aug|_P)^* κ_K(a)`. From `kummerMap_const` and
`piToGk_toLevel_iotaP`; the two cocycles agree pointwise for the roots `α` and `φ⁻¹(α)`. -/
theorem kumLev_constUnit (j : ℕ) (a : Kˣ) :
    kumLev hgp hC O hV T hC1 P h1 N j
        (constUnit (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)) a) =
      kumAug O hV P N a := by
  have hα := kummerRoot_pow N K (kbar K Ωq) a
  refine Eq.trans ?_ (kumAug_eq O hV P N a _ (kbarHom_pow (omegaEquiv hC).symm.toAlgHom hα)).symm
  refine Eq.trans (congrArg (fun x => ContH1.map (iotaP hgp hC O hV T P h1)
      (continuous_iotaP hgp hC O hV T P h1) (muMap hC N).toMonoidHom
      continuous_of_discreteTopology (fun γ ζ => muMap_iota_smul hgp hC O hV N γ ζ)
      (resLevel hC1 j N (toTempMu (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)) O
        (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) N x)))
      (kummerMap_constUnit_eq _ N a _ hα)) ?_
  refine Env.map_map_map_map_mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun γ => ?_
  exact muEquiv_kummerFun (omegaEquiv hC) N a _ hα _ _
    (piToGk_toLevel_iotaP hgp hC O hV T hC1 P h1 j γ)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **A representative of `kumAug a`** (**proved**, `cohomologous_repCocycle_kumPull`): for any
`N`-th root `α ∈ K̄` of `a`, the representative cocycle of `(aug|_P)^* κ_K(a)` is cohomologous to
`γ ↦ aug(γ)(α)/α`. -/
theorem cohomologous_repCocycle_kumAug (φ : P →* MulAut (Mu N (Ω E)))
    (hφ : ∀ g m, φ g m = g • m) (a : Kˣ) (α : (kbar K (Ω E))ˣ)
    (hα : α ^ N = Units.map (algebraMap K (kbar K (Ω E)) : K →* kbar K (Ω E)) a) :
    Cohomologous φ (Env.repCocycle (kumAug O hV P N a))
      (fun γ => KummerTheory.muMap N (kbar K (Ω E)) (Ω E)
        (kummerFun α (smul_pow_of_pow_eq hα) (augP O hV P γ))) :=
  cohomologous_repCocycle_kumPull _ _ _ _ φ hφ a α hα

end Const

/-! ### The Frobenius-like container of the chosen system, its constants and `θ` -/

section Frob

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **The Frobenius-like container of the chosen theta system**: for every `N ≥ 1` the units of
the coordinate ring of the level `L (N - 1)` (a finite étale cover `Ÿ'_{2N}` of `E_q ∖ {O}`, MR14);
the product over `N`. Its elements are families of actual functions (Frobenius-like data). A `def`
(not an `abbrev`) with its own group instance, so that instances are found quickly at concrete
fields. -/
def FrobCont : Type u :=
  ∀ N : ℕ+, units (fieldData (transcendental_tau t.tateCurve)
    (thetaSysL h2 h12 hs O hO ((N : ℕ) - 1)) (thetaSysL_open h2 h12 hs O hO ((N : ℕ) - 1)))

instance : CommGroup (FrobCont h2 h12 hs hO) :=
  inferInstanceAs (CommGroup (∀ N : ℕ+, units (fieldData (transcendental_tau t.tateCurve)
    (thetaSysL h2 h12 hs O hO ((N : ℕ) - 1)) (thetaSysL_open h2 h12 hs O hO ((N : ℕ) - 1)))))

/-- **The constants `K^× → FrobCont`**: `a ↦ (N ↦ a)` (`constUnit` at every level). -/
def constF : Kˣ →* FrobCont h2 h12 hs hO :=
  MonoidHom.pi fun N : ℕ+ => {
    toFun := constUnit (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO ((N : ℕ) - 1)) (thetaSysL_open h2 h12 hs O hO ((N : ℕ) - 1)))
    map_one' := Subtype.ext (by ext; simp [constUnit])
    map_mul' := fun a b => Subtype.ext (by ext; simp [constUnit]) }

lemma constF_apply (a : Kˣ) (N : ℕ+) :
    constF h2 h12 hs hO a N = constUnit (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO ((N : ℕ) - 1)) (thetaSysL_open h2 h12 hs O hO ((N : ℕ) - 1))) a :=
  rfl

/-- `constF` is injective (`K → F` is injective). -/
lemma constF_injective : Function.Injective (constF h2 h12 hs hO) := by
  intro a b h
  have e := congrArg (fun f : FrobCont h2 h12 hs hO => ((f 1).1 : _).1) h
  exact Units.ext ((algebraMap K _).injective e)

/-- **The Frobenius-like theta function `Θ_F`**: the family `N ↦ η_{N-1}` (`thetaFrob`). -/
def thetaF : FrobCont h2 h12 hs hO := fun N => thetaFrob h2 h12 hs hO (N : ℕ)

/-- **The Kummer map of the Frobenius-like container, all levels**: `(f_N)_N ↦ (kumFrob N f_N)_N`
with values in `∏_N H¹(P, μ_N)`. -/
def kumFrobAll (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) :
    FrobCont h2 h12 hs hO →* ∀ N : ℕ+, ContH1 P (Mu (N : ℕ) (Ω E)) :=
  MonoidHom.pi fun N : ℕ+ => (kumFrob h2 h12 hs hO hgp hC hV P h1 (N : ℕ)).comp
    (Pi.evalMonoidHom _ N)

/-- **The Kummer map of the Frobenius-like container, followed by maps `c N` of the classes**:
`(f_N)_N ↦ (c N (kumFrob N f_N))_N` (`kumFrobAll` for `c N = id`). -/
def kumFrobComp (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) {C : ℕ+ → Type*} [∀ N, Monoid (C N)]
    (c : ∀ N : ℕ+, ContH1 P (Mu (N : ℕ) (Ω E)) →* C N) : FrobCont h2 h12 hs hO →* ∀ N, C N :=
  MonoidHom.pi fun N : ℕ+ => (c N).comp ((kumFrob h2 h12 hs hO hgp hC hV P h1 (N : ℕ)).comp
    (Pi.evalMonoidHom _ N))

lemma kumFrobComp_apply (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) {C : ℕ+ → Type*} [∀ N, Monoid (C N)]
    (c : ∀ N : ℕ+, ContH1 P (Mu (N : ℕ) (Ω E)) →* C N) (f : FrobCont h2 h12 hs hO) (N : ℕ+) :
    kumFrobComp h2 h12 hs hO hgp hC hV P h1 c f N =
      c N (kumFrob h2 h12 hs hO hgp hC hV P h1 (N : ℕ) (f N)) :=
  rfl

/-- **`kumFrobComp c Θ_F = (c N (thetaClassPull N))_N`**. **By definition**
(`kumFrob_thetaFrob`, `rfl`); not a proof of IUT II, Prop. 3.3. -/
theorem kumFrobComp_thetaF (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) {C : ℕ+ → Type*} [∀ N, Monoid (C N)]
    (c : ∀ N : ℕ+, ContH1 P (Mu (N : ℕ) (Ω E)) →* C N) :
    kumFrobComp h2 h12 hs hO hgp hC hV P h1 c (thetaF h2 h12 hs hO) =
      fun N : ℕ+ => c N (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (N : ℕ)) :=
  rfl

/-- **`kumFrobAll Θ_F = (thetaClassPull N)_N`**. **By definition** (`kumFrob_thetaFrob`, `rfl`);
not a proof of IUT II, Prop. 3.3. -/
theorem kumFrobAll_thetaF (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) :
    kumFrobAll h2 h12 hs hO hgp hC hV P h1 (thetaF h2 h12 hs hO) =
      fun N : ℕ+ => thetaClassPull h2 h12 hs hO hgp hC hV P h1 (N : ℕ) :=
  rfl

set_option maxHeartbeats 1000000 in
-- `ι` at the Tate-curve objects is slow to unify
/-- **`kumFrob` on the constants is the Galois Kummer map read through the augmentation**
(**proved**, `kumLev_constUnit` at the chosen system): `kumFrob N (a) = (aug|_P)^* κ_K(a)`. -/
theorem kumFrob_constUnit (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (N : ℕ) [NeZero N] (a : Kˣ) :
    kumFrob h2 h12 hs hO hgp hC hV P h1 N
        (constUnit (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO (N - 1)) (thetaSysL_open h2 h12 hs O hO (N - 1))) a) =
      kumAug O hV P N a :=
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  kumLev_constUnit hgp hC O hV (tateDataX O hO hs h12) (thetaSysC1 h2 h12 hs O hO _ _) P h1 N
    (N - 1) a

/-- **`kumFrobComp c ∘ constF = (c N ∘ kumAug N)_N`** (**proved**, `kumFrob_constUnit`). -/
theorem kumFrobComp_constF (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) {C : ℕ+ → Type*} [∀ N, Monoid (C N)]
    (c : ∀ N : ℕ+, ContH1 P (Mu (N : ℕ) (Ω E)) →* C N) (a : Kˣ) :
    kumFrobComp h2 h12 hs hO hgp hC hV P h1 c (constF h2 h12 hs hO a) =
      fun N : ℕ+ => c N (kumAug O hV P (N : ℕ) a) :=
  funext fun N => congrArg (c N) (kumFrob_constUnit h2 h12 hs hO hgp hC hV P h1 (N : ℕ) a)

/-- **`kumFrobAll ∘ constF = (kumAug N)_N`** (**proved**, `kumFrob_constUnit`). -/
theorem kumFrobAll_constF (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (a : Kˣ) :
    kumFrobAll h2 h12 hs hO hgp hC hV P h1 (constF h2 h12 hs hO a) =
      fun N : ℕ+ => kumAug O hV P (N : ℕ) a :=
  funext fun N => kumFrob_constUnit h2 h12 hs hO hgp hC hV P h1 (N : ℕ) a

end Frob

end Iut.EtaleTheta.CoordChange

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
