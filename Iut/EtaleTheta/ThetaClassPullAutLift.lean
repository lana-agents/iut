/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.EtThThm16
import Iut.EtaleTheta.Env.ThetaAutLiftPull
import Iut.EtaleTheta.ThetaClassPull

/-!
# GKTEST
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.EtaleTheta.CoordChange

/-! ### `G_k` and `μ_N` along an isomorphism of algebraically closed fields -/

section Gk

variable {k Ω Ω' : Type u} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
  (e : Ω ≃ₐ[k] Ω')

/-- `k̄ ⊆ Ω` and `k̄ ⊆ Ω'` correspond under `e`. -/
def kbarEquivOf : kbar k Ω ≃ₐ[k] kbar k Ω' :=
  (IntermediateField.equivMap (kbar k Ω) e.toAlgHom).trans
    (IntermediateField.equivOfEq (algebraicClosure.map_eq_of_algEquiv e))

@[simp] lemma coe_kbarEquivOf (x : kbar k Ω) : (kbarEquivOf e x : Ω') = e x := rfl

@[simp] lemma coe_kbarEquivOf_symm (x : kbar k Ω') : ((kbarEquivOf e).symm x : Ω) = e.symm x := by
  obtain ⟨y, rfl⟩ := (kbarEquivOf e).surjective x
  rw [AlgEquiv.symm_apply_apply, coe_kbarEquivOf, AlgEquiv.symm_apply_apply]

/-- Conjugation by a field isomorphism is continuous for the Krull topologies. -/
lemma continuous_autCongr {L L' : Type u} [Field L] [Field L'] [Algebra k L] [Algebra k L']
    (f : L ≃ₐ[k] L') : Continuous (AlgEquiv.autCongr f) := by
  refine continuous_of_continuousAt_one (AlgEquiv.autCongr f) ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E', hE', hs'⟩ := (krullTopology_mem_nhds_one_iff k L' s).1 hs
  refine (krullTopology_mem_nhds_one_iff k L _).2 ⟨E'.map f.symm.toAlgHom, ?_, fun σ hσ => hs' ?_⟩
  · exact LinearEquiv.finiteDimensional (IntermediateField.equivMap E' f.symm.toAlgHom).toLinearEquiv
  · rintro ⟨x, hx⟩
    have h1 := hσ ⟨f.symm x, ⟨x, hx, rfl⟩⟩
    change σ (f.symm x) = f.symm x at h1
    change f (σ (f.symm x)) = x
    rw [h1, AlgEquiv.apply_symm_apply]

/-- **`G_k` in `Ω` and in `Ω'` correspond under `e`** (conjugation by `e|_{k̄}`); a homeomorphism
for the Krull topologies. -/
def gkEquivOf : Gk k Ω ≃ₜ* Gk k Ω' where
  toMulEquiv := AlgEquiv.autCongr (kbarEquivOf e)
  continuous_toFun := continuous_autCongr (kbarEquivOf e)
  continuous_invFun := continuous_autCongr (kbarEquivOf e).symm

lemma coe_gkEquivOf_apply (g : Gk k Ω) (x : kbar k Ω') :
    (gkEquivOf e g x : Ω') = e (g ((kbarEquivOf e).symm x)) := rfl

/-- The value of the cyclotomic character on `ζ`, computed through any `x ∈ k̄` with `x = ζ`. -/
lemma coe_psiMu_eq (n : ℕ) [NeZero n] (σ : Gk k Ω) (ζ : Mu n Ω) (x : kbar k Ω)
    (hx : (x : Ω) = ((Mu.val ζ : Ωˣ) : Ω)) :
    ((Mu.val (Env.psiMu n σ ζ) : Ωˣ) : Ω) = (σ x : Ω) := by
  obtain ⟨ζ₀, rfl⟩ := (Env.muEquiv (k := k) (Ω := Ω) n).surjective ζ
  have h0 : x = ((Mu.val ζ₀ : (kbar k Ω)ˣ) : kbar k Ω) := Subtype.ext hx
  rw [Env.psiMu_muEquiv, h0]
  rfl

/-- Every element of `μ_n(Ω)` lies in `k̄`. -/
lemma exists_kbar_eq (n : ℕ) [NeZero n] (ζ : Mu n Ω) :
    ∃ x : kbar k Ω, (x : Ω) = ((Mu.val ζ : Ωˣ) : Ω) := by
  obtain ⟨ζ₀, rfl⟩ := (Env.muEquiv (k := k) (Ω := Ω) n).surjective ζ
  exact ⟨(Mu.val ζ₀ : (kbar k Ω)ˣ), rfl⟩

/-- **The cyclotomic characters correspond** under `gkEquivOf e` and `μ_n(Ω') ≅ μ_n(Ω)` along
`e⁻¹`. -/
lemma muEquiv_psiMu (n : ℕ) [NeZero n] (g : Gk k Ω) (ζ : Mu n Ω') :
    muEquiv e.toRingEquiv n (Env.psiMu n (gkEquivOf e g) ζ) =
      Env.psiMu n g (muEquiv e.toRingEquiv n ζ) := by
  obtain ⟨x', hx'⟩ := exists_kbar_eq (k := k) n ζ
  apply Mu.ext
  apply Units.ext
  change e.symm ((Mu.val (Env.psiMu n (gkEquivOf e g) ζ) : Ω'ˣ) : Ω') = _
  rw [coe_psiMu_eq n _ ζ x' hx', coe_psiMu_eq n g _ ((kbarEquivOf e).symm x')]
  · rw [coe_gkEquivOf_apply, AlgEquiv.symm_apply_apply]
  · rw [coe_kbarEquivOf_symm, hx']
    rfl

end Gk

/-! ### Kummer cocycles along an isomorphism of the coefficients -/

section Kum

variable {G G' μ μ' : Type u} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
  [CommGroup μ] [CommGroup μ'] [TopologicalSpace μ] [TopologicalSpace μ'] [DiscreteTopology μ]
  [DiscreteTopology μ'] [IsTopologicalGroup μ] [IsTopologicalGroup μ']
  {ψ : G →* MulAut μ} {ψ' : G' →* MulAut μ'}

omit [DiscreteTopology μ'] in
lemma transport_mem_contCocycles (gG : G ≃ₜ* G') (m : μ' ≃* μ)
    (hm : ∀ g ζ, m.symm (ψ g ζ) = ψ' (gG g) (m.symm ζ)) {κ : G → μ}
    (hκ : κ ∈ Env.contCocycles ψ) : (fun s => m.symm (κ (gG.symm s))) ∈ Env.contCocycles ψ' := by
  refine ⟨fun s t => ?_, continuous_of_discreteTopology.comp (hκ.2.comp gG.symm.continuous)⟩
  change m.symm (κ (gG.symm (s * t))) = m.symm (κ (gG.symm s)) * ψ' s (m.symm (κ (gG.symm t)))
  rw [map_mul, hκ.1, map_mul, hm, ContinuousMulEquiv.apply_symm_apply]

/-- **Continuous cocycles correspond** under `gG : G ≃ₜ* G'` and `m : μ' ≃* μ` compatible with
`ψ`, `ψ'`. -/
lemma mem_contCocycles_iff_transport (gG : G ≃ₜ* G') (m : μ' ≃* μ)
    (hψm : ∀ g ζ, m (ψ' (gG g) ζ) = ψ g (m ζ)) (κ : G → μ) :
    κ ∈ Env.contCocycles ψ ↔ (fun s => m.symm (κ (gG.symm s))) ∈ Env.contCocycles ψ' := by
  have hm : ∀ g ζ, m.symm (ψ g ζ) = ψ' (gG g) (m.symm ζ) := fun g ζ => by
    rw [MulEquiv.symm_apply_eq, hψm, MulEquiv.apply_symm_apply]
  refine ⟨transport_mem_contCocycles gG m hm, fun h => ?_⟩
  have hm' : ∀ g ζ, m.symm.symm (ψ' g ζ) = ψ (gG.symm g) (m.symm.symm ζ) := fun g ζ => by
    rw [MulEquiv.symm_symm, ← hψm, ContinuousMulEquiv.apply_symm_apply]
  have := transport_mem_contCocycles gG.symm m.symm hm' h
  convert this using 1
  funext s
  simp

end Kum

/-! ### The augmentations along `ι` -/

open Anabelian Anabelian.Genuine CurvesJacobian

attribute [local instance low] Classical.propDecidable

section Aug

variable {K : Type u} [Field K] [CharZero K] {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} {E' : WeierstrassCurve K} [E'.IsElliptic] (hC : C • E = E')
  (O : ValuationSubring K) {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **`ι` lies over `gkEquivOf (omegaEquiv hC)`**: `aug' ∘ ι = gG ∘ aug`. -/
theorem augT_iota (γ : TempPi (galoisData E ℓ M false) O V hV) :
    Env.augT (dataX E') O (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)
        (iota hgp hC O hV γ) =
      gkEquivOf (omegaEquiv hC) (Env.augT (galoisData E ℓ M false) O V hV γ) := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (tempToPi _ O V hV γ)
  change piToGk (dataX E') (tempToPi (dataX E') O (valX hC (V := V))
      (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) (iota hgp hC O hV γ)) =
    gkEquivOf (omegaEquiv hC)
      (piToGk (galoisData E ℓ M false) (tempToPi (galoisData E ℓ M false) O V hV γ))
  rw [tempToPi_iota hgp hC O hV γ σ hσ, ← hσ]
  change hToGk (dataX E') _ = gkEquivOf (omegaEquiv hC) (hToGk (galoisData E ℓ M false) σ)
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  have h1 := algebraMap_hToGk_apply (dataX E') ⟨_, galConj_mem hgp hC σ⟩ x
  refine h1.trans ?_
  rw [coe_gkEquivOf_apply]
  have h2 := algebraMap_hToGk_apply (galoisData E ℓ M false) σ ((kbarEquivOf (omegaEquiv hC)).symm x)
  change _ = omegaEquiv hC (algebraMap (kbar K (Ω E)) (Ω E) _)
  rw [h2, coe_kbarEquivOf_symm]
  rfl

end Aug

/-! ### [EtTh] Prop. 2.4 for the cover `X̲ → X` (named debt) -/

section Prop24

variable {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  (O : ValuationSubring K) {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **Named debt: [EtTh] Prop. 2.4 for the cover `X̲ → X`** (published; S. Mochizuki, *The étale
theta function and its Frobenioid-theoretic manifestations*, Publ. RIMS 45 (2009), Prop. 2.4,
"Characteristic Nature of Coverings", `references/etth.txt` l.1971–2021): every automorphism `α`
of the topological group `Π^tp_X̲` extends to an automorphism `α'` of `Π^tp_X` along the map
`Π^tp_X̲ → Π^tp_X` of the cover (`coverTempMap`), `α' ∘ cover = cover ∘ α`.

[EtTh] Prop. 2.4 says that an isomorphism `γ : Π^tp_X̲α ≅ Π^tp_X̲β` "induces isomorphisms
compatible with the various natural maps between the respective `Π^tp`'s of `X□, C□, Ÿ□`"; for
`α = β` the induced automorphism of `Π^tp_X` is compatible with the natural map up to an inner
automorphism of `Π^tp_X`, which can be absorbed into `α'`, giving the form stated here.

**Scope (verify).** [EtTh] Prop. 2.4 assumes: `K` a finite extension of `ℚ_p`, `l` odd, `X̲` of type
`(1, l-tors)` (here: `ℓ`, `M` of a model curve), and `X` with stable reduction over `O_K` with
singular split special fibre (split multiplicative reduction of `E`). The debt is claimed only
in that situation (it is used only at `v ∈ V^bad` of initial Θ-data, where `K_v / ℚ_p` is finite,
`ℓ ≥ 5` is prime and `E_v` has split multiplicative reduction); it is **possibly false** for the
general `K`, `ℓ`, `M` of this signature. That the record model `X̲_v` of the repository is
[EtTh]'s `X̲` of type `(1, ℤ/lℤ)` is the model caveat of `MonoTheta/GenuineRigidity.lean`. -/
def EtThProp24 : Prop :=
  ∀ α : TempPi (galoisData E ℓ M false) O V hV ≃ₜ* TempPi (galoisData E ℓ M false) O V hV,
    ∃ α' : TempPi (dataXG E) O V hV ≃ₜ* TempPi (dataXG E) O V hV,
      ∀ x, α' (coverTempMap E hgp O hV x) = coverTempMap E hgp O hV (α x)

variable {E hgp O hV} {C : VariableChange K} {E' : WeierstrassCurve K} [E'.IsElliptic]
  (hC : C • E = E')

/-- **`EtThProp24` along `ι`**: every automorphism of `Π^tp_X̲` extends along
`ι = tempPiXEquiv ∘ cover` to an automorphism of `Π^tp_{X'}` (conjugate `α'` by the isomorphism
`tempPiXEquiv`). Proved from `EtThProp24`; formal. -/
theorem exists_extend_iota (h : EtThProp24 E hgp O hV)
    (α : TempPi (galoisData E ℓ M false) O V hV ≃ₜ* TempPi (galoisData E ℓ M false) O V hV) :
    ∃ α' : TempPi (dataX E') O (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) ≃ₜ*
        TempPi (dataX E') O (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV),
      ∀ x, α' (iota hgp hC O hV x) = iota hgp hC O hV (α x) := by
  obtain ⟨α', hα'⟩ := h α
  refine ⟨((tempPiXEquiv hC O hV).symm.trans α').trans (tempPiXEquiv hC O hV), fun x => ?_⟩
  change tempPiXEquiv hC O hV (α' ((tempPiXEquiv hC O hV).symm
    (tempPiXEquiv hC O hV (coverTempMap E hgp O hV x)))) =
      tempPiXEquiv hC O hV (coverTempMap E hgp O hV (α x))
  rw [ContinuousMulEquiv.symm_apply_apply, hα']

end Prop24

end Iut.EtaleTheta.CoordChange
