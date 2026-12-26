/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import ContinuousKummerTheory.Kummer.Basic
import Mathlib.FieldTheory.KrullTopology

/-!
# Kummer maps are compatible with localization (WP-KAPPA2)

**Paper.** IUT II, Corollary 4.8 (iii) (`references/iut2.txt` l.9190–9205): the localization
functors/poly-morphisms `{π₁^{κ-sol}(†D^⊛) ↷ †M^⊛_{∞κ}}_j → (†M^{∞κ}_{v_j} ⊆ †M^{∞κ×}_{v_j})_v`
are "compatible, relative to the various [Kummer/"Kummer-theoretic"] isomorphisms of (i), (ii)".

This file proves the Kummer-theoretic naturality that underlies this compatibility, on the
**field side** (generic): for a tower of fields `K → Ω` (`Ω` normal over `K`), a field
`K'` over `K` with an extension `Ω'` and a `K`-embedding `Φ : Ω → Ω'` (all as algebra
structures), the restriction `res : Gal(Ω'/K') → Gal(Ω/K)` (`q ↦ Φ⁻¹ ∘ q ∘ Φ`, Mathlib's
`AlgEquiv.restrictNormalHom`) is continuous for the Krull topologies (`continuous_res`), and the
Kummer maps commute with it:

  `res^* ∘ Φ_* ∘ κ_{K,n} = κ_{K',n} ∘ (K^× → K'^×)`  on `K^×`  (`kummer_res`),

where `Φ_* : μ_n(Ω) → μ_n(Ω')` (`muMap`) and `κ_{K,n} : K^× → H¹_cont(Gal(Ω/K), μ_n(Ω))` is the
Kummer map of `ContinuousKummerTheory` (`KummerTheory.kummer`), and `res^* ∘ Φ_*` is the induced
map on continuous cohomology (`ContH1.map`). **Proved**, no hypothesis beyond the field-theoretic
setting. For the κ-coric functions of the genuine Θ-data this is the compatibility of the Kummer
classes with the base change `F̄(x) → \bar{(F_mod)_v}(x)` (`Kappa/KummerLocGenuine.lean`).

**What this is not.** The paper's compatibility is relative to the *group-theoretic* Kummer
isomorphisms of IUT II Cor. 4.8 (i), (ii) (`π₁^{κ-sol}(†D^⊛) ↷ †M^⊛_{∞κ}` reconstructed from
`π₁(†D^⊚)` by [AbsTopIII] Thm 1.9), which are not constructed; the statement here is for the
Galois groups of the fields.
-/

noncomputable section

namespace Iut.Multiradial.Kappa.KummerLoc

open KummerTheory

variable {K K' Ω Ω' : Type*} [Field K] [Field K'] [Field Ω] [Field Ω']
  [Algebra K Ω] [Algebra K' Ω'] [Algebra K K'] [Algebra K Ω'] [IsScalarTower K K' Ω']
  [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] [Normal K Ω]

variable (K K' Ω Ω') in
/-- **The restriction `Gal(Ω'/K') → Gal(Ω/K)`** along `Φ = algebraMap Ω Ω'`: `q ↦ Φ⁻¹ ∘ q ∘ Φ`
(it maps `Φ(Ω)` to itself since `Ω/K` is normal). -/
def res : (Ω' ≃ₐ[K'] Ω') →* (Ω ≃ₐ[K] Ω) :=
  (AlgEquiv.restrictNormalHom Ω).comp (AlgEquiv.restrictScalarsHom K)

lemma res_commutes (q : Ω' ≃ₐ[K'] Ω') (x : Ω) :
    algebraMap Ω Ω' (res K K' Ω Ω' q x) = q (algebraMap Ω Ω' x) :=
  AlgEquiv.restrictNormal_commutes (q.restrictScalars K) Ω x

/-- **The restriction is continuous** for the Krull topologies. Proved: if `E ⊆ Ω` is finite over
`K` with basis `b`, every `q` fixing the `Φ(b i)` restricts to an element fixing `E`, and the
stabilizers of the `Φ(b i)` are open. -/
theorem continuous_res [Algebra.IsIntegral K' Ω'] : Continuous (res K K' Ω Ω') := by
  apply continuous_of_continuousAt_one
  intro U hU
  rw [map_one] at hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K Ω U).1 hU
  let b := Module.Free.chooseBasis K E
  let V : Set (Ω' ≃ₐ[K'] Ω') := ⋂ i, {q | q (algebraMap Ω Ω' (b i : Ω)) = algebraMap Ω Ω' (b i)}
  have hVo : IsOpen V := by
    apply isOpen_iInter_of_finite
    intro i
    exact stabilizer_isOpen_of_isIntegral (K := K') (algebraMap Ω Ω' (b i : Ω))
  have hV1 : (1 : Ω' ≃ₐ[K'] Ω') ∈ V := Set.mem_iInter.2 fun _ => rfl
  refine Filter.mem_map.2 (Filter.mem_of_superset (hVo.mem_nhds hV1) fun q hq => hEU ?_)
  have hb : ∀ i, res K K' Ω Ω' q (b i : Ω) = b i := by
    intro i
    apply (algebraMap Ω Ω').injective
    rw [res_commutes]
    exact Set.mem_iInter.1 hq i
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hxe : (⟨x, hx⟩ : E) = ∑ i, (b.repr ⟨x, hx⟩ i) • b i := (b.sum_repr _).symm
  have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : Ω) := by
    have := congrArg (fun y : E => (y : Ω)) hxe
    simp only at this
    refine this.trans ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul]
  rw [hx', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hb i]

variable (n : ℕ)

variable (Ω Ω') in
/-- **`Φ_* : μ_n(Ω) → μ_n(Ω')`.** -/
def muMap : Mu n Ω →* Mu n Ω' where
  toFun ζ := Mu.mk (Units.map (algebraMap Ω Ω' : Ω →* Ω') (Mu.val ζ)) (by
    rw [← map_pow, show Mu.val ζ ^ n = 1 from (mem_rootsOfUnity n _).1 ζ.2, map_one])
  map_one' := Mu.ext (by
    change Units.map (algebraMap Ω Ω' : Ω →* Ω') (Mu.val 1) = Mu.val 1
    simp)
  map_mul' ζ η := Mu.ext (by
    change Units.map (algebraMap Ω Ω' : Ω →* Ω') (Mu.val (ζ * η)) =
      Units.map (algebraMap Ω Ω' : Ω →* Ω') (Mu.val ζ) *
        Units.map (algebraMap Ω Ω' : Ω →* Ω') (Mu.val η)
    simp)

lemma val_muMap (ζ : Mu n Ω) :
    Mu.val (muMap Ω Ω' n ζ) = Units.map (algebraMap Ω Ω' : Ω →* Ω') (Mu.val ζ) := rfl

/-- `Φ_*` is equivariant along `res`. Proved. -/
lemma muMap_res_smul (q : Ω' ≃ₐ[K'] Ω') (ζ : Mu n Ω) :
    muMap Ω Ω' n (res K K' Ω Ω' q • ζ) = q • muMap Ω Ω' n ζ := by
  apply Mu.ext
  rw [Mu.val_smul, val_muMap, val_muMap, Mu.val_smul]
  ext
  simp [AlgEquiv.smul_units_def, res_commutes]

variable [Algebra.IsIntegral K Ω] [Algebra.IsIntegral K' Ω']

/-- **The induced map on cohomology** `res^* ∘ Φ_* : H¹(Gal(Ω/K), μ_n(Ω)) → H¹(Gal(Ω'/K'),
μ_n(Ω'))` (`ContH1.map`). -/
def h1Res : ContH1 (Ω ≃ₐ[K] Ω) (Mu n Ω) →* ContH1 (Ω' ≃ₐ[K'] Ω') (Mu n Ω') :=
  ContH1.map (res K K' Ω Ω') continuous_res (muMap Ω Ω' n) continuous_of_discreteTopology
    (muMap_res_smul n)

/-- **The Kummer maps commute with localization**: `res^* Φ_* κ_{K,n}(a) = κ_{K',n}(a)` for
`a ∈ K^×` (with `a` read in `K'` through `K → K'`). Proved: if `α^n = a` in `Ω`, then
`Φ(α)^n = a` in `Ω'`, and the cocycle `q ↦ q(Φα)/Φα` is the pull-back of `σ ↦ σα/α`. -/
theorem kummer_res [HasKummerRoots n K Ω] [HasKummerRoots n K' Ω'] (a : Kˣ) :
    h1Res n (kummer n K Ω a) =
      kummer n K' Ω' (Units.map (algebraMap K K' : K →* K') a) := by
  set α := kummerRoot n K Ω a
  have hα := kummerRoot_pow n K Ω a
  set β : Ω'ˣ := Units.map (algebraMap Ω Ω' : Ω →* Ω') α
  have hβ : β ^ n = Units.map (algebraMap K' Ω' : K' →* Ω')
      (Units.map (algebraMap K K' : K →* K') a) := by
    ext
    have h1 : (α : Ω) ^ n = algebraMap K Ω a := by
      have := congrArg Units.val hα
      simpa using this
    simp only [β, Units.coe_map, Units.val_pow_eq_pow_val, MonoidHom.coe_coe, ← map_pow, h1]
    simp [← IsScalarTower.algebraMap_apply]
  rw [kummer_eq a α hα, kummer_eq _ β hβ, h1Res, ContH1.map_mk]
  congr 1
  apply Subtype.ext
  funext q
  apply Mu.ext
  ext
  simp [ContH1.cocyclesMap_apply, val_muMap, β, AlgEquiv.smul_units_def, res_commutes]

end Iut.Multiradial.Kappa.KummerLoc
