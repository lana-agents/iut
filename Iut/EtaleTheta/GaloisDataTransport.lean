/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TemperedTransport
import TemperedFundamentalGroups.Tempered.Kummer
import Iut.Reconstruction.Cusp.GaloisConj

/-!
# Transport of the tempered group of Galois data along a field isomorphism (WP-B0c)

`pi1`'s Galois data `D : GaloisData k t` present an affine curve as the normalization `Spec D.R`
of the `t`-line in a finite extension `D.L` of `k(t)` inside an algebraically closed field `Ω`.
Two presentations of the same curve in different fields `Ω₁`, `Ω₂` (with different coordinates
`t₁`, `t₂`) are compared through a `k`-algebra isomorphism `φ : Ω₁ ≃ₐ[k] Ω₂` such that

* `φ` maps `k[t₁]` onto `k[t₂]` (`hA₁`, `hA₂`; e.g. `φ(t₁) = a·t₂ + b` with `a ∈ k^×`, which is the
  situation of a Weierstrass change of variables), and
* `φ` maps `D₁.L` onto `D₂.L` (`hL`).

Then `φ` restricts to an isomorphism of the coordinate rings `D₁.R ≃ₐ[k] D₂.R` (`coordEquiv`,
integral closures of `k[t_i]` in `D_i.L`), and, when the finite groups `D_i.A` are trivial (curves,
not orbicurves), **`tempPiEquiv : TempPi D₁ O V₁ ≃ₜ* TempPi D₂ O V₂`** for `V₁ = φ⁻¹(V₂)`: change of
the geometric point along `φ` (`temperedPi1PointEquiv`) followed by change of the coordinate ring
along `coordEquiv` (`temperedPi1RingEquiv`).

Generic and proved; the only inputs are the stated compatibilities of `φ`.
-/

universe u

open AffOrbicurve Pi1.Orbifold TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.EtaleTheta

section Coord

variable {k Ω₁ Ω₂ : Type u} [Field k] [Field Ω₁] [Field Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]
  {t₁ : Ω₁} {t₂ : Ω₂} {F₁ : IntermediateField (K₀ k t₁) Ω₁} {F₂ : IntermediateField (K₀ k t₂) Ω₂}
  (φ : Ω₁ →ₐ[k] Ω₂) (hA : ∀ x ∈ A₀ k t₁, φ x ∈ A₀ k t₂) (hL : ∀ x ∈ F₁, φ x ∈ F₂)

/-- `φ` restricted to `k[t₁] → k[t₂]`. -/
def A₀Map : A₀ k t₁ →+* A₀ k t₂ :=
  ((φ : Ω₁ →+* Ω₂).comp (A₀ k t₁).val.toRingHom).codRestrict (A₀ k t₂).toSubring
    fun x => hA x.1 x.2

include hA in
lemma isIntegral_map {x : Ω₁} (hx : IsIntegral (A₀ k t₁) x) : IsIntegral (A₀ k t₂) (φ x) :=
  IsIntegral.map_of_comp_eq (A₀Map φ hA) (φ : Ω₁ →+* Ω₂) (RingHom.ext fun _ => rfl) hx

/-- **`φ` restricted to the coordinate rings** `coordRing k t₁ F₁ → coordRing k t₂ F₂`. -/
def coordMap : CoordRing k t₁ F₁ →ₐ[k] CoordRing k t₂ F₂ where
  toFun r := CoordRing.mk (φ (algebraMap _ Ω₁ r)) (hL _ (CoordRing.algebraMap_mem r))
    (isIntegral_map φ hA (CoordRing.isIntegral_algebraMap r))
  map_one' := CoordRing.ext (by simp)
  map_mul' _ _ := CoordRing.ext (by simp)
  map_zero' := CoordRing.ext (by simp)
  map_add' _ _ := CoordRing.ext (by simp)
  commutes' c := CoordRing.ext (by
    simp only [CoordRing.algebraMap_mk]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, AlgHom.commutes])

@[simp] lemma algebraMap_coordMap (r : CoordRing k t₁ F₁) :
    algebraMap _ Ω₂ (coordMap φ hA hL r) = φ (algebraMap _ Ω₁ r) := rfl

end Coord

section Equiv

variable {k Ω₁ Ω₂ : Type u} [Field k] [Field Ω₁] [Field Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]
  {t₁ : Ω₁} {t₂ : Ω₂} {F₁ : IntermediateField (K₀ k t₁) Ω₁} {F₂ : IntermediateField (K₀ k t₂) Ω₂}
  (φ : Ω₁ ≃ₐ[k] Ω₂) (hA₁ : ∀ x ∈ A₀ k t₁, φ x ∈ A₀ k t₂) (hA₂ : ∀ x ∈ A₀ k t₂, φ.symm x ∈ A₀ k t₁)
  (hL : ∀ x, x ∈ F₁ ↔ φ x ∈ F₂)

/-- **The isomorphism of coordinate rings induced by `φ`.** -/
def coordEquiv : CoordRing k t₁ F₁ ≃ₐ[k] CoordRing k t₂ F₂ :=
  AlgEquiv.ofAlgHom (coordMap (φ : Ω₁ →ₐ[k] Ω₂) hA₁ fun x hx => (hL x).1 hx)
    (coordMap (φ.symm : Ω₂ →ₐ[k] Ω₁) hA₂ fun x hx => (hL _).2 (by simpa using hx))
    (AlgHom.ext fun r => CoordRing.ext (by simp))
    (AlgHom.ext fun r => CoordRing.ext (by simp))

@[simp] lemma algebraMap_coordEquiv (r : CoordRing k t₁ F₁) :
    algebraMap _ Ω₂ (coordEquiv φ hA₁ hA₂ hL r) = φ (algebraMap _ Ω₁ r) := rfl

end Equiv

section Temp

variable {k Ω₁ Ω₂ : Type u} [Field k] [Field Ω₁] [Field Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]
  {t₁ : Ω₁} {t₂ : Ω₂} (D₁ : GaloisData k t₁) (D₂ : GaloisData k t₂)
  [Subsingleton D₁.A] [Subsingleton D₂.A]
  (φ : Ω₁ ≃ₐ[k] Ω₂) (hA₁ : ∀ x ∈ A₀ k t₁, φ x ∈ A₀ k t₂) (hA₂ : ∀ x ∈ A₀ k t₂, φ.symm x ∈ A₀ k t₁)
  (hL : ∀ x, x ∈ D₁.L ↔ φ x ∈ D₂.L)
  (O : ValuationSubring k) {V₁ : ValuationSubring Ω₁} {V₂ : ValuationSubring Ω₂}
  (hV : ∀ x, φ x ∈ V₂ ↔ x ∈ V₁) (hV₁ : V₁.comap (algebraMap k Ω₁) = O)

/-- The isomorphism of two trivial groups. -/
def mulEquivOfSubsingleton (G H : Type*) [Group G] [Group H] [Subsingleton G] [Subsingleton H] :
    G ≃* H where
  toFun _ := 1
  invFun _ := 1
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _

/-- `D₁.R → Ω₂` through `φ` (the geometric point `φ ∘ (D₁.R → Ω₁)`). -/
abbrev algR₁Ω₂ : Algebra D₁.R Ω₂ := ((φ : Ω₁ →+* Ω₂).comp (algebraMap D₁.R Ω₁)).toAlgebra

/-- `φ` as an isomorphism of `D₁.R`-algebras (for the point `algR₁Ω₂`). -/
def phiR : @AlgEquiv D₁.R Ω₁ Ω₂ _ _ _ _ (algR₁Ω₂ D₁ φ) :=
  letI := algR₁Ω₂ D₁ φ
  { φ.toRingEquiv with commutes' := fun _ => rfl }

omit [Subsingleton D₁.A] [Subsingleton D₂.A] in
include hV hV₁ in
/-- `V₂` lies over `O`. -/
lemma comap_V₂ : V₂.comap (algebraMap k Ω₂) = O := by
  rw [← hV₁]
  ext c
  simp only [ValuationSubring.mem_comap]
  rw [← hV, AlgEquiv.commutes]

/-- **The tempered fundamental group of Galois data is transported along `φ`**:
`TempPi D₁ O V₁ ≃ₜ* TempPi D₂ O V₂` for curves (`D_i.A` trivial), when `φ` maps `k[t₁]` onto
`k[t₂]`, `D₁.L` onto `D₂.L` and `V₁` onto `V₂`. -/
def tempPiEquiv : TempPi D₁ O V₁ hV₁ ≃ₜ* TempPi D₂ O V₂ (comap_V₂ φ O hV hV₁) :=
  letI := algR₁Ω₂ D₁ φ
  haveI : IsScalarTower k D₁.R Ω₂ := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k Ω₂ c = φ (algebraMap D₁.R Ω₁ (algebraMap k D₁.R c))
    rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  (temperedPi1PointEquiv O D₁.R D₁.A (phiR D₁ φ) hV hV₁).trans
    (temperedPi1RingEquiv (coordEquiv φ hA₁ hA₂ hL) (mulEquivOfSubsingleton D₁.A D₂.A) V₂ _
      (fun a r => by
        rw [Subsingleton.elim a 1, Subsingleton.elim ((mulEquivOfSubsingleton D₁.A D₂.A) 1) 1,
          one_smul, one_smul])
      (fun _ => rfl))

end Temp

/-! ### Criteria for the compatibilities -/

section Criteria

variable {k Ω₁ Ω₂ : Type u} [Field k] [Field Ω₁] [Field Ω₂] [Algebra k Ω₁] [Algebra k Ω₂]
  {t₁ : Ω₁} {t₂ : Ω₂}

/-- `φ(k[t₁]) ⊆ k[t₂]` as soon as `φ(t₁) ∈ k[t₂]`. -/
lemma map_mem_A₀ (φ : Ω₁ →ₐ[k] Ω₂) (h : φ t₁ ∈ A₀ k t₂) : ∀ x ∈ A₀ k t₁, φ x ∈ A₀ k t₂ :=
  fun _ hx => (Algebra.adjoin_le (Set.singleton_subset_iff.2 h) :
    A₀ k t₁ ≤ (A₀ k t₂).comap φ) hx

/-- `φ(k(t₁)) ⊆ k(t₂)` as soon as `φ(t₁) ∈ k(t₂)`. -/
lemma map_mem_K₀ (φ : Ω₁ →ₐ[k] Ω₂) (h : φ t₁ ∈ K₀ k t₂) : ∀ x ∈ K₀ k t₁, φ x ∈ K₀ k t₂ := by
  intro x hx
  have hle : (K₀ k t₁).map φ ≤ K₀ k t₂ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff,
      Set.singleton_subset_iff]
    exact h
  exact hle ⟨x, hx, rfl⟩

lemma mem_range_algebraMap_iff (F : IntermediateField k Ω₁) (x : Ω₁) :
    x ∈ (algebraMap F Ω₁).range ↔ x ∈ F :=
  ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- The hypothesis of `galConjMul` for `P_i = k(t_i)`, from the images of `t₁`, `t₂`. -/
lemma range_iff_of (φ : Ω₁ ≃ₐ[k] Ω₂) (h₁ : φ t₁ ∈ K₀ k t₂) (h₂ : φ.symm t₂ ∈ K₀ k t₁) (x : Ω₁) :
    x ∈ (algebraMap (K₀ k t₁) Ω₁).range ↔ φ.toRingEquiv x ∈ (algebraMap (K₀ k t₂) Ω₂).range := by
  rw [mem_range_algebraMap_iff, mem_range_algebraMap_iff]
  refine ⟨map_mem_K₀ (φ : Ω₁ →ₐ[k] Ω₂) h₁ x, fun h => ?_⟩
  have := map_mem_K₀ (φ.symm : Ω₂ →ₐ[k] Ω₁) h₂ _ h
  simpa using this

/-- **The function fields correspond** if the conjugation by `φ` maps `D₁.H_L` onto `D₂.H_L`. -/
lemma mem_L_iff_of_conj (D₁ : GaloisData k t₁) (D₂ : GaloisData k t₂) (φ : Ω₁ ≃ₐ[k] Ω₂)
    (hK : ∀ x : Ω₁, x ∈ (algebraMap (K₀ k t₁) Ω₁).range ↔
      φ.toRingEquiv x ∈ (algebraMap (K₀ k t₂) Ω₂).range)
    (hH : ∀ σ, σ ∈ D₁.HL ↔ Reconstruction.HemiGenuine.galConjMul φ.toRingEquiv hK σ ∈ D₂.HL) :
    ∀ x, x ∈ D₁.L ↔ φ x ∈ D₂.L := by
  intro x
  change x ∈ IntermediateField.fixedField D₁.HL ↔ φ x ∈ IntermediateField.fixedField D₂.HL
  simp only [IntermediateField.mem_fixedField_iff]
  constructor
  · intro h τ hτ
    obtain ⟨σ, rfl⟩ := (Reconstruction.HemiGenuine.galConjMul φ.toRingEquiv hK).surjective τ
    rw [Reconstruction.HemiGenuine.galConjMul_apply]
    change φ (σ (φ.symm (φ x))) = φ x
    rw [AlgEquiv.symm_apply_apply, h σ ((hH σ).2 hτ)]
  · intro h σ hσ
    have := h _ ((hH σ).1 hσ)
    rw [Reconstruction.HemiGenuine.galConjMul_apply] at this
    change φ (σ (φ.symm (φ x))) = φ x at this
    rw [AlgEquiv.symm_apply_apply] at this
    exact φ.injective this

/-- `A = H ⧸ H_L` is trivial when `H ≤ H_L`. -/
lemma subsingleton_A_of_le (D : GaloisData k t₁) (h : D.H ≤ D.HL) : Subsingleton D.A := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientGroup.induction_on with
  | H x =>
    induction b using QuotientGroup.induction_on with
    | H y =>
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      exact h (x⁻¹ * y).2

end Criteria

end Iut.EtaleTheta
