/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Util.GaussGroupAlgebra
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Topology.Algebra.UniformRing

/-!
# The Gauss field `C = (Frac F[w^Γ])^` (WP-DOV)

For a field `F` with an ultrametric norm and a linearly ordered abelian group `Γ` this file
**constructs**

* `GaussFrac F Γ`, the fraction field of the group algebra `F[Γ]`, with the norm extending the
  Gauss norm (`Iut.GaussAlg.gauss`, multiplicative), as a `NormedField`, ultrametric, and a normed
  `k`-algebra for every normed field `k` over which `F` is a normed algebra;
* `GaussField F Γ`, its completion: a complete ultrametric normed field;
* for a character `χ : Multiplicative Γ →* Fˣ` with `‖χ γ‖ = 1`, the **twist** `w^γ ↦ χ(γ) w^γ`
  as an isometric ring automorphism `twistField χ` of `GaussField F Γ` fixing `F`
  (`twistField_algebraMap`, `norm_twistField`, `twistField_wpow`).

`w^γ` denotes the image of `single γ 1` (`wpow γ`). Everything is proved; no named hypothesis.
-/

open scoped NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.GaussAlg

variable (F : Type*) [NormedField F] [IsUltrametricDist F]
variable (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The fraction field of `F[Γ]`. -/
def GaussFrac : Type _ := FractionRing (AddMonoidAlgebra F Γ)

instance : Field (GaussFrac F Γ) := inferInstanceAs (Field (FractionRing _))

instance : Algebra (AddMonoidAlgebra F Γ) (GaussFrac F Γ) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (AddMonoidAlgebra F Γ) (GaussFrac F Γ) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

variable {F Γ}

lemma nonZeroDivisors_le_primeCompl :
    nonZeroDivisors (AddMonoidAlgebra F Γ) ≤ (gaussVal (F := F) (Γ := Γ)).supp.primeCompl :=
  fun _ hx h => nonZeroDivisors.ne_zero hx (gaussVal_eq_zero_iff.1 h)

variable (F Γ) in
/-- The Gauss valuation extended to the fraction field. -/
def gaussValFrac : Valuation (GaussFrac F Γ) ℝ≥0 :=
  (gaussVal (F := F) (Γ := Γ)).extendToLocalization (S := nonZeroDivisors _)
    nonZeroDivisors_le_primeCompl (GaussFrac F Γ)

lemma gaussValFrac_algebraMap (x : AddMonoidAlgebra F Γ) :
    gaussValFrac F Γ (algebraMap _ _ x) = gauss x :=
  Valuation.extendToLocalization_apply_map_apply (gaussVal (F := F) (Γ := Γ))
    nonZeroDivisors_le_primeCompl (GaussFrac F Γ) x

variable (F Γ) in
/-- The absolute value of the Gauss norm on the fraction field. -/
def gaussAbs : AbsoluteValue (GaussFrac F Γ) ℝ where
  toFun z := (gaussValFrac F Γ z : ℝ)
  map_mul' x y := by simp
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' _ := by simp
  add_le' x y := by
    have h := (gaussValFrac F Γ).map_add x y
    have h' : ((gaussValFrac F Γ (x + y) : ℝ≥0) : ℝ) ≤
        max (gaussValFrac F Γ x : ℝ) (gaussValFrac F Γ y : ℝ) := by
      exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

instance : NormedField (GaussFrac F Γ) := (gaussAbs F Γ).toNormedField

lemma norm_gaussFrac (x : GaussFrac F Γ) : ‖x‖ = (gaussValFrac F Γ x : ℝ) := rfl

lemma norm_algebraMap_gaussFrac (x : AddMonoidAlgebra F Γ) :
    ‖(algebraMap _ (GaussFrac F Γ) x)‖ = (gauss x : ℝ) := by
  rw [norm_gaussFrac, gaussValFrac_algebraMap]

instance : IsUltrametricDist (GaussFrac F Γ) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    simp only [norm_gaussFrac]
    exact_mod_cast (gaussValFrac F Γ).map_add x y

/-! ### The normed algebra structure over `F` and over normed fields below `F` -/

section Scalars

variable {k : Type*} [NormedField k] [NormedAlgebra k F]

instance : Algebra k (GaussFrac F Γ) :=
  ((algebraMap (AddMonoidAlgebra F Γ) (GaussFrac F Γ)).comp
    (algebraMap k (AddMonoidAlgebra F Γ))).toAlgebra

lemma algebraMap_k_gaussFrac (c : k) :
    algebraMap k (GaussFrac F Γ) c =
      algebraMap (AddMonoidAlgebra F Γ) (GaussFrac F Γ) (AddMonoidAlgebra.single 0
        (algebraMap k F c)) := rfl

lemma norm_algebraMap_k_gaussFrac (c : k) : ‖algebraMap k (GaussFrac F Γ) c‖ = ‖c‖ := by
  rw [algebraMap_k_gaussFrac, norm_algebraMap_gaussFrac, gauss_single, coe_nnnorm,
    norm_algebraMap']

instance : NormedAlgebra k (GaussFrac F Γ) where
  norm_smul_le c x := by
    rw [Algebra.smul_def, norm_mul, norm_algebraMap_k_gaussFrac]

end Scalars

/-! ### The completion -/

variable (F Γ) in
/-- **The Gauss field**: the completion of `GaussFrac F Γ`. -/
abbrev GaussField : Type _ := UniformSpace.Completion (GaussFrac F Γ)

instance : IsUltrametricDist (GaussField F Γ) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b =>
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact IsUltrametricDist.norm_add_le_max a b

/-- `w^γ ∈ GaussField F Γ`. -/
def wpow (γ : Γ) : GaussField F Γ :=
  ((algebraMap (AddMonoidAlgebra F Γ) (GaussFrac F Γ) (AddMonoidAlgebra.single γ 1) :
    GaussFrac F Γ) : GaussField F Γ)

lemma norm_wpow (γ : Γ) : ‖(wpow γ : GaussField F Γ)‖ = 1 := by
  rw [wpow, UniformSpace.Completion.norm_coe, norm_algebraMap_gaussFrac, gauss_single]
  simp

lemma wpow_add (γ δ : Γ) : (wpow (γ + δ) : GaussField F Γ) = wpow γ * wpow δ := by
  rw [wpow, wpow, wpow, ← UniformSpace.Completion.coe_mul, ← map_mul,
    AddMonoidAlgebra.single_mul_single, one_mul]

lemma wpow_zero : (wpow 0 : GaussField F Γ) = 1 := by
  rw [wpow, ← AddMonoidAlgebra.one_def, map_one, UniformSpace.Completion.coe_one]

/-- `F[Γ] → GaussField F Γ`. -/
def emb : AddMonoidAlgebra F Γ →+* GaussField F Γ :=
  (UniformSpace.Completion.coeRingHom).comp (algebraMap _ (GaussFrac F Γ))

lemma emb_apply (x : AddMonoidAlgebra F Γ) :
    emb x = ((algebraMap _ (GaussFrac F Γ) x : GaussFrac F Γ) : GaussField F Γ) := rfl

lemma norm_emb (x : AddMonoidAlgebra F Γ) : ‖(emb x : GaussField F Γ)‖ = (gauss x : ℝ) := by
  rw [emb_apply, UniformSpace.Completion.norm_coe, norm_algebraMap_gaussFrac]

lemma emb_single (γ : Γ) (a : F) :
    (emb (AddMonoidAlgebra.single γ a) : GaussField F Γ) =
      algebraMap F (GaussField F Γ) a * wpow γ := by
  rw [emb_apply, wpow, UniformSpace.Completion.algebraMap_def, ← UniformSpace.Completion.coe_mul,
    algebraMap_k_gaussFrac, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rfl

/-! ### The twist -/

section Twist

variable (χ : Multiplicative Γ →* Fˣ)

/-- The character `γ ↦ χ(γ) w^γ` with values in `F[Γ]`. -/
def twistChar : Multiplicative Γ →* AddMonoidAlgebra F Γ where
  toFun γ := AddMonoidAlgebra.single (Multiplicative.toAdd γ) (χ γ : F)
  map_one' := by
    rw [toAdd_one, _root_.map_one, Units.val_one]
    rfl
  map_mul' a b := by
    rw [AddMonoidAlgebra.single_mul_single, toAdd_mul, _root_.map_mul, Units.val_mul]

/-- **The twist** `w^γ ↦ χ(γ) w^γ` of `F[Γ]`. -/
def twist : AddMonoidAlgebra F Γ →ₐ[F] AddMonoidAlgebra F Γ :=
  AddMonoidAlgebra.lift F (AddMonoidAlgebra F Γ) Γ (twistChar χ)

lemma twist_single (γ : Γ) (r : F) :
    twist χ (AddMonoidAlgebra.single γ r) =
      AddMonoidAlgebra.single γ ((χ (Multiplicative.ofAdd γ) : F) * r) := by
  rw [twist, AddMonoidAlgebra.lift_single]
  change r • AddMonoidAlgebra.single γ (χ (Multiplicative.ofAdd γ) : F) = _
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_comm]

lemma coeff_twist (x : AddMonoidAlgebra F Γ) (γ : Γ) :
    (twist χ x).coeff γ = (χ (Multiplicative.ofAdd γ) : F) * x.coeff γ := by
  induction x using AddMonoidAlgebra.induction_on with
  | hadd x y hx hy =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hx, hy, mul_add]
  | hsmul r x hx =>
    rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, hx,
      smul_eq_mul, smul_eq_mul, mul_left_comm]
  | hM a =>
    rw [AddMonoidAlgebra.of_apply, twist_single, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [← h]
    · rw [mul_zero]

lemma twist_twist_inv (x : AddMonoidAlgebra F Γ) : twist χ (twist χ⁻¹ x) = x := by
  ext γ
  rw [coeff_twist, coeff_twist, ← mul_assoc, MonoidHom.inv_apply, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]

lemma twist_inv_twist (x : AddMonoidAlgebra F Γ) : twist χ⁻¹ (twist χ x) = x := by
  ext γ
  rw [coeff_twist, coeff_twist, ← mul_assoc, MonoidHom.inv_apply, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_mul]

variable {χ}

lemma gauss_twist (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) (x : AddMonoidAlgebra F Γ) :
    gauss (twist χ x) = gauss x := by
  have h : ∀ γ, ‖(twist χ x).coeff γ‖₊ = ‖x.coeff γ‖₊ := fun γ => by
    rw [coeff_twist, nnnorm_mul]
    have : ‖(χ (Multiplicative.ofAdd γ) : F)‖₊ = 1 := by
      rw [← NNReal.coe_inj, coe_nnnorm, hχ, NNReal.coe_one]
    rw [this, one_mul]
  refine le_antisymm (gauss_le_iff.2 fun γ => ?_) (gauss_le_iff.2 fun γ => ?_)
  · rw [h]
    exact nnnorm_coeff_le_gauss _ _
  · rw [← h]
    exact nnnorm_coeff_le_gauss _ _

lemma hχinv (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) (γ : Multiplicative Γ) : ‖((χ⁻¹) γ : F)‖ = 1 := by
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]

variable (χ) in
/-- The twist as a ring automorphism of `F[Γ]`. -/
def twistEquiv : AddMonoidAlgebra F Γ ≃+* AddMonoidAlgebra F Γ where
  toFun := twist χ
  invFun := twist χ⁻¹
  left_inv x := twist_inv_twist χ x
  right_inv x := twist_twist_inv χ x
  map_mul' := map_mul _
  map_add' := map_add _

variable (χ) in
/-- The twist on the fraction field. -/
def twistFrac : GaussFrac F Γ ≃+* GaussFrac F Γ :=
  IsFractionRing.ringEquivOfRingEquiv (twistEquiv χ)

lemma twistFrac_algebraMap (x : AddMonoidAlgebra F Γ) :
    twistFrac χ (algebraMap _ (GaussFrac F Γ) x) = algebraMap _ _ (twist χ x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ x

lemma norm_twistFrac (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) (z : GaussFrac F Γ) :
    ‖twistFrac χ z‖ = ‖z‖ := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra F Γ) z
  rw [map_div₀, twistFrac_algebraMap, twistFrac_algebraMap, norm_div, norm_div,
    norm_algebraMap_gaussFrac, norm_algebraMap_gaussFrac, norm_algebraMap_gaussFrac,
    norm_algebraMap_gaussFrac, gauss_twist hχ, gauss_twist hχ]

lemma continuous_twistFrac (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) : Continuous (twistFrac χ) := by
  refine AddMonoidHomClass.continuous_of_bound (twistFrac χ) 1 fun z => ?_
  rw [norm_twistFrac hχ, one_mul]

lemma twistFrac_symm' (z : GaussFrac F Γ) : twistFrac χ (twistFrac χ⁻¹ z) = z := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra F Γ) z
  rw [map_div₀, map_div₀, twistFrac_algebraMap, twistFrac_algebraMap, twistFrac_algebraMap,
    twistFrac_algebraMap, twist_twist_inv, twist_twist_inv]

lemma twistFrac_symm (z : GaussFrac F Γ) :
    twistFrac χ⁻¹ (twistFrac χ z) = z := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra F Γ) z
  have h : ∀ x, twist χ⁻¹ (twist χ x) = x := twist_inv_twist χ
  rw [map_div₀, map_div₀, twistFrac_algebraMap, twistFrac_algebraMap, twistFrac_algebraMap,
    twistFrac_algebraMap, h, h]

variable (χ) in
/-- **The twist on the Gauss field** (an isometric ring endomorphism; bijective by
`twistField_inv`). -/
def twistField (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) : GaussField F Γ →+* GaussField F Γ :=
  UniformSpace.Completion.mapRingHom (twistFrac χ).toRingHom (continuous_twistFrac hχ)

lemma twistField_coe (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) (z : GaussFrac F Γ) :
    twistField χ hχ (z : GaussField F Γ) = ((twistFrac χ z : GaussFrac F Γ) : GaussField F Γ) :=
  UniformSpace.Completion.mapRingHom_coe _ _

lemma norm_twistField (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) (z : GaussField F Γ) :
    ‖twistField χ hχ z‖ = ‖z‖ := by
  induction z using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((continuous_norm).comp
      (UniformSpace.Completion.continuous_map)) continuous_norm
  | ih a =>
    rw [twistField_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      norm_twistFrac hχ]

lemma twistField_inv (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) (z : GaussField F Γ) :
    twistField χ⁻¹ (hχinv hχ) (twistField χ hχ z) = z := by
  induction z using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((UniformSpace.Completion.continuous_map).comp
      (UniformSpace.Completion.continuous_map)) continuous_id
  | ih a =>
    rw [twistField_coe, twistField_coe, twistFrac_symm]

lemma twistField_inv' (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) (z : GaussField F Γ) :
    twistField χ hχ (twistField χ⁻¹ (hχinv hχ) z) = z := by
  induction z using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((UniformSpace.Completion.continuous_map).comp
      (UniformSpace.Completion.continuous_map)) continuous_id
  | ih a =>
    rw [twistField_coe, twistField_coe, twistFrac_symm']

variable (χ) in
/-- The twist as a ring automorphism of the Gauss field. -/
def twistFieldEquiv (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) : GaussField F Γ ≃+* GaussField F Γ where
  toFun := twistField χ hχ
  invFun := twistField χ⁻¹ (hχinv hχ)
  left_inv := twistField_inv hχ
  right_inv z := twistField_inv' hχ z
  map_mul' := map_mul _
  map_add' := map_add _

lemma twistField_wpow (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) (γ : Γ) :
    twistField χ hχ (wpow γ) =
      algebraMap F (GaussField F Γ) (χ (Multiplicative.ofAdd γ) : F) * wpow γ := by
  rw [wpow, twistField_coe, twistFrac_algebraMap, twist_single, mul_one,
    UniformSpace.Completion.algebraMap_def, ← UniformSpace.Completion.coe_mul]
  congr 1
  rw [algebraMap_k_gaussFrac, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rfl

lemma twistField_algebraMap (hχ : ∀ γ, ‖(χ γ : F)‖ = 1) (c : F) :
    twistField χ hχ (algebraMap F (GaussField F Γ) c) = algebraMap F (GaussField F Γ) c := by
  rw [UniformSpace.Completion.algebraMap_def, twistField_coe, algebraMap_k_gaussFrac,
    twistFrac_algebraMap, twist_single, ofAdd_zero, _root_.map_one, Units.val_one, one_mul]

end Twist

end Iut.GaussAlg
