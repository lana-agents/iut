/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Frobenioid.ArithDivRigid
import Iut.Frobenioid.NFKummerRigid
import Iut.Frobenioid.OrbitMap
import Iut.Multiradial.PrimeStrip.ModelAutPsi

/-!
# Rigidity of global model Frobenioids pulled back from `B(Gal(F̄/F))⁰` (MR30 Phase I, WP-H2c)

**IUT I, Corollary 5.3 (i), injectivity**, for the global model Frobenioids of IUT I,
Example 5.1. `references/iut1.txt`, l.8806–8817:

> "(i) For `i = 1, 2`, let `iF⊛` (respectively, `iF⊚`) be a category which is equivalent to the
> category `†F⊛` (respectively, `†F⊚`) of Example 5.1, (iii). [...] Then the natural map
> `Isom(1F⊛, 2F⊛) → Isom(Base(1F⊛), Base(2F⊛))` [...] is bijective."

## Setting

* `Γ` is a topological group (`π₁(C_{F_mod})` or `π₁(C̲_K)`).
* `P : B(Γ)⁰ ⥤ B(Gal(E/F))⁰` is a functor that, on objects and up to the targets' subgroups on
  morphisms, is induced by a continuous homomorphism `p : Γ → Gal(E/F)` (`hobj`, `hrep`).
* `E` is algebraically closed (`E = F̄`).
* The model Frobenioid has the monoids of [FrdI], Example 6.3 (`phiGal`, `bGalNF`, `divGalNF`),
  pulled back along `P`.

`F^⊛` is the case `Γ = π₁(C_{F_mod})`, `P = toGalBase`. `F^⊚` is the case `Γ = π₁(C̲_K)`,
`P = circToStar ⋙ toGalBase` (`Multiradial/Theater/Cor53i.lean`).

## Main result

**`galModel_autRigid`**: `(modelFrob Φ B divB).AutRigid`. Every automorphism over the identity
of the base is 2-isomorphic to the identity, so `F ↦ D` is injective on isomorphism classes
(`FrobCat.IsoClass.toD_injective`). There are no named hypotheses.

## Proof

Let `h` lie over the identity through `β`. Then:

* `ψ_A = psi h β A` is an automorphism of `B(A) = L_A^×`, where `L_A = Fix(P A)`
  (`PrimeStrip/ModelAutPsi.lean`).
* These automorphisms glue to one map `ψ : E → E` (`psiE`), using naturality along the
  inclusions `A ⊓ A' → A`.
* `ψ` is equivariant for `Gal(E/K₀)`, `K₀ = L_{Γ/Γ}`, using naturality along
  right-multiplication morphisms.
* `ψ` maps integers of `K₀` to integers (`ArithDiv.isIntegral_of_divG`).
* So `ψ = id` by the Kummer argument `NFKummer.eq_self`; this is `FixesRat`.
* `FixesDiv` follows: `ArithDiv.eq_of_fixes_divG`, via the effective cones and weak
  approximation.
* `ModelAut.rel_refl_of_fixes` concludes.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory NumberField Iut.Frobenioid

variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [IsGalois F E]
  [IsAlgClosed E] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (P : OrbitObj Γ ⥤ OrbitObj (GalG F E)) (p : Γ →* GalG F E)

namespace GalModel

/-- The model data pulled back along `P`. -/
abbrev Φ : DivMonoid.{0} (OrbitObj Γ) := (phiGal F E).comap P fun f hf => isFSM_map_of_orbit P f hf

/-- The rational functions pulled back along `P`. -/
abbrev B : GrpOn.{0} (OrbitObj Γ) := (bGalNF F E).comap P fun f hf => isFSM_map_of_orbit P f hf

/-- `Div_B` pulled back along `P`. -/
abbrev divB : DivHom (B P) (Φ P).toGrpOn :=
  (divGalNF F E).comap P fun f hf => isFSM_map_of_orbit P f hf

variable {P}

/-- The element of `E` of a rational function. -/
abbrev elem {A : OrbitObj Γ} (c : (B P).obj A) : E :=
  ((Additive.toMul c : (Fix (P.obj A))ˣ) : Fix (P.obj A))

lemma elem_ne_zero {A : OrbitObj Γ} (c : (B P).obj A) : elem c ≠ 0 := by
  intro h
  exact (Additive.toMul c).ne_zero (Subtype.ext h)

lemma elem_mem {A : OrbitObj Γ} (c : (B P).obj A) : elem c ∈ Fix (P.obj A) :=
  ((Additive.toMul c : (Fix (P.obj A))ˣ) : Fix (P.obj A)).2

lemma elem_injective {A : OrbitObj Γ} : Function.Injective (elem (P := P) (A := A)) :=
  fun c d h => Additive.toMul.injective (Units.ext (Subtype.ext h))

lemma elem_add {A : OrbitObj Γ} (c d : (B P).obj A) : elem (c + d) = elem c * elem d := rfl

/-- The rational function with value `y`. -/
def mkB {A : OrbitObj Γ} (y : E) (hy : y ∈ Fix (P.obj A)) (hy0 : y ≠ 0) : (B P).obj A :=
  Additive.ofMul (Units.mk0 (⟨y, hy⟩ : Fix (P.obj A)) fun h => hy0 (congrArg Subtype.val h))

@[simp] lemma elem_mkB {A : OrbitObj Γ} (y : E) (hy : y ∈ Fix (P.obj A)) (hy0 : y ≠ 0) :
    elem (mkB (P := P) y hy hy0) = y := rfl

lemma elem_pb {A A' : OrbitObj Γ} (f : A ⟶ A') (c : (B P).obj A') :
    elem ((B P).pb f c) = OrbitHom.rep (P.map f) (elem c) := rfl

variable (hobj : ∀ A, (P.obj A).H = A.H.map p)
  (hrep : ∀ {A A' : OrbitObj Γ} (f : A ⟶ A'), (p (OrbitHom.rep f))⁻¹ * OrbitHom.rep (P.map f) ∈
    (P.obj A').H)

include hrep in
/-- `P(f)` acts on `L_{A'}` through `p(rep f)`. -/
lemma rep_map_apply {A A' : OrbitObj Γ} (f : A ⟶ A') {y : E} (hy : y ∈ Fix (P.obj A')) :
    OrbitHom.rep (P.map f) y = p (OrbitHom.rep f) y := by
  have h := fix_apply (⟨y, hy⟩ : Fix (P.obj A')) (hrep f)
  rw [AlgEquiv.mul_apply] at h
  have := congrArg (p (OrbitHom.rep f)) h
  rwa [algEquiv_apply_inv] at this

include hobj in
/-- Elements of `p(A)` fix `L_A`. -/
lemma p_apply_of_mem {A : OrbitObj Γ} {a : Γ} (ha : a ∈ A.H) {y : E} (hy : y ∈ Fix (P.obj A)) :
    p a y = y :=
  fix_apply (⟨y, hy⟩ : Fix (P.obj A)) (by rw [hobj]; exact Subgroup.mem_map_of_mem p ha)

/-- The inclusion `Γ/(A ⊓ A') → Γ/A`. -/
def inclHom (A A' : OrbitObj Γ) : (⟨A.H ⊓ A'.H, A.isOpen.inter A'.isOpen⟩ : OrbitObj Γ) ⟶ A :=
  OrbitHom.ofRightMul _ A 1 fun a ha => by simpa using ha.1

lemma rep_inclHom_mem (A A' : OrbitObj Γ) : OrbitHom.rep (inclHom A A') ∈ A.H := by
  have := OrbitHom.mk_rep (inclHom A A')
  rw [inclHom, show (QuotientGroup.mk 1 : Γ ⧸ (A.H ⊓ A'.H)) = QuotientGroup.mk 1 from rfl,
    OrbitHom.ofRightMul_mk, one_mul] at this
  exact (mk_eq_one_iff).1 this

variable (h : (modelFrob (Φ P) (B P) (divB P)).Iso (modelFrob (Φ P) (B P) (divB P)))
  (β : h.D.functor ≅ 𝟭 (modelFrob (Φ P) (B P) (divB P)).D)

include hobj hrep in
/-- Naturality of `ψ` read in `E`, along a morphism acting trivially on `L_A`. -/
lemma elem_psi_of_rep {C A : OrbitObj Γ} (f : C ⟶ A) (hf : OrbitHom.rep f ∈ A.H)
    (c : (B P).obj A) :
    elem (ModelAut.psi h β C ((B P).pb f c)) = elem (ModelAut.psi h β A c) := by
  rw [ModelAut.psi_natural, elem_pb, rep_map_apply p hrep f (elem_mem _),
    p_apply_of_mem p hobj hf (elem_mem _)]

/-- The value of `ψ_A` at `y ∈ L_A^×`, as an element of `E`. -/
def valA (A : OrbitObj Γ) (y : E) (hy : y ∈ Fix (P.obj A)) (hy0 : y ≠ 0) : E :=
  elem (ModelAut.psi h β A (mkB y hy hy0))

include hobj hrep in
/-- **The values of the `ψ_A` agree**: compare `A` and `A'` with `A ⊓ A'`. -/
lemma valA_eq (A A' : OrbitObj Γ) (y : E) (hy : y ∈ Fix (P.obj A)) (hy' : y ∈ Fix (P.obj A'))
    (hy0 : y ≠ 0) : valA h β A y hy hy0 = valA h β A' y hy' hy0 := by
  have key : ∀ (A A' : OrbitObj Γ) (hy : y ∈ Fix (P.obj A)),
      valA h β A y hy hy0 =
        elem (ModelAut.psi h β ⟨A.H ⊓ A'.H, A.isOpen.inter A'.isOpen⟩
          ((B P).pb (inclHom A A') (mkB y hy hy0))) :=
    fun A A' hy => (elem_psi_of_rep p hobj hrep h β _ (rep_inclHom_mem A A') _).symm
  rw [key A A' hy, key A' A hy']
  -- the two pull-backs are the same element of `B(A ⊓ A') = B(A' ⊓ A)`
  have hC : (⟨A.H ⊓ A'.H, A.isOpen.inter A'.isOpen⟩ : OrbitObj Γ) =
      ⟨A'.H ⊓ A.H, A'.isOpen.inter A.isOpen⟩ := by
    congr 1
    exact inf_comm _ _
  have hval : ∀ (C : OrbitObj Γ) (f : C ⟶ A) (hf : OrbitHom.rep f ∈ A.H),
      elem ((B P).pb f (mkB y hy hy0)) = y := fun C f hf => by
    rw [elem_pb, rep_map_apply p hrep f hy, p_apply_of_mem p hobj hf hy, elem_mkB]
  have hval' : ∀ (C : OrbitObj Γ) (f : C ⟶ A') (hf : OrbitHom.rep f ∈ A'.H),
      elem ((B P).pb f (mkB y hy' hy0)) = y := fun C f hf => by
    rw [elem_pb, rep_map_apply p hrep f hy', p_apply_of_mem p hobj hf hy', elem_mkB]
  set C₁ : OrbitObj Γ := ⟨A.H ⊓ A'.H, A.isOpen.inter A'.isOpen⟩
  set C₂ : OrbitObj Γ := ⟨A'.H ⊓ A.H, A'.isOpen.inter A.isOpen⟩
  have e1 := hval C₁ (inclHom A A') (rep_inclHom_mem A A')
  have e2 := hval' C₂ (inclHom A' A) (rep_inclHom_mem A' A)
  clear_value C₁ C₂
  subst hC
  rw [elem_injective (e1.trans e2.symm)]

/-! ### The global `ψ : E → E` -/

variable {p}

/-- The field `K₀ = L_{Γ/Γ}`. -/
abbrev K₀ : IntermediateField F E := Fix (P.obj OrbitObj.top)

/-- The object `Γ/p⁻¹(Gal(E/K))` for a finite extension `K` of `F`. -/
def objK (hpc : Continuous p) (K : IntermediateField F E) [FiniteDimensional F K] : OrbitObj Γ :=
  ⟨K.fixingSubgroup.comap p, (IntermediateField.fixingSubgroup_isOpen K).preimage hpc⟩

include hobj in
lemma fixingSubgroup_K₀ : (K₀ (P := P)).fixingSubgroup = p.range := by
  have hc : IsClosed ((P.obj OrbitObj.top).H : Set (GalG F E)) :=
    (P.obj OrbitObj.top).H.isClosed_of_isOpen (P.obj OrbitObj.top).isOpen
  rw [InfiniteGalois.fixingSubgroup_fixedField ⟨_, hc⟩]
  change (P.obj OrbitObj.top).H = _
  rw [hobj, ← MonoidHom.range_eq_map]

include hobj in
/-- `L_{objK K} = K` for `K₀ ⊆ K`. -/
lemma fix_objK (hpc : Continuous p) (K : IntermediateField F E) [FiniteDimensional F K]
    (hK : K₀ (P := P) ≤ K) : Fix (P.obj (objK hpc K)) = K := by
  change IntermediateField.fixedField (P.obj (objK hpc K)).H = K
  rw [hobj, objK]
  simp only
  rw [Subgroup.map_comap_eq, ← fixingSubgroup_K₀ hobj,
    inf_eq_right.2 (IntermediateField.fixingSubgroup_le hK),
    InfiniteGalois.fixedField_fixingSubgroup]

/-- The finite extension `K₀(y)`. -/
abbrev Ky (y : E) : IntermediateField F E := K₀ (P := P) ⊔ IntermediateField.adjoin F {y}

instance (y : E) : FiniteDimensional F (Ky (P := P) y) := by
  haveI : FiniteDimensional F (IntermediateField.adjoin F {y}) :=
    IntermediateField.adjoin.finiteDimensional (IsGalois.integral F y)
  exact IntermediateField.finiteDimensional_sup _ _

lemma mem_Ky (y : E) : y ∈ Ky (P := P) y :=
  le_sup_right (a := K₀ (P := P)) (IntermediateField.subset_adjoin F {y} (Set.mem_singleton y))

include hobj in
lemma mem_fix_objK_Ky (hpc : Continuous p) (y : E) :
    y ∈ Fix (P.obj (objK hpc (Ky (P := P) y))) := by
  rw [fix_objK hobj hpc _ le_sup_left]
  exact mem_Ky y

/-- **The global `ψ : E → E`**: `ψ(y) = ψ_A(y)` for any `A` with `y ∈ L_A` (`psiE_eq`). -/
def psiE (hobj : ∀ A, (P.obj A).H = A.H.map p) (hpc : Continuous p) (y : E) : E :=
  if hy0 : y = 0 then 0 else
    valA h β (objK hpc (Ky (P := P) y)) y (mem_fix_objK_Ky hobj hpc y) hy0

include hrep in
lemma psiE_eq (hpc : Continuous p) (A : OrbitObj Γ) (y : E) (hy : y ∈ Fix (P.obj A)) (hy0 : y ≠ 0) :
    psiE h β hobj hpc y = valA h β A y hy hy0 := by
  rw [psiE, dif_neg hy0]
  exact valA_eq p hobj hrep h β _ _ y _ hy hy0

lemma mem_fix_objK (hpc : Continuous p) {K : IntermediateField F E} [FiniteDimensional F K]
    (hK : K₀ (P := P) ≤ K) {y : E} (hy : y ∈ K) : y ∈ Fix (P.obj (objK hpc K)) := by
  rw [fix_objK hobj hpc K hK]
  exact hy

include hrep in
/-- `ψ` is multiplicative on `E^×`. -/
lemma psiE_mul (hpc : Continuous p) {y z : E} (hy : y ≠ 0) (hz : z ≠ 0) :
    psiE h β hobj hpc (y * z) = psiE h β hobj hpc y * psiE h β hobj hpc z := by
  set K := Ky (P := P) y ⊔ Ky (P := P) z
  have hK : K₀ (P := P) ≤ K := le_sup_left.trans le_sup_left
  have hyK : y ∈ Fix (P.obj (objK hpc K)) := mem_fix_objK hobj hpc hK (le_sup_left (b := Ky z)
    (mem_Ky y))
  have hzK : z ∈ Fix (P.obj (objK hpc K)) := mem_fix_objK hobj hpc hK (le_sup_right (a := Ky y)
    (mem_Ky z))
  have hyz : y * z ∈ Fix (P.obj (objK hpc K)) := mul_mem hyK hzK
  rw [psiE_eq h β hobj hrep hpc _ _ hyz (mul_ne_zero hy hz), psiE_eq h β hobj hrep hpc _ _ hyK hy,
    psiE_eq h β hobj hrep hpc _ _ hzK hz, valA, valA, valA]
  have e : mkB (P := P) (y * z) hyz (mul_ne_zero hy hz) = mkB y hyK hy + mkB z hzK hz :=
    elem_injective rfl
  rw [e, map_add, elem_add]

include hrep in
lemma psiE_ne_zero (hpc : Continuous p) {y : E} (hy : y ≠ 0) : psiE h β hobj hpc y ≠ 0 := by
  rw [psiE, dif_neg hy]
  exact elem_ne_zero _

include hrep in
/-- `ψ` is injective on `E^×`. -/
lemma psiE_injective (hpc : Continuous p) {y z : E} (hy : y ≠ 0) (hz : z ≠ 0)
    (e : psiE h β hobj hpc y = psiE h β hobj hpc z) : y = z := by
  set K := Ky (P := P) y ⊔ Ky (P := P) z
  have hK : K₀ (P := P) ≤ K := le_sup_left.trans le_sup_left
  have hyK : y ∈ Fix (P.obj (objK hpc K)) := mem_fix_objK hobj hpc hK (le_sup_left (b := Ky z)
    (mem_Ky y))
  have hzK : z ∈ Fix (P.obj (objK hpc K)) := mem_fix_objK hobj hpc hK (le_sup_right (a := Ky y)
    (mem_Ky z))
  rw [psiE_eq h β hobj hrep hpc _ _ hyK hy, psiE_eq h β hobj hrep hpc _ _ hzK hz, valA, valA] at e
  have := ModelAut.psi_injective h β _ (elem_injective e)
  simpa using congrArg elem this

include hrep in
/-- `ψ` preserves the finite extensions `K ⊇ K₀`. -/
lemma psiE_mem (hpc : Continuous p) (K : IntermediateField F E) [FiniteDimensional F K]
    (hK : K₀ (P := P) ≤ K) {y : E} (hyK : y ∈ K) (hy : y ≠ 0) : psiE h β hobj hpc y ∈ K := by
  have hy' := mem_fix_objK hobj hpc hK hyK
  rw [psiE_eq h β hobj hrep hpc _ _ hy' hy, valA, ← fix_objK hobj hpc K hK]
  exact elem_mem _

include hobj hrep in
/-- `P(f)` acts on `L_A` through `γ` if `rep f ∈ γ A`. -/
lemma rep_map_apply_of_coset {A' A : OrbitObj Γ} (f : A' ⟶ A) {γ : Γ}
    (hf : γ⁻¹ * OrbitHom.rep f ∈ A.H) {y : E} (hy : y ∈ Fix (P.obj A)) :
    OrbitHom.rep (P.map f) y = p γ y := by
  rw [rep_map_apply p hrep f hy, show OrbitHom.rep f = γ * (γ⁻¹ * OrbitHom.rep f) by group,
    map_mul, AlgEquiv.mul_apply, p_apply_of_mem p hobj hf hy]

include hrep in
/-- **`ψ` is `Gal(E/K₀)`-equivariant**: naturality along `Γ/γAγ⁻¹ → Γ/A`, `x ↦ xγ`. -/
lemma psiE_equiv (hpc : Continuous p) (σ : GalG F E) (hσ : σ ∈ (K₀ (P := P)).fixingSubgroup)
    {y : E} (hy : y ≠ 0) : psiE h β hobj hpc (σ y) = σ (psiE h β hobj hpc y) := by
  rw [fixingSubgroup_K₀ hobj] at hσ
  obtain ⟨γ, rfl⟩ := hσ
  set A := objK hpc (Ky (P := P) y)
  have hyA : y ∈ Fix (P.obj A) := mem_fix_objK_Ky hobj hpc y
  let A' : OrbitObj Γ := ⟨A.H.comap (MulAut.conj γ⁻¹).toMonoidHom, A.isOpen.preimage
    (by
      change Continuous fun x => γ⁻¹ * x * γ⁻¹⁻¹
      fun_prop)⟩
  let f : A' ⟶ A := OrbitHom.ofRightMul A' A γ fun a ha => by
    have : γ⁻¹ * a * γ⁻¹⁻¹ ∈ A.H := ha
    rwa [inv_inv] at this
  have hf : γ⁻¹ * OrbitHom.rep f ∈ A.H := by
    have h1 := OrbitHom.mk_rep f
    rw [show (QuotientGroup.mk 1 : Γ ⧸ A'.H) = QuotientGroup.mk 1 from rfl,
      OrbitHom.ofRightMul_mk, one_mul] at h1
    have h2 := QuotientGroup.eq.1 h1.symm
    exact h2
  have hσy : OrbitHom.rep (P.map f) y = p γ y := rep_map_apply_of_coset hobj hrep f hf hyA
  have hmem : p γ y ∈ Fix (P.obj A') := by
    rw [← hσy]
    exact elem_mem ((B P).pb f (mkB y hyA hy))
  have hσy0 : p γ y ≠ 0 := (map_ne_zero _).2 hy
  have e : (B P).pb f (mkB y hyA hy) = mkB (p γ y) hmem hσy0 := elem_injective (by
    rw [elem_pb, elem_mkB, elem_mkB, hσy])
  rw [psiE_eq h β hobj hrep hpc A' _ hmem hσy0, psiE_eq h β hobj hrep hpc A y hyA hy, valA, valA,
    ← e, ModelAut.psi_natural, elem_pb, rep_map_apply_of_coset hobj hrep f hf (elem_mem _)]

include hrep in
/-- **`ψ` maps integers of `K₀` to integers** (`ArithDiv.isIntegral_of_divG`). -/
lemma psiE_isIntegral (hpc : Continuous p) {y : E} (hyK : y ∈ K₀ (P := P)) (hy : y ≠ 0)
    (hint : IsIntegral ℤ y) : IsIntegral ℤ (psiE h β hobj hpc y) := by
  rw [psiE_eq h β hobj hrep hpc OrbitObj.top y hyK hy, valA]
  set c := mkB (P := P) y hyK hy
  have hc : IsIntegral ℤ ((Additive.toMul c : (Fix (P.obj OrbitObj.top))ˣ) :
      Fix (P.obj OrbitObj.top)) :=
    (isIntegral_algHom_iff ((Fix (P.obj OrbitObj.top)).val.restrictScalars ℤ)
      Subtype.val_injective).1 hint
  have hρ := ArithDiv.isIntegral_of_divG (K := Fix (P.obj OrbitObj.top))
    (ModelAut.rho h β OrbitObj.top)
    (fun D hD => (ModelAut.rhoEquiv_pos h β OrbitObj.top D).1 hD)
    (x := Additive.toMul c) (y := Additive.toMul (ModelAut.psi h β OrbitObj.top c))
    (ModelAut.divB_psi h β OrbitObj.top c).symm hc
  exact (isIntegral_algHom_iff ((Fix (P.obj OrbitObj.top)).val.restrictScalars ℤ)
      Subtype.val_injective).2 hρ

include hrep in
/-- **`ψ_A = id` for every `A`** (Kummer rigidity, `NFKummer.eq_self`). -/
theorem psi_eq_self (hpc : Continuous p) (A : OrbitObj Γ) (c : (B P).obj A) :
    ModelAut.psi h β A c = c := by
  have key : ∀ y : E, y ≠ 0 → psiE h β hobj hpc y = y := fun y hy =>
    NFKummer.eq_self (fun _ hz => psiE_ne_zero h β hobj hrep hpc hz)
      (fun _ _ hy hz => psiE_mul h β hobj hrep hpc hy hz)
      (fun _ _ hy hz => psiE_injective h β hobj hrep hpc hy hz) (K₀ (P := P))
      (fun K _ hK _ hyK hy => psiE_mem h β hobj hrep hpc K hK hyK hy)
      (fun σ hσ _ hy => psiE_equiv h β hobj hrep hpc σ hσ hy)
      (fun _ hyK hy hint => psiE_isIntegral h β hobj hrep hpc hyK hy hint) hy
  apply elem_injective
  have e := key (elem c) (elem_ne_zero c)
  rw [psiE_eq h β hobj hrep hpc A (elem c) (elem_mem c) (elem_ne_zero c), valA] at e
  have hc : mkB (P := P) (elem c) (elem_mem c) (elem_ne_zero c) = c := elem_injective rfl
  rwa [hc] at e

end GalModel

open GalModel in
/-- **IUT I, Corollary 5.3 (i), injectivity, for global model Frobenioids pulled back from
`B(Gal(E/F))⁰`**: every automorphism over the identity of the base is 2-isomorphic to the
identity (`FrobCat.AutRigid`). No named hypotheses; see the module docstring for the proof. -/
theorem galModel_autRigid (hpc : Continuous p) (hobj : ∀ A, (P.obj A).H = A.H.map p)
    (hrep : ∀ {A A' : OrbitObj Γ} (f : A ⟶ A'), (p (OrbitHom.rep f))⁻¹ * OrbitHom.rep (P.map f) ∈
      (P.obj A').H) :
    (modelFrob (Φ P) (B P) (divB P)).AutRigid := by
  intro h ⟨β⟩
  have hrat := ModelAut.fixesRat_of_psi h β (psi_eq_self h β hobj hrep hpc)
  have hdiv : ModelAut.FixesDiv h β := ModelAut.fixesDiv_iff.2 fun A x =>
    ArithDiv.eq_of_fixes_divG (K := Fix (P.obj A)) (ModelAut.rhoEquiv h β A)
      (ModelAut.rhoEquiv_pos h β A) (fun b => by
        have e := ModelAut.fixesDiv_divB hrat A b
        have hi : β.inv.app A ≫ β.hom.app A = 𝟙 _ := β.inv_hom_id_app A
        change (Φ P).pb (β.inv.app A) (h.phi A ((divB P).app A b)) = (divB P).app A b
        rw [e, ← GrpOn.pb_comp']
        erw [hi, GrpOn.pb_id']) x
  exact ModelAut.rel_refl_of_fixes hdiv hrat

namespace GalModel

/-- `rep (q_* f) ≡ q(rep f)` modulo the subgroup of the target (`OrbitObj.mapFunctor`). -/
lemma rep_map_mem {Δ G : Type} [Group Δ] [TopologicalSpace Δ] [Group G] [TopologicalSpace G]
    (q : Δ →* G) (hq : ∀ U : Subgroup Δ, IsOpen (U : Set Δ) → IsOpen (U.map q : Set G))
    {A A' : OrbitObj Δ} (f : A ⟶ A') :
    (q (OrbitHom.rep f))⁻¹ * OrbitHom.rep ((OrbitObj.mapFunctor q hq).map f) ∈ A'.H.map q := by
  have h1 := OrbitHom.mk_rep ((OrbitObj.mapFunctor q hq).map f)
  change _ = (OrbitHom.map q hq f).toFun (QuotientGroup.mk 1) at h1
  rw [OrbitHom.map_mk, one_mul] at h1
  exact QuotientGroup.eq.1 h1.symm

variable {P p}

/-- `hobj` for `q_* ⋙ P`. -/
lemma hobj_comp {Δ : Type} [Group Δ] [TopologicalSpace Δ] (q : Δ →* Γ)
    (hq : ∀ U : Subgroup Δ, IsOpen (U : Set Δ) → IsOpen (U.map q : Set Γ))
    (hobj : ∀ A, (P.obj A).H = A.H.map p) (A : OrbitObj Δ) :
    ((OrbitObj.mapFunctor q hq ⋙ P).obj A).H = A.H.map (p.comp q) := by
  change (P.obj (OrbitObj.map q hq A)).H = _
  rw [hobj]
  exact Subgroup.map_map _ _ _

/-- `hrep` for `q_* ⋙ P`. -/
lemma hrep_comp {Δ : Type} [Group Δ] [TopologicalSpace Δ] (q : Δ →* Γ)
    (hq : ∀ U : Subgroup Δ, IsOpen (U : Set Δ) → IsOpen (U.map q : Set Γ))
    (hobj : ∀ A, (P.obj A).H = A.H.map p)
    (hrep : ∀ {A A' : OrbitObj Γ} (f : A ⟶ A'), (p (OrbitHom.rep f))⁻¹ * OrbitHom.rep (P.map f) ∈
      (P.obj A').H)
    {A A' : OrbitObj Δ} (f : A ⟶ A') :
    ((p.comp q) (OrbitHom.rep f))⁻¹ * OrbitHom.rep ((OrbitObj.mapFunctor q hq ⋙ P).map f) ∈
      ((OrbitObj.mapFunctor q hq ⋙ P).obj A').H := by
  set g := (OrbitObj.mapFunctor q hq).map f
  obtain ⟨c, hc, hce⟩ := Subgroup.mem_map.1 (rep_map_mem q hq f)
  have h2 := hrep g
  have hpc : p (q c) ∈ (P.obj ((OrbitObj.mapFunctor q hq).obj A')).H := by
    rw [hobj]
    exact Subgroup.mem_map_of_mem p (Subgroup.mem_map_of_mem q hc)
  have e : ((p.comp q) (OrbitHom.rep f))⁻¹ * OrbitHom.rep (P.map g) =
      p (q c) * ((p (OrbitHom.rep g))⁻¹ * OrbitHom.rep (P.map g)) := by
    rw [hce, map_mul, map_inv, MonoidHom.comp_apply]
    group
  change _ * OrbitHom.rep (P.map g) ∈ (P.obj ((OrbitObj.mapFunctor q hq).obj A')).H
  rw [e]
  exact mul_mem hpc h2

end GalModel

end PrimeStrip

end Multiradial

end Iut
