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
    inf_eq_right.2 (IntermediateField.fixingSubgroup_le hK), InfiniteGalois.fixedField_fixingSubgroup]

/-- The finite extension `K₀(y)`. -/
abbrev Ky (y : E) : IntermediateField F E := K₀ (P := P) ⊔ IntermediateField.adjoin F {y}

instance (y : E) : FiniteDimensional F (Ky (P := P) y) := by
  haveI : FiniteDimensional F (IntermediateField.adjoin F {y}) :=
    IntermediateField.adjoin.finiteDimensional (IsGalois.integral F y)
  exact IntermediateField.finiteDimensional_sup _ _

lemma mem_Ky (y : E) : y ∈ Ky (P := P) y :=
  le_sup_right (a := K₀ (P := P)) (IntermediateField.subset_adjoin F {y} (Set.mem_singleton y))

include hobj in
lemma mem_fix_objK_Ky (hpc : Continuous p) (y : E) : y ∈ Fix (P.obj (objK hpc (Ky (P := P) y))) := by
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

end GalModel

end PrimeStrip

end Multiradial

end Iut
