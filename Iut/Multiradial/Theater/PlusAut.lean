/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Positive automorphisms from `±`-labels of cusps, generic part (MR30 Phase I, WP-H2e)

IUT I, Definition 6.1 (iii) (`references/iut1.txt` l.9534–9590): for a `D`-prime-strip `†D` and
`v ∈ V`, "we define a `±`-label class of cusps of `†D_v` to be the set of cusps of `†D_v` that lie
over a single cusp [...] of `†D^±_v`; write `LabCusp^±(†D_v)` for the set of `±`-label classes of
cusps of `†D_v`". This set carries an `F_ℓ^±`-group structure, and "this `F_ℓ^±`-group structure
determines a natural surjection `Aut(†D_v) ↠ {±1}` — i.e., by considering the induced automorphism
of `LabCusp^±(†D_v)`. Write `Aut_+(†D_v) ⊆ Aut(†D_v)` for the index two subgroup of 'positive
automorphisms' [i.e., the kernel of the above surjection]".

This file is the group-theoretic part of that construction, for an **abstract** group `P` (the
fundamental group `π₁(†D_v)`), an abstract additive group `Q` (the `±`-label classes of cusps,
`LabCusp^±`), and a family of subgroups `dec : Pl → Subgroup P` indexed by a type `Pl` of
"cuspidal places", each lying over the label `cusp p ∈ Q` (the cuspidal decomposition groups;
by [AbsTopI] Lemma 4.5 the cusps are the conjugacy classes of these subgroups). Nothing here
depends on initial Θ-data; the instance at the genuine `Π_v` is in `Theater/LocalPmLabel.lean`.

## Definitions

* `IsConj A B`: `A` is a conjugate of `B`.
* `MapsBy cusp dec σ f`: the automorphism `σ` of `P` maps every `dec p` into the conjugacy class of
  some `dec p'` with `cusp p' = f (cusp p)`, i.e. `σ` acts on the labels through `f`.
* `IsAff cusp dec ε σ`: both `σ` and `σ⁻¹` act on the labels through maps `z ↦ ε • z + b`
  (`ε ∈ {±1} = ℤˣ`); `ε = 1` are the translations of `Q`.
* **`autPlus cusp dec : Subgroup (MulAut P)`** (`IsAff 1`): the automorphisms acting on the labels
  by translations. **`autPm cusp dec`**: those acting by some `z ↦ ±z + b`.
* **`sign`**: `autPm →* ℤˣ`, under the separation hypothesis `Sep` (conjugate decomposition groups
  lie over the same label, [AbsTopI] Lemma 4.5 (v)), surjectivity of `cusp` and `∃ z, 2 • z ≠ 0`
  (true for `Q ≅ F_ℓ`, `ℓ` odd). `ker_sign`: its kernel is `autPlus`.

## What is proved, and what is by definition

* `autPlus`, `autPm` are subgroups (`one_mem`, `mul_mem`, `inv_mem` are proved; they use no
  hypothesis: `σ⁻¹` is part of the definition, so separation is not needed for the group law).
* `conj_mem_autPlus`: inner automorphisms are positive, given that conjugates of decomposition
  groups are decomposition groups over the same label (`DecConj`).
* `mapsBy_unique`, `isAff_unique`: under `Sep`, the map of labels induced by `σ` is unique, so the
  sign of `σ ∈ autPm` is well defined; `sign` is a homomorphism with kernel `autPlus`.

**Deviation from IUT I.** IUT I asserts that every automorphism of `†D_v` acts on
`LabCusp^±(†D_v)` by `±1` (fixing the zero label). Here `autPm` is *defined* as the automorphisms
acting by `z ↦ ±z + b`; that every automorphism of `P` lies in `autPm` is **not** claimed. It needs
(1) that automorphisms of `P` permute the cuspidal decomposition groups ([AbsTopI] Lemma 4.5 (iv),
group-theoreticity of cusps) and (2) that the induced permutation is affine with linear part `±1`
(IUT I, Definition 6.1 (iii), via Definition 4.1 (ii) and Proposition 4.2). Translations (`b ≠ 0`)
are allowed because the repository's model of `Π_v` (`π₁` of `X̲_v` itself, see
`Theater/LocalPmLabel.lean`) has automorphisms translating the cusps; in IUT I positive
automorphisms fix every `±`-label class.
-/

namespace Iut.Multiradial.Theater

namespace PlusAut

variable {P : Type*} [Group P]

/-- `A` is a conjugate of `B`. -/
def IsConj (A B : Subgroup P) : Prop := ∃ g : P, A = B.map (MulAut.conj g).toMonoidHom

lemma map_one_aut (A : Subgroup P) : A.map (1 : MulAut P).toMonoidHom = A := by
  ext x
  simp [Subgroup.mem_map]

lemma IsConj.refl (A : Subgroup P) : IsConj A A :=
  ⟨1, by rw [map_one, map_one_aut]⟩

lemma map_conj_map_conj (A : Subgroup P) (g h : P) :
    (A.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      A.map (MulAut.conj (g * h)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

lemma IsConj.symm {A B : Subgroup P} (h : IsConj A B) : IsConj B A := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [map_conj_map_conj, inv_mul_cancel, map_one, map_one_aut]

lemma IsConj.trans {A B C : Subgroup P} (h : IsConj A B) (h' : IsConj B C) : IsConj A C := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨g', rfl⟩ := h'
  exact ⟨g * g', map_conj_map_conj C g g'⟩

/-- Automorphisms commute with conjugation: `σ ∘ conj g = conj (σ g) ∘ σ`. -/
lemma map_map_conj (σ : MulAut P) (A : Subgroup P) (g : P) :
    (A.map (MulAut.conj g).toMonoidHom).map σ.toMonoidHom =
      (A.map σ.toMonoidHom).map (MulAut.conj (σ g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [map_mul, map_inv]

/-- Automorphisms preserve conjugacy of subgroups. -/
lemma IsConj.map {A B : Subgroup P} (h : IsConj A B) (σ : MulAut P) :
    IsConj (A.map σ.toMonoidHom) (B.map σ.toMonoidHom) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨σ g, map_map_conj σ B g⟩

lemma map_mul_eq (σ τ : MulAut P) (A : Subgroup P) :
    A.map (τ * σ).toMonoidHom = (A.map σ.toMonoidHom).map τ.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

variable {Pl Q : Type*} [AddCommGroup Q] (cusp : Pl → Q) (dec : Pl → Subgroup P)

/-- **`σ` acts on the labels through `f`**: it maps every decomposition group `dec p` into the
conjugacy class of a decomposition group `dec p'` with `cusp p' = f (cusp p)`. -/
def MapsBy (σ : MulAut P) (f : Q → Q) : Prop :=
  ∀ p, ∃ p', cusp p' = f (cusp p) ∧ IsConj ((dec p).map σ.toMonoidHom) (dec p')

/-- **`σ` and `σ⁻¹` act on the labels by maps `z ↦ ε • z + b`.** -/
def IsAff (ε : ℤˣ) (σ : MulAut P) : Prop :=
  (∃ b, MapsBy cusp dec σ fun z => (ε : ℤ) • z + b) ∧
    ∃ b, MapsBy cusp dec σ⁻¹ fun z => (ε : ℤ) • z + b

variable {cusp dec}

omit [AddCommGroup Q] in
lemma mapsBy_one : MapsBy cusp dec 1 id :=
  fun p => ⟨p, rfl, by rw [map_one_aut]; exact IsConj.refl _⟩

omit [AddCommGroup Q] in
lemma MapsBy.mul {σ τ : MulAut P} {f f' : Q → Q} (h : MapsBy cusp dec σ f)
    (h' : MapsBy cusp dec τ f') : MapsBy cusp dec (τ * σ) (f' ∘ f) := by
  intro p
  obtain ⟨p', hp', hc⟩ := h p
  obtain ⟨p'', hp'', hc'⟩ := h' p'
  refine ⟨p'', by rw [hp'', hp']; rfl, ?_⟩
  rw [map_mul_eq]
  exact (hc.map τ).trans hc'

omit [AddCommGroup Q] in
lemma MapsBy.congr {σ : MulAut P} {f f' : Q → Q} (h : MapsBy cusp dec σ f) (e : f = f') :
    MapsBy cusp dec σ f' := e ▸ h

lemma isAff_one_one : IsAff cusp dec 1 1 :=
  ⟨⟨0, mapsBy_one.congr (funext fun z => by simp)⟩,
    ⟨0, by rw [inv_one]; exact mapsBy_one.congr (funext fun z => by simp)⟩⟩

lemma IsAff.mul {ε ε' : ℤˣ} {σ τ : MulAut P} (h : IsAff cusp dec ε σ)
    (h' : IsAff cusp dec ε' τ) : IsAff cusp dec (ε' * ε) (τ * σ) := by
  obtain ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  obtain ⟨⟨b', hb'⟩, ⟨c', hc'⟩⟩ := h'
  refine ⟨⟨(ε' : ℤ) • b + b', (hb.mul hb').congr (funext fun z => ?_)⟩,
    ⟨(ε : ℤ) • c' + c, ?_⟩⟩
  · simp only [Function.comp_apply, Units.val_mul, smul_add, mul_smul]
    abel
  · rw [mul_inv_rev]
    refine (hc'.mul hc).congr (funext fun z => ?_)
    simp only [Function.comp_apply, Units.val_mul, smul_add, mul_smul]
    rw [smul_comm (ε : ℤ) (ε' : ℤ) z]
    abel

lemma IsAff.inv {ε : ℤˣ} {σ : MulAut P} (h : IsAff cusp dec ε σ) : IsAff cusp dec ε σ⁻¹ :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

variable (cusp dec)

/-- **The positive automorphisms** `Aut_+` (IUT I, Definition 6.1 (iii), in the form described in
the module docstring): the automorphisms of `P` acting on the `±`-labels of cusps by translations.
A subgroup; no hypothesis is needed for the group law. -/
def autPlus : Subgroup (MulAut P) where
  carrier := {σ | IsAff cusp dec 1 σ}
  one_mem' := isAff_one_one
  mul_mem' {σ τ} hσ hτ := by
    have := hτ.mul hσ
    rwa [mul_one] at this
  inv_mem' h := h.inv

/-- **The `±`-automorphisms** `Aut_±`: the automorphisms acting on the labels by `z ↦ ±z + b`. -/
def autPm : Subgroup (MulAut P) where
  carrier := {σ | ∃ ε, IsAff cusp dec ε σ}
  one_mem' := ⟨1, isAff_one_one⟩
  mul_mem' {_ _} := fun ⟨ε, hσ⟩ ⟨ε', hτ⟩ => ⟨ε * ε', hτ.mul hσ⟩
  inv_mem' := fun ⟨ε, h⟩ => ⟨ε, h.inv⟩

lemma mem_autPlus {σ : MulAut P} : σ ∈ autPlus cusp dec ↔ IsAff cusp dec 1 σ := Iff.rfl

lemma mem_autPm {σ : MulAut P} : σ ∈ autPm cusp dec ↔ ∃ ε, IsAff cusp dec ε σ := Iff.rfl

lemma autPlus_le_autPm : autPlus cusp dec ≤ autPm cusp dec := fun _ h => ⟨1, h⟩

/-! ### Inner automorphisms -/

/-- **Conjugates of decomposition groups are decomposition groups over the same label** (true for
the Galois model of `π₁`: the decomposition group of `ρ(W)` is the conjugate of that of `W`, and
`ρ(W)` lies over the same cusp). -/
def DecConj : Prop :=
  ∀ (p : Pl) (g : P), ∃ p', cusp p' = cusp p ∧ (dec p).map (MulAut.conj g).toMonoidHom = dec p'

variable {cusp dec}

omit [AddCommGroup Q] in
lemma mapsBy_conj (h : DecConj cusp dec) (g : P) : MapsBy cusp dec (MulAut.conj g) id := by
  intro p
  obtain ⟨p', hp', e⟩ := h p g
  exact ⟨p', hp', by rw [e]; exact IsConj.refl _⟩

/-- **Inner automorphisms are positive** (given `DecConj`). -/
theorem conj_mem_autPlus (h : DecConj cusp dec) (g : P) : MulAut.conj g ∈ autPlus cusp dec :=
  ⟨⟨0, (mapsBy_conj h g).congr (funext fun z => by simp)⟩,
    ⟨0, by rw [← map_inv]; exact (mapsBy_conj h g⁻¹).congr (funext fun z => by simp)⟩⟩

/-! ### Separation and the sign -/

variable (cusp dec)

/-- **Separation of labels by decomposition groups** ([AbsTopI] Lemma 4.5 (v)): conjugate
decomposition groups lie over the same label. -/
def Sep : Prop := ∀ p p', IsConj (dec p) (dec p') → cusp p = cusp p'

variable {cusp dec}

omit [AddCommGroup Q] in
/-- **The induced map on labels is unique** (given `Sep` and that every label is the label of a
place). -/
theorem mapsBy_unique (hs : Sep cusp dec) (hc : Function.Surjective cusp) {σ : MulAut P}
    {f f' : Q → Q} (h : MapsBy cusp dec σ f) (h' : MapsBy cusp dec σ f') : f = f' := by
  funext z
  obtain ⟨p, rfl⟩ := hc z
  obtain ⟨p', hp', e⟩ := h p
  obtain ⟨p'', hp'', e'⟩ := h' p
  rw [← hp', ← hp'']
  exact hs p' p'' (e.symm.trans e')

/-- **The sign is unique** (given `Sep`, surjectivity of `cusp`, and an element `z` with
`2 • z ≠ 0`). -/
theorem isAff_unique (hs : Sep cusp dec) (hc : Function.Surjective cusp)
    (h2 : ∃ z : Q, (2 : ℤ) • z ≠ 0) {ε ε' : ℤˣ} {σ : MulAut P} (h : IsAff cusp dec ε σ)
    (h' : IsAff cusp dec ε' σ) : ε = ε' := by
  obtain ⟨⟨b, hb⟩, -⟩ := h
  obtain ⟨⟨b', hb'⟩, -⟩ := h'
  have e := mapsBy_unique hs hc hb hb'
  have e0 := congrFun e 0
  simp only [smul_zero, zero_add] at e0
  subst e0
  obtain ⟨z, hz⟩ := h2
  have ez := congrFun e z
  simp only [add_left_inj] at ez
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or ε' with rfl | rfl
  · rfl
  · exfalso
    apply hz
    simp only [Units.val_one, one_smul, Units.val_neg, neg_smul] at ez
    rw [two_smul]
    nth_rw 1 [ez]
    exact neg_add_cancel z
  · exfalso
    apply hz
    simp only [Units.val_one, one_smul, Units.val_neg, neg_smul] at ez
    rw [two_smul]
    nth_rw 1 [← ez]
    exact neg_add_cancel z
  · rfl

/-- The sign chosen for `σ ∈ Aut_±`. -/
noncomputable def signOf (σ : autPm cusp dec) : ℤˣ := Classical.choose σ.2

lemma isAff_signOf (σ : autPm cusp dec) : IsAff cusp dec (signOf σ) (σ : MulAut P) :=
  Classical.choose_spec σ.2

/-- **The sign `Aut_±(†D_v) → {±1}`** (IUT I, Definition 6.1 (iii)): the linear part `±1` of the
action on the `±`-labels; well defined by `isAff_unique`. -/
noncomputable def sign (hs : Sep cusp dec) (hc : Function.Surjective cusp)
    (h2 : ∃ z : Q, (2 : ℤ) • z ≠ 0) : autPm cusp dec →* ℤˣ where
  toFun σ := signOf σ
  map_one' := isAff_unique hs hc h2 (isAff_signOf 1) isAff_one_one
  map_mul' σ τ := by
    refine isAff_unique hs hc h2 (isAff_signOf (σ * τ)) ?_
    exact (isAff_signOf τ).mul (isAff_signOf σ)

lemma sign_eq (hs : Sep cusp dec) (hc : Function.Surjective cusp)
    (h2 : ∃ z : Q, (2 : ℤ) • z ≠ 0) {σ : autPm cusp dec} {ε : ℤˣ}
    (h : IsAff cusp dec ε (σ : MulAut P)) : sign hs hc h2 σ = ε :=
  isAff_unique hs hc h2 (isAff_signOf σ) h

/-- **`Aut_+` is the kernel of the sign** (IUT I, Definition 6.1 (iii): "the kernel of the above
surjection"). -/
theorem ker_sign (hs : Sep cusp dec) (hc : Function.Surjective cusp)
    (h2 : ∃ z : Q, (2 : ℤ) • z ≠ 0) :
    (sign hs hc h2).ker = (autPlus cusp dec).subgroupOf (autPm cusp dec) := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_autPlus]
  constructor
  · intro h
    have e : signOf σ = 1 := h
    have := isAff_signOf σ
    rwa [e] at this
  · intro h
    exact sign_eq hs hc h2 h

/-! ### Pulling back decomposition groups along a homomorphism

At `V^bad` the repository's `Π_v` is the tempered fundamental group, and its decomposition groups
are taken to be the preimages of the cuspidal decomposition groups of the profinite `π₁(X̲_v)`
under the comparison `Π_v^tp → π₁(X̲_v)`; at `V^good` the comparison is an isomorphism. -/

section Comap

variable {P' : Type*} [Group P'] (f : P' →* P)

/-- Conjugation commutes with preimages: `f⁻¹(A)^g = f⁻¹(A^{f(g)})`. -/
lemma comap_map_conj (A : Subgroup P) (g : P') :
    (A.comap f).map (MulAut.conj g).toMonoidHom =
      (A.map (MulAut.conj (f g)).toMonoidHom).comap f := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨f y, hy, by simp [map_mul, map_inv]⟩
  · rintro ⟨y, hy, hxy⟩
    refine ⟨g⁻¹ * x * g, ?_, by group⟩
    rw [map_mul, map_mul, map_inv, ← hxy]
    simpa [mul_assoc] using hy

/-- Images of preimages along a surjection. -/
lemma map_comap_conj_of_surjective (hf : Function.Surjective f) (A : Subgroup P) (g : P') :
    ((A.comap f).map (MulAut.conj g).toMonoidHom).map f =
      A.map (MulAut.conj (f g)).toMonoidHom := by
  rw [comap_map_conj, Subgroup.map_comap_eq_self_of_surjective hf]

omit [AddCommGroup Q] in
/-- **`DecConj` pulls back** along any homomorphism. -/
theorem DecConj.comap (h : DecConj cusp dec) : DecConj cusp fun p => (dec p).comap f := by
  intro p g
  obtain ⟨p', hp', e⟩ := h p (f g)
  exact ⟨p', hp', by rw [comap_map_conj, e]⟩

omit [AddCommGroup Q] in
/-- **`Sep` pulls back along a surjection.** -/
theorem Sep.comap_of_surjective (h : Sep cusp dec) (hf : Function.Surjective f) :
    Sep cusp fun p => (dec p).comap f := by
  rintro p p' ⟨g, e⟩
  apply h
  refine ⟨f g, ?_⟩
  have e' := congrArg (Subgroup.map f) e
  simp only at e'
  rwa [Subgroup.map_comap_eq_self_of_surjective hf, map_comap_conj_of_surjective f hf] at e'

omit [AddCommGroup Q] in
/-- **`Sep` pulls back along a homomorphism with dense image**, if every decomposition group is
the closure of its intersection with the image (`hdense`) and is closed. This is the form used at
`V^bad` (tempered `Π_v → π₁(X̲_v)`); **the hypothesis `hdense` is not proved there.** -/
theorem Sep.comap_of_dense [TopologicalSpace P] [IsTopologicalGroup P] (h : Sep cusp dec)
    (hdense : ∀ p, closure ((dec p).comap f |>.map f : Set P) = dec p) :
    Sep cusp fun p => (dec p).comap f := by
  rintro p p' ⟨g, e⟩
  apply h
  refine ⟨f g, ?_⟩
  have e' := congrArg (fun A : Subgroup P' => closure (A.map f : Set P)) e
  simp only at e'
  have hc : ((((dec p').map (MulAut.conj (f g)).toMonoidHom).comap f).map f : Set P) =
      (MulAut.conj (f g)) '' (((dec p').comap f).map f : Set P) := by
    ext x
    simp only [Subgroup.coe_map, Subgroup.coe_comap, Set.mem_image, Set.mem_preimage,
      SetLike.mem_coe, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, ⟨z, hz, hzy⟩, rfl⟩
      refine ⟨f (g⁻¹ * y * g), ⟨g⁻¹ * y * g, ?_, rfl⟩, ?_⟩
      · rw [map_mul, map_mul, map_inv, ← hzy]
        simpa [mul_assoc] using hz
      · simp [map_mul, map_inv, mul_assoc]
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨g * z * g⁻¹, ⟨f z, hz, by simp [map_mul, map_inv]⟩, by simp [map_mul, map_inv]⟩
  have hhomeo : Topology.IsClosedEmbedding (MulAut.conj (f g)) :=
    (Homeomorph.mulLeft (f g) |>.trans (Homeomorph.mulRight (f g)⁻¹)).isClosedEmbedding
  rw [hdense p, comap_map_conj, hc, hhomeo.closure_image_eq, hdense p'] at e'
  apply SetLike.coe_injective
  rw [e']
  ext x
  simp [MulAut.conj_apply]

end Comap

end PlusAut

end Iut.Multiradial.Theater
