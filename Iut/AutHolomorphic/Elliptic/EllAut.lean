/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.AutHolomorphic.Elliptic.EllNat

/-!
# Automorphisms of `E_Λ` and the involution `[-1]` (towards [AbsTopIII] Corollary 2.7 (a))

[AbsTopIII] Corollary 2.7 (a) produces, from the elliptically admissible input `X`, its
semi-elliptic core `H` and "the unique double cover `E → H`" by a once-punctured elliptic curve.
For `E` itself this double cover is the quotient by the elliptic involution `[-1]`. This file
builds `[-1]` and the quotient `E → E / [-1]` for an abstract Aut-holomorphic space `(E, A) ≅ E_Λ`
from `(E, A)` alone, and classifies the automorphisms of the model `E_Λ`.

* `isEllCusp_of_isIso`: an automorphism of any Aut-holomorphic space `(E, A)` is an elliptic
  cuspidalisation diagram `E = U → E` (trivial deck group);
* **`isIso_ellStr_iff`** (automorphisms of `E_Λ`): a homeomorphism `φ` of `E_Λ = T_Λ ∖ {0}` is
  an automorphism of the Aut-holomorphic space `E_Λ` if and only if it is induced by `z ↦ a z`
  or `z ↦ a z̄` (`a ≠ 0`). The "only if" direction is the classification of the diagrams
  (`exists_hom_rc_of_isEllCusp`: Corollary 2.3 (i) on `T_Λ`, lifting, removable singularities,
  Liouville); the "if" direction is `isMorphism_of_lift`. In particular every automorphism of
  `E_Λ` extends to a group automorphism of `T_Λ` and maps the lattice into itself
  (`rc_mem_lattice_of_isIso`);
* `negPunct L`, `isIso_negPunct`: the involution `[-1]` of the model;
* **`ellNeg A`** for `(E, A) ≅ E_Λ` (`Fact (IsEllModel A)`): `[-1]` on `E`, characterised
  model-implicitly as the inverse for the group law `recAdd A` of Corollary 2.7 (c)
  (`recAdd_ellNeg`, `eq_ellNeg_of_recAdd`, `ellPt_ellNeg`). It is an automorphism of `(E, A)`
  (`isIso_ellNeg`), an involution (`ellNeg_ellNeg`), its fixed points are the points `x` with
  `x + x = 0` (`ellNeg_eq_self_iff`), a finite set (`finite_fixedPoints_ellNeg`), and it is
  **natural**: every isomorphism `S : (E, A) ≅ (E', A')` intertwines `[-1]` (`ellNeg_natural`);
  in particular `[-1]` is central in the automorphism group of `(E, A)` (`ellNeg_comm`);
* **`EllH A = E / [-1]`** with the projection `toEllH A : E → EllH A` (continuous, surjective;
  `toEllH_eq_iff`: the fibres are the orbits `{x, -x}`), and the induced maps
  `ellHMap hS : EllH A → EllH A'` for isomorphisms `S` (`ellHMap_toEllH`, `ellHMap_refl`,
  `ellHMap_trans`).

**What remains of Corollary 2.7 (a)** (`TODO(MR10)`): the orbispace structure on `H` (the
`ℤ/2`-isotropy at the three non-trivial `2`-torsion points; there are no Aut-holomorphic
orbispaces in iut yet), the identification of `E → H` with the double cover given by "the unique
torsion-free index-2 subgroup" of the orbifold fundamental group of `H`, and the construction of
`H` from a general elliptically admissible `X` via [AbsTopIII] Corollary 2.4 (cores,
commensurators of Fuchsian groups).
-/

namespace Iut

namespace AutHol

namespace Ell

open Set Topology TopologicalSpace OnePoint Torus

/-! ### Automorphisms are elliptic cuspidalisation diagrams -/

section General

variable {E : Type*} [TopologicalSpace E] {A : AutHolStr E}

/-- A homeomorphism is a covering map. -/
theorem isCoveringMap_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) : IsCoveringMap φ := fun _ =>
  IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, mem_univ _,
    isOpen_univ, isOpen_univ.preimage φ.continuous,
    ((((Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ X)).trans φ).trans
      (Homeomorph.Set.univ Y).symm).trans (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩

/-- **An automorphism of `(E, A)` is an elliptic cuspidalisation diagram** `E = U → E` with
`U = E` and trivial deck group. -/
theorem isEllCusp_of_isIso {φ : E ≃ₜ E} (hφ : IsIso A A φ) :
    IsEllCusp A ⊤ (fun x : (⊤ : Opens E) => φ x) := by
  have hdeck : ∀ g ∈ deck (fun x : (⊤ : Opens E) => φ x), g = 1 := fun g hg =>
    Homeomorph.ext fun x => Subtype.ext (φ.injective (hg x))
  refine ⟨by simp, IsMorphism.restrict hφ ⊤, ?_, fun y => ?_, fun x y hxy => ?_,
    fun g hg h hh => by rw [hdeck g hg, hdeck h hh]⟩
  · exact isCoveringMap_homeomorph ((topHomeo E).trans φ)
  · refine (finite_singleton y).preimage fun x _ x' _ h => Subtype.ext (φ.injective h)
  · exact ⟨1, one_mem _, Subtype.ext (φ.injective hxy)⟩

end General

/-! ### Automorphisms of the model `E_Λ` -/

section Model

variable {L : PeriodPair}

local notation "σ" => onePointEquiv L

theorem rc_add (a : ℂ) (δ : Bool) (z w : ℂ) : rc a δ (z + w) = rc a δ z + rc a δ w := by
  cases δ <;> simp [rc, mul_add, map_add]

theorem rcDiffAt_rc (a : ℂ) (δ : Bool) (w : ℂ) : RCDiffAt δ (rc a δ) w := by
  cases δ
  · rw [rcDiffAt_false]
    exact (differentiableAt_const a).mul differentiableAt_id
  · rw [rcDiffAt_true]
    have : (rc a true ∘ starRingEnd ℂ) = fun z => a * z := by
      funext z
      simp [rc]
    rw [this]
    exact (differentiableAt_const a).mul differentiableAt_id

/-- `z ↦ a z` or `z ↦ a z̄` (`a ≠ 0`) as a homeomorphism of `ℂ`. -/
noncomputable def rcHomeo {a : ℂ} (ha : a ≠ 0) (δ : Bool) : ℂ ≃ₜ ℂ where
  toFun := rc a δ
  invFun := rc (if δ then (starRingEnd ℂ a)⁻¹ else a⁻¹) δ
  left_inv := rc_inv_left ha δ
  right_inv := rc_inv_right ha δ
  continuous_toFun := continuous_rc a δ
  continuous_invFun := continuous_rc _ δ

/-- A point of `ℂ` outside the lattice. -/
theorem exists_mk_ne_zero : ∃ w : ℂ, mk L w ≠ 0 := by
  obtain ⟨w, hw⟩ := (isConnected_compl_preimage (L := L) (countable_singleton 0)).nonempty
  exact ⟨w, hw⟩

/-- If `z ↦ mk (a z)` (or `mk (a z̄)`) is well defined away from the lattice, then `rc a δ` maps
the lattice into itself. -/
theorem rc_mem_lattice_of_eq {a : ℂ} {δ : Bool} {G : Torus L → Torus L}
    (hG : ∀ z, mk L z ≠ 0 → G (mk L z) = mk L (rc a δ z)) {l : ℂ} (hl : l ∈ L.lattice) :
    rc a δ l ∈ L.lattice := by
  obtain ⟨w, hw⟩ := exists_mk_ne_zero (L := L)
  have hwl : mk L (w + l) = mk L w := by rw [mk_add, (mk_eq_zero (L := L)).2 hl, add_zero]
  have h := hG (w + l) (by rwa [hwl])
  rw [hwl, hG w hw, mk_eq_mk, rc_add] at h
  have : rc a δ l = -(rc a δ w - (rc a δ w + rc a δ l)) := by ring
  rw [this]
  exact neg_mem h

/-- **"If" half of the classification**: a homeomorphism of `E_Λ` induced by `z ↦ a z` or
`z ↦ a z̄` (`a ≠ 0`) is an automorphism of the Aut-holomorphic space `E_Λ`. -/
theorem isIso_ellStr_of_rc {φ : punct L ≃ₜ punct L} {a : ℂ} (ha : a ≠ 0) (δ : Bool)
    (hφ : ∀ z (hz : mk L z ≠ 0), ((φ ⟨mk L z, hz⟩ : punct L) : Torus L) = mk L (rc a δ z)) :
    IsIso (ellStr L) (ellStr L) φ := by
  let G : Torus L ≃ₜ Torus L := ((σ).symm.trans φ.onePointCongr).trans σ
  have hGx : ∀ x : punct L, G x = φ x := fun x => by
    simp only [G, Homeomorph.trans_apply, onePointEquiv_symm_coe]
    rfl
  have hG0 : ∀ z, mk L z ≠ 0 → G (mk L z) = mk L (rc a δ z) := fun z hz =>
    (hGx ⟨mk L z, hz⟩).trans (hφ z hz)
  have hG : ∀ z, G (mk L z) = mk L (rc a δ (z)) := by
    intro z
    by_cases hz : mk L z = 0
    · have h0 : G 0 = 0 := by
        simp only [G, Homeomorph.trans_apply, onePointEquiv_symm_zero]
        rfl
      rw [hz, h0, eq_comm, mk_eq_zero]
      exact rc_mem_lattice_of_eq hG0 ((mk_eq_zero (L := L)).1 hz)
    · exact hG0 z hz
  have hmor : IsMorphism (torusStr L) (torusStr L) G :=
    isMorphism_of_lift (rcHomeo ha δ) δ (rcDiffAt_rc a δ) (rcDiffAt_rc _ δ) hG
  have h := (hmor.restrict (punct L)).codRestrict (punct L) fun x => by
    rw [hGx]
    exact (φ x).2
  have he : (fun x : punct L => (⟨G x, by rw [hGx]; exact (φ x).2⟩ : punct L)) = ⇑φ := by
    funext x
    exact Subtype.ext (hGx x)
  unfold IsIso
  rw [← he]
  exact h

/-- **"Only if" half of the classification**: every automorphism of the Aut-holomorphic space
`E_Λ` is induced by `z ↦ a z` or `z ↦ a z̄` (`a ≠ 0`). -/
theorem exists_rc_of_isIso_ellStr {φ : punct L ≃ₜ punct L}
    (hφ : IsIso (ellStr L) (ellStr L) φ) :
    ∃ a : ℂ, a ≠ 0 ∧ ∃ δ : Bool, ∀ z (hz : mk L z ≠ 0),
      ((φ ⟨mk L z, hz⟩ : punct L) : Torus L) = mk L (rc a δ z) := by
  obtain ⟨f, -, hq, -, a, ha, δ, hfa⟩ := exists_hom_rc_of_isEllCusp (isEllCusp_of_isIso hφ)
  exact ⟨a, ha, δ, fun z hz => (hq ⟨⟨mk L z, hz⟩, trivial⟩).trans (hfa z)⟩

/-- **The automorphisms of `E_Λ`**: a homeomorphism of `E_Λ = T_Λ ∖ {0}` is an automorphism of
the Aut-holomorphic space `E_Λ` if and only if it is induced by `z ↦ a z` or `z ↦ a z̄` for some
`a ≠ 0`. -/
theorem isIso_ellStr_iff (φ : punct L ≃ₜ punct L) :
    IsIso (ellStr L) (ellStr L) φ ↔ ∃ a : ℂ, a ≠ 0 ∧ ∃ δ : Bool, ∀ z (hz : mk L z ≠ 0),
      ((φ ⟨mk L z, hz⟩ : punct L) : Torus L) = mk L (rc a δ z) := by
  constructor
  · exact exists_rc_of_isIso_ellStr
  · rintro ⟨a, ha, δ, h⟩
    exact isIso_ellStr_of_rc ha δ h

open Classical in
/-- The coordinate map of an automorphism of `E_Λ` preserves the lattice. -/
theorem rc_mem_lattice_of_isIso {φ : punct L ≃ₜ punct L} {a : ℂ} {δ : Bool}
    (hφ : ∀ z (hz : mk L z ≠ 0), ((φ ⟨mk L z, hz⟩ : punct L) : Torus L) = mk L (rc a δ z))
    {l : ℂ} (hl : l ∈ L.lattice) : rc a δ l ∈ L.lattice :=
  rc_mem_lattice_of_eq (G := fun x => if h : x = 0 then 0 else ((φ ⟨x, h⟩ : punct L) : Torus L))
    (fun z hz => by simp only [hz, dite_false]; exact hφ z hz) hl

/-- **The involution `[-1]` of `E_Λ`.** -/
def negPunct (L : PeriodPair) : punct L ≃ₜ punct L where
  toFun x := ⟨-(x : Torus L), neg_ne_zero.2 x.2⟩
  invFun x := ⟨-(x : Torus L), neg_ne_zero.2 x.2⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)
  continuous_toFun := (continuous_subtype_val.neg).subtype_mk _
  continuous_invFun := (continuous_subtype_val.neg).subtype_mk _

theorem negPunct_coe (x : punct L) : ((negPunct L x : punct L) : Torus L) = -(x : Torus L) := rfl

/-- `[-1]` is an automorphism of the Aut-holomorphic space `E_Λ`. -/
theorem isIso_negPunct : IsIso (ellStr L) (ellStr L) (negPunct L) := by
  refine isIso_ellStr_of_rc (a := -1) (neg_ne_zero.2 one_ne_zero) false fun z hz => ?_
  rw [negPunct_coe, rc_false, neg_one_mul]
  rfl

end Model

/-! ### `[-1]` on an abstract `(E, A) ≅ E_Λ` -/

section Abstract

variable {E E' E'' : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace E'']
  {A : AutHolStr E} {A' : AutHolStr E'} {A'' : AutHolStr E''}
  [hA : Fact (IsEllModel A)] [hA' : Fact (IsEllModel A')] [hA'' : Fact (IsEllModel A'')]

/-- **The involution `[-1]` of `(E, A) ≅ E_Λ`**, the inverse for the group law of [AbsTopIII]
Corollary 2.7 (c) (`recAdd_ellNeg`, `eq_ellNeg_of_recAdd`); built through the chosen model, but
independent of it by `eq_ellNeg_of_recAdd`. -/
noncomputable def ellNeg (A : AutHolStr E) [Fact (IsEllModel A)] : E ≃ₜ E :=
  ((chosenIso A).trans (negPunct _)).trans (chosenIso A).symm

/-- `[-1]` is an automorphism of the Aut-holomorphic space `(E, A)`. -/
theorem isIso_ellNeg : IsIso A A (ellNeg A) :=
  (chosenIso_spec.trans isIso_negPunct).trans (IsIso.symm chosenIso_spec)

/-- `ellHomeo` of a model `ψ` as an additive map. -/
noncomputable def ellHom {L : PeriodPair} {ψ : E ≃ₜ punct L} (hψ : IsIso A (ellStr L) ψ) :
    EllSpace A →+ Torus L :=
  AddMonoidHom.mk' (ellHomeo hψ) (ellHomeo_add hψ)

/-- **`[-1]` is the negation of the group `OnePoint E`** of [AbsTopIII] Corollary 2.7 (c). -/
theorem ellPt_ellNeg (x : E) : ellPt A (ellNeg A x) = -ellPt A x := by
  apply (ellHomeo (chosenIso_spec (A := A))).injective
  change ellHomeo chosenIso_spec (ellPt A (ellNeg A x)) = ellHom chosenIso_spec (-ellPt A x)
  rw [map_neg]
  change _ = -ellHomeo chosenIso_spec (ellPt A x)
  rw [ellHomeo_ellPt, ellHomeo_ellPt]
  simp [ellNeg, negPunct_coe]

/-- **Model-implicit characterisation**: `x + [-1] x = 0` (the origin `∞`) for the law
`recAdd A` of [AbsTopIII] Corollary 2.7 (c). -/
theorem recAdd_ellNeg (x : E) :
    recAdd A (x : OnePoint E) (ellNeg A x : OnePoint E) = ∞ := by
  rw [← ellSpace_add, ← ellAddCommGroup_zero hA.out]
  change ellPt A x + ellPt A (ellNeg A x) = 0
  rw [ellPt_ellNeg, add_neg_cancel]

/-- **Uniqueness**: `[-1] x` is the only `y ∈ E` with `x + y = 0` for `recAdd A`, so `ellNeg A`
does not depend on the chosen model. -/
theorem eq_ellNeg_of_recAdd {x y : E} (h : recAdd A (x : OnePoint E) (y : OnePoint E) = ∞) :
    y = ellNeg A x := by
  have h' : ellPt A x + ellPt A y = 0 := by
    rw [ellSpace_add]
    exact h.trans (ellAddCommGroup_zero hA.out).symm
  have : ellPt A y = ellPt A (ellNeg A x) := by
    rw [ellPt_ellNeg]
    exact eq_neg_of_add_eq_zero_right h'
  exact OnePoint.coe_injective this

/-- `[-1]` is an involution. -/
theorem ellNeg_ellNeg (x : E) : ellNeg A (ellNeg A x) = x :=
  OnePoint.coe_injective (show ellPt A (ellNeg A (ellNeg A x)) = ellPt A x by
    rw [ellPt_ellNeg, ellPt_ellNeg, neg_neg])

/-- The fixed points of `[-1]` are the points with `x + x = 0`. -/
theorem ellNeg_eq_self_iff (x : E) :
    ellNeg A x = x ↔ recAdd A (x : OnePoint E) (x : OnePoint E) = ∞ := by
  constructor
  · intro h
    conv_lhs => arg 3; rw [← h]
    exact recAdd_ellNeg x
  · intro h
    exact (eq_ellNeg_of_recAdd h).symm

/-- **`[-1]` has finitely many fixed points** (the non-trivial `2`-torsion points). -/
theorem finite_fixedPoints_ellNeg : {x : E | ellNeg A x = x}.Finite := by
  set ψ := chosenIso A
  have hfin : ((mulN (chosenL A) 2) ⁻¹' {0}).Finite :=
    finite_fiber (isMorphism_mulN (L := chosenL A) two_pos).2 0
  refine (hfin.preimage ((Subtype.val_injective.comp ψ.injective).injOn)).subset fun x hx => ?_
  have hx' : ellPt A (ellNeg A x) = ellPt A x := by rw [hx]
  rw [ellPt_ellNeg, neg_eq_iff_add_eq_zero] at hx'
  have h2 := congrArg (ellHom (chosenIso_spec (A := A))) hx'
  rw [map_add, map_zero] at h2
  change ((ψ x : punct (chosenL A)) : Torus (chosenL A)) +
    ((ψ x : punct (chosenL A)) : Torus (chosenL A)) = 0 at h2
  change mulN (chosenL A) 2 ((ψ x : punct (chosenL A)) : Torus (chosenL A)) = 0
  simpa [mulN, two_nsmul] using h2

/-- **Naturality of `[-1]`**: every isomorphism `S : (E, A) ≅ (E', A')` intertwines the
involutions. -/
theorem ellNeg_natural {S : E ≃ₜ E'} (hS : IsIso A A' S) (x : E) :
    S (ellNeg A x) = ellNeg A' (S x) := by
  apply OnePoint.coe_injective
  change ellPt A' (S (ellNeg A x)) = ellPt A' (ellNeg A' (S x))
  rw [← ellMap_ellPt hS, ellPt_ellNeg, ellPt_ellNeg, ← ellMap_ellPt hS]
  exact map_neg (AddMonoidHom.mk' (ellMap hS) (ellMap_add hS)) _

/-- `[-1]` is central in the automorphism group of `(E, A)`. -/
theorem ellNeg_comm {S : E ≃ₜ E} (hS : IsIso A A S) (x : E) :
    S (ellNeg A x) = ellNeg A (S x) :=
  ellNeg_natural hS x

/-! ### The quotient `H = E / [-1]` -/

/-- The orbit relation of `[-1]`: `x ~ y` iff `y = x` or `y = -x`. -/
def negSetoid (A : AutHolStr E) [Fact (IsEllModel A)] : Setoid E where
  r x y := y = x ∨ y = ellNeg A x
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x y (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (ellNeg_ellNeg x).symm
      trans := by
        rintro x y z (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (ellNeg_ellNeg x) }

/-- **`H = E / [-1]`**, the quotient of `E` by the involution `[-1]` (the coarse space of the
semi-elliptic orbicurve of [AbsTopIII] Corollary 2.7 (a)). -/
def EllH (A : AutHolStr E) [Fact (IsEllModel A)] : Type _ := Quotient (negSetoid A)

instance : TopologicalSpace (EllH A) := inferInstanceAs (TopologicalSpace (Quotient _))

/-- **The double cover `E → H`.** -/
def toEllH (A : AutHolStr E) [Fact (IsEllModel A)] (x : E) : EllH A :=
  Quotient.mk (negSetoid A) x

theorem continuous_toEllH : Continuous (toEllH A) := continuous_quot_mk

theorem toEllH_surjective : Function.Surjective (toEllH A) := Quotient.mk_surjective

/-- The fibres of `E → H` are the orbits `{x, -x}`. -/
theorem toEllH_eq_iff {x y : E} : toEllH A x = toEllH A y ↔ y = x ∨ y = ellNeg A x :=
  Quotient.eq (r := negSetoid A)

theorem toEllH_ellNeg (x : E) : toEllH A (ellNeg A x) = toEllH A x :=
  toEllH_eq_iff.2 (Or.inr (ellNeg_ellNeg x).symm)

theorem preimage_toEllH (x : E) : toEllH A ⁻¹' {toEllH A x} = {x, ellNeg A x} := by
  ext y
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  rw [eq_comm, toEllH_eq_iff]

/-- **`E → H` is two-to-one** over every point that is not the image of a fixed point of `[-1]`.
-/
theorem ncard_preimage_toEllH {x : E} (hx : ellNeg A x ≠ x) :
    (toEllH A ⁻¹' {toEllH A x}).ncard = 2 := by
  rw [preimage_toEllH, ncard_pair (Ne.symm hx)]

/-- **Functoriality of `E → H`**: an isomorphism `S : (E, A) ≅ (E', A')` induces `H → H'`. -/
noncomputable def ellHMap {S : E ≃ₜ E'} (hS : IsIso A A' S) : EllH A → EllH A' :=
  Quotient.map S fun x y h => by
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (ellNeg_natural hS x)

theorem ellHMap_toEllH {S : E ≃ₜ E'} (hS : IsIso A A' S) (x : E) :
    ellHMap hS (toEllH A x) = toEllH A' (S x) := rfl

theorem ellHMap_refl (z : EllH A) : ellHMap (IsIso.refl A) z = z := by
  obtain ⟨x, rfl⟩ := toEllH_surjective z
  rfl

theorem ellHMap_trans {S : E ≃ₜ E'} {T : E' ≃ₜ E''} (hS : IsIso A A' S) (hT : IsIso A' A'' T)
    (z : EllH A) : ellHMap (hS.trans hT) z = ellHMap hT (ellHMap hS z) := by
  obtain ⟨x, rfl⟩ := toEllH_surjective z
  rfl

theorem continuous_ellHMap {S : E ≃ₜ E'} (hS : IsIso A A' S) : Continuous (ellHMap hS) :=
  Continuous.quotient_map' S.continuous _

end Abstract

end Ell

end AutHol

end Iut
