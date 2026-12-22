/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.IsoClass
import Iut.Multiradial.Theater.OuterHom

/-!
# Group-theoretic data of `B(G)⁰`, read on an abstract category equivalent to it (MR30 WP-A1)

IUT I, Remark 3.2.1 (i), and IUT III, Proposition 1.2 (ix), Remark 1.2.1: a datum that is
constructed "group-theoretically" from a topological group `G` (functorially in isomorphisms of
topological groups) can be constructed "category-theoretically" from any category `X` that is
equivalent to `B(G)⁰`. This is how IUT applies the algorithms of [AbsTopIII] (e.g. the
mono-analytic log-shell `𝓘(G)` of Proposition 5.8) to the constituents `†D^⊢_v` of an abstract
`D^⊢`-prime-strip, which are only categories equivalent to `D^⊢_v = B(G_v)⁰`.

## Construction

Let `A` be an action of the group of automorphisms of the topological group `G` on a type `S`
(`AutAction G S`, functorial: `act_refl`, `act_trans`). For a category `X` we form the
contracted product

`Shell A X = {(e, x) | e : X ≌ B(G)⁰, x ∈ S} / ∼`,

`(e, x) ∼ (e', x')` iff `e' ≅ e ⋙ σ_*` for an automorphism `σ` of `G` (`σ_* = isoFunctor σ`)
and `x' = σ · x` (`Shell.Rel`; an equivalence relation, `Shell.setoid`). An element of `Shell A X`
is "the datum `x`, read through the identification `e` of `X` with `B(G)⁰`"; changing the
identification by `σ` changes the datum by `σ`. No choice is made.

* **Functoriality** (`Shell.map`): a class `c : CatIsom X Y` of equivalences (an isomorphism in the
  sense of IUT I, §0) induces `Shell A X → Shell A Y`, `[(e, x)] ↦ [(f⁻¹ ⋙ e, x)]` for any
  representative `f` of `c` (`Shell.mapEquiv`, independent of `f`: `Shell.mapEquiv_congr`), with
  `Shell.map_refl`, `Shell.map_trans`.
* **The model** (`Shell.ofModel : S → Shell A (B(G)⁰)`, `x ↦ [(id, x)]`) is a bijection
  (`Shell.modelEquiv`) as soon as
  * every self-equivalence of `B(G)⁰` is isomorphic to `σ_*` for an automorphism `σ`
    (`OrbitEquivRecon G G`: [Mzk2], Proposition 3.2 for profinite `G`, proved in
    `Theater/OuterHom.lean`, `orbitEquivRecon_of_profinite`), for surjectivity;
  * `σ_* ≅ id` forces `σ` to be inner (`conj_of_isoFunctor_iso`, `G` Hausdorff with a basis of
    open normal subgroups, complete for them) and inner automorphisms act trivially on `S`
    (`AutAction.InnerTrivial`), for injectivity.

  Then `Shell A X` is the "outer" reading of `S`: it depends on `X` only through the class of
  its identifications with `B(G)⁰`, i.e. through `Out(G)`.
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open CategoryTheory Iut.Frobenioid Iut.Multiradial.Theater Iut.Multiradial.PrimeStrip

/-! ### Functorial actions of `Aut(G)` -/

/-- **A functorial action of the automorphisms of the topological group `G` on `S`** (the
functoriality "relative to isomorphisms of topological groups" of the group-theoretic algorithms
of [AbsTopIII]). -/
structure AutAction (G : Type) [Group G] [TopologicalSpace G] (S : Type) where
  /-- The action of `σ : G ≃ₜ* G`. -/
  act : (G ≃ₜ* G) → S → S
  act_refl : ∀ x, act (ContinuousMulEquiv.refl G) x = x
  act_trans : ∀ σ τ x, act (σ.trans τ) x = act τ (act σ x)

namespace AutAction

variable {G : Type} [Group G] [TopologicalSpace G] {S : Type} (A : AutAction G S)

theorem act_symm_act (σ : G ≃ₜ* G) (x : S) : A.act σ.symm (A.act σ x) = x := by
  rw [← A.act_trans]
  have : σ.trans σ.symm = ContinuousMulEquiv.refl G := by ext; simp
  rw [this, A.act_refl]

theorem act_act_symm (σ : G ≃ₜ* G) (x : S) : A.act σ (A.act σ.symm x) = x := by
  rw [← A.act_trans]
  have : σ.symm.trans σ = ContinuousMulEquiv.refl G := by ext; simp
  rw [this, A.act_refl]

/-- **Inner automorphisms act trivially** (so the action factors through `Out(G)`). -/
def InnerTrivial : Prop :=
  ∀ (σ : G ≃ₜ* G) (γ : G), (∀ g, σ g = γ * g * γ⁻¹) → ∀ x, A.act σ x = x

end AutAction

/-! ### The contracted product -/

namespace Shell

variable {G : Type} [Group G] [TopologicalSpace G] {S : Type} (A : AutAction G S)
  (X : Type) [Category.{0} X]

/-- **The relation of the contracted product**: `(e, x) ∼ (e', x')` iff `e' ≅ e ⋙ σ_*` and
`x' = σ · x` for an automorphism `σ` of `G`. -/
def Rel (a b : (X ≌ OrbitObj G) × S) : Prop :=
  ∃ σ : G ≃ₜ* G, Nonempty (b.1.functor ≅ a.1.functor ⋙ OrbitObj.isoFunctor σ) ∧
    b.2 = A.act σ a.2

variable {A X}

/-- `e ≅ e ⋙ id_*`. -/
def isoReflRight {C : Type} [Category.{0} C] (F : C ⥤ OrbitObj G) :
    F ≅ F ⋙ OrbitObj.isoFunctor (ContinuousMulEquiv.refl G) :=
  (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F isoFunctorRefl.symm

theorem rel_of_iso {a b : (X ≌ OrbitObj G) × S} (h : b.1.functor ≅ a.1.functor)
    (hx : b.2 = a.2) : Rel A X a b :=
  ⟨ContinuousMulEquiv.refl G, ⟨h ≪≫ isoReflRight a.1.functor⟩, by rw [hx, A.act_refl]⟩

theorem rel_refl (a : (X ≌ OrbitObj G) × S) : Rel A X a a :=
  rel_of_iso (Iso.refl _) rfl

theorem rel_symm {a b : (X ≌ OrbitObj G) × S} (h : Rel A X a b) : Rel A X b a := by
  obtain ⟨σ, ⟨i⟩, hx⟩ := h
  refine ⟨σ.symm, ⟨?_⟩, ?_⟩
  · exact (Functor.rightUnitor a.1.functor).symm ≪≫
      Functor.isoWhiskerLeft a.1.functor (isoFunctorSymmComp σ).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i.symm _
  · rw [hx, A.act_symm_act]

theorem rel_trans {a b c : (X ≌ OrbitObj G) × S} (h : Rel A X a b) (h' : Rel A X b c) :
    Rel A X a c := by
  obtain ⟨σ, ⟨i⟩, hx⟩ := h
  obtain ⟨τ, ⟨j⟩, hy⟩ := h'
  refine ⟨σ.trans τ, ⟨?_⟩, ?_⟩
  · exact j ≪≫ Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft a.1.functor (isoFunctorTrans σ τ).symm
  · rw [hy, hx, A.act_trans]

variable (A X)

/-- The setoid of the contracted product. -/
def setoid : Setoid ((X ≌ OrbitObj G) × S) :=
  ⟨Rel A X, ⟨rel_refl, rel_symm, rel_trans⟩⟩

end Shell

/-- **The datum `S` read on the category `X`** (the contracted product of the identifications
`X ≌ B(G)⁰` with `S` over `Aut(G)`). -/
def Shell {G : Type} [Group G] [TopologicalSpace G] {S : Type} (A : AutAction G S)
    (X : Type) [Category.{0} X] : Type :=
  Quotient (Shell.setoid A X)

namespace Shell

variable {G : Type} [Group G] [TopologicalSpace G] {S : Type} {A : AutAction G S}
  {X Y Z : Type} [Category.{0} X] [Category.{0} Y] [Category.{0} Z]

/-- The class of `(e, x)`. -/
def mk (e : X ≌ OrbitObj G) (x : S) : Shell A X := Quotient.mk (Shell.setoid A X) (e, x)

theorem mk_eq_mk {e e' : X ≌ OrbitObj G} {x x' : S} :
    (mk e x : Shell A X) = mk e' x' ↔ Rel A X (e, x) (e', x') :=
  Quotient.eq (r := Shell.setoid A X)

theorem mk_eq_mk_of_rel {e e' : X ≌ OrbitObj G} {x x' : S} (h : Rel A X (e, x) (e', x')) :
    (mk e x : Shell A X) = mk e' x' :=
  mk_eq_mk.2 h

theorem mk_surjective (s : Shell A X) : ∃ e x, s = mk e x := by
  obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.mk_surjective s
  exact ⟨e, x, rfl⟩

/-- **Changing the identification by `σ` changes the datum by `σ`.** -/
theorem mk_trans_isoFunctor (e : X ≌ OrbitObj G) (σ : G ≃ₜ* G) (x : S) :
    (mk (e.trans (OrbitObj.equivOfIso σ)) (A.act σ x) : Shell A X) = mk e x :=
  mk_eq_mk_of_rel (rel_symm (a := (e, x)) (b := (e.trans (OrbitObj.equivOfIso σ), A.act σ x))
    ⟨σ, ⟨Iso.refl _⟩, rfl⟩)

/-! ### Transport along equivalences and their classes -/

/-- Transport along an equivalence `f : X ≌ Y`: `[(e, x)] ↦ [(f⁻¹ ⋙ e, x)]`. -/
def mapEquiv (f : X ≌ Y) : Shell A X → Shell A Y :=
  Quotient.map (sa := Shell.setoid A X) (sb := Shell.setoid A Y)
    (fun a => (f.symm.trans a.1, a.2)) fun _ _ ⟨σ, ⟨i⟩, hx⟩ =>
      ⟨σ, ⟨Functor.isoWhiskerLeft f.inverse i ≪≫ (Functor.associator _ _ _).symm⟩, hx⟩

@[simp] theorem mapEquiv_mk (f : X ≌ Y) (e : X ≌ OrbitObj G) (x : S) :
    mapEquiv f (mk e x : Shell A X) = mk (f.symm.trans e) x := rfl

/-- **The transport depends only on the class of the equivalence** (isomorphisms in the sense
of IUT I, §0). -/
theorem mapEquiv_congr {f f' : X ≌ Y} (h : Nonempty (f.functor ≅ f'.functor)) :
    (mapEquiv f : Shell A X → Shell A Y) = mapEquiv f' := by
  obtain ⟨i⟩ := h
  funext s
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rw [mapEquiv_mk, mapEquiv_mk]
  exact mk_eq_mk_of_rel (rel_of_iso
    (Functor.isoWhiskerRight (Iso.isoInverseOfIsoFunctor i).symm e.functor) rfl)

/-- **Transport along a class of equivalences** `c : CatIsom X Y` (an isomorphism `X ⥲ Y` in the
sense of IUT I, §0). -/
def map (c : CatIsom X Y) : Shell A X → Shell A Y :=
  Quotient.lift (s := equivSetoid X Y) (fun f => mapEquiv f) (fun _ _ h => mapEquiv_congr h) c

@[simp] theorem map_mk (f : X ≌ Y) : (map (CatIsom.mk f) : Shell A X → Shell A Y) = mapEquiv f :=
  rfl

theorem map_refl_apply (s : Shell A X) : map (CatIsom.refl X) s = s := by
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  change mapEquiv CategoryTheory.Equivalence.refl (mk e x) = mk e x
  rw [mapEquiv_mk]
  exact mk_eq_mk_of_rel (rel_of_iso (Functor.leftUnitor e.functor).symm rfl)

theorem map_trans_apply (c : CatIsom X Y) (d : CatIsom Y Z) (s : Shell A X) :
    map (c.trans d) s = map d (map c s) := by
  obtain ⟨f, rfl⟩ := CatIsom.mk_surjective c
  obtain ⟨g, rfl⟩ := CatIsom.mk_surjective d
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rw [CatIsom.trans_mk, map_mk, map_mk, map_mk, mapEquiv_mk, mapEquiv_mk, mapEquiv_mk]
  exact mk_eq_mk_of_rel (rel_of_iso (Functor.associator _ _ _).symm rfl)

theorem map_symm_map (c : CatIsom X Y) (s : Shell A X) : map c.symm (map c s) = s := by
  obtain ⟨f, rfl⟩ := CatIsom.mk_surjective c
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rw [CatIsom.symm_mk, map_mk, map_mk, mapEquiv_mk, mapEquiv_mk]
  exact mk_eq_mk_of_rel (rel_of_iso ((Functor.leftUnitor e.functor).symm ≪≫
    Functor.isoWhiskerRight f.unitIso e.functor ≪≫ Functor.associator _ _ _) rfl)

theorem map_map_symm (c : CatIsom X Y) (s : Shell A Y) : map c (map c.symm s) = s := by
  obtain ⟨f, rfl⟩ := CatIsom.mk_surjective c
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rw [CatIsom.symm_mk, map_mk, map_mk, mapEquiv_mk, mapEquiv_mk]
  exact mk_eq_mk_of_rel (rel_of_iso ((Functor.leftUnitor e.functor).symm ≪≫
    Functor.isoWhiskerRight f.counitIso.symm e.functor ≪≫ Functor.associator _ _ _) rfl)

/-- `Shell.map c` as an equivalence of types. -/
def mapEquivOfClass (c : CatIsom X Y) : Shell A X ≃ Shell A Y where
  toFun := map c
  invFun := map c.symm
  left_inv := map_symm_map c
  right_inv := map_map_symm c

/-! ### Changing the identification -/

/-- **Any two identifications differ by an automorphism of `G`** (given `OrbitEquivRecon`):
`[(e', x)] = [(e, σ⁻¹ · x)]` for some `σ`. -/
theorem exists_mk_eq_mk_act (hr : OrbitEquivRecon G G) (e e' : X ≌ OrbitObj G) :
    ∃ σ : G ≃ₜ* G, ∀ x, (mk e' x : Shell A X) = mk e (A.act σ.symm x) := by
  obtain ⟨σ, ⟨i⟩⟩ := hr (e.symm.trans e')
  refine ⟨σ, fun x => Eq.symm (mk_eq_mk_of_rel (A := A) (e := e) (x := A.act σ.symm x)
    (e' := e') (x' := x) ⟨σ, ⟨?_⟩, (A.act_act_symm σ x).symm⟩)⟩
  exact (Functor.leftUnitor e'.functor).symm ≪≫ Functor.isoWhiskerRight e.unitIso _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.functor i

/-! ### Local permutations (the `Ism`-type indeterminacies read through identifications) -/

variable (A) in
/-- The permutation `x ↦ σ · x` of `S`. -/
def actPerm (σ : G ≃ₜ* G) : Equiv.Perm S where
  toFun := A.act σ
  invFun := A.act σ.symm
  left_inv := A.act_symm_act σ
  right_inv := A.act_act_symm σ

/-- **A local permutation of `Shell A X`**: one that, read through some identification
`e : X ≌ B(G)⁰`, is an element of the group `Q` of permutations of `S`. -/
def IsLocal (Q : Subgroup (Equiv.Perm S)) (φ : Equiv.Perm (Shell A X)) : Prop :=
  ∃ e : X ≌ OrbitObj G, ∃ q ∈ Q, ∀ x, φ (mk e x) = mk e (q x)

/-- `Q` is stable under the automorphisms of `G`. -/
def AutStable (Q : Subgroup (Equiv.Perm S)) : Prop :=
  ∀ σ : G ≃ₜ* G, ∀ q ∈ Q, actPerm A σ * q * (actPerm A σ)⁻¹ ∈ Q

/-- **A local permutation is local through every identification** (given `OrbitEquivRecon` and
the stability of `Q` under `Aut(G)`). -/
theorem IsLocal.exists_at (hr : OrbitEquivRecon G G) {Q : Subgroup (Equiv.Perm S)}
    (hQ : AutStable (A := A) Q) {φ : Equiv.Perm (Shell A X)} (h : IsLocal Q φ)
    (e' : X ≌ OrbitObj G) : ∃ q ∈ Q, ∀ x, φ (mk e' x) = mk e' (q x) := by
  obtain ⟨e, q, hq, hφ⟩ := h
  obtain ⟨σ, hσ⟩ := exists_mk_eq_mk_act (A := A) hr e e'
  refine ⟨actPerm A σ * q * (actPerm A σ)⁻¹, hQ σ q hq, fun x => ?_⟩
  rw [hσ, hσ, hφ]
  congr 1
  change q (A.act σ.symm x) = A.act σ.symm (A.act σ (q (A.act σ.symm x)))
  rw [A.act_symm_act]

/-- **The local permutations form a subgroup** (`X` admitting an identification with `B(G)⁰`). -/
def localSubgroup (hne : Nonempty (X ≌ OrbitObj G)) (hr : OrbitEquivRecon G G)
    (Q : Subgroup (Equiv.Perm S)) (hQ : AutStable (A := A) Q) :
    Subgroup (Equiv.Perm (Shell A X)) where
  carrier := {φ | IsLocal Q φ}
  one_mem' := by
    obtain ⟨e⟩ := hne
    exact ⟨e, 1, Q.one_mem, fun _ => rfl⟩
  mul_mem' {φ ψ} hφ hψ := by
    obtain ⟨e, q, hq, h⟩ := hφ
    obtain ⟨q', hq', h'⟩ := IsLocal.exists_at hr hQ hψ e
    refine ⟨e, q * q', Q.mul_mem hq hq', fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, h', h]
    rfl
  inv_mem' {φ} hφ := by
    obtain ⟨e, q, hq, h⟩ := hφ
    refine ⟨e, q⁻¹, Q.inv_mem hq, fun x => ?_⟩
    apply φ.injective
    change φ (φ.symm (mk e x)) = φ (mk e (q.symm x))
    rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]

theorem mem_localSubgroup {hne : Nonempty (X ≌ OrbitObj G)} {hr : OrbitEquivRecon G G}
    {Q : Subgroup (Equiv.Perm S)} {hQ : AutStable (A := A) Q} {φ : Equiv.Perm (Shell A X)} :
    φ ∈ localSubgroup hne hr Q hQ ↔ IsLocal Q φ := Iff.rfl

/-- **Naturality of the local permutations**: transport along a class of equivalences
`c : CatIsom X Y` conjugates local permutations of `Shell A X` into local permutations of
`Shell A Y`. -/
theorem IsLocal.permCongr {Q : Subgroup (Equiv.Perm S)} {φ : Equiv.Perm (Shell A X)}
    (h : IsLocal Q φ) (c : CatIsom X Y) : IsLocal Q ((mapEquivOfClass c).permCongr φ) := by
  obtain ⟨f, rfl⟩ := CatIsom.mk_surjective c
  obtain ⟨e, q, hq, hφ⟩ := h
  refine ⟨f.symm.trans e, q, hq, fun x => ?_⟩
  have hm : ∀ y, (mk (f.symm.trans e) y : Shell A Y) = map (CatIsom.mk f) (mk e y) :=
    fun y => rfl
  rw [Equiv.permCongr_apply, hm, hm]
  change map (CatIsom.mk f) (φ (map (CatIsom.mk f).symm (map (CatIsom.mk f) (mk e x)))) = _
  rw [map_symm_map, hφ]

/-! ### The model `B(G)⁰` -/

variable (A) in
/-- **The datum on the model**: `x ↦ [(id, x)]`. -/
def ofModel (x : S) : Shell A (OrbitObj G) := mk CategoryTheory.Equivalence.refl x

/-- **Surjectivity on the model**, from the reconstruction of self-equivalences of `B(G)⁰`
([Mzk2], Proposition 3.2). -/
theorem ofModel_surjective (hr : OrbitEquivRecon G G) :
    Function.Surjective (ofModel A) := by
  intro s
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  obtain ⟨σ, ⟨i⟩⟩ := hr e
  refine ⟨A.act σ.symm x, mk_eq_mk_of_rel ⟨σ, ⟨i ≪≫ (Functor.leftUnitor _).symm⟩, ?_⟩⟩
  exact (A.act_act_symm σ x).symm

/-- **Injectivity on the model**, from the rigidity of the functors `σ_*`
(`conj_of_isoFunctor_iso`) and the triviality of the inner action. -/
theorem ofModel_injective [IsTopologicalGroup G] [T2Space G] (hb : HasONSBasis G)
    (hc : IsONSComplete G) (hA : A.InnerTrivial) : Function.Injective (ofModel A) := by
  intro x y h
  obtain ⟨σ, ⟨i⟩, hx⟩ := (mk_eq_mk (A := A)).1 h
  have hx' : y = A.act σ x := hx
  have η : OrbitObj.isoFunctor (ContinuousMulEquiv.refl G) ≅ OrbitObj.isoFunctor σ :=
    isoFunctorRefl ≪≫ i ≪≫ Functor.leftUnitor _
  obtain ⟨γ, hγ⟩ := conj_of_isoFunctor_iso hb hc _ σ η
  rw [hx', hA σ γ (fun g => hγ g)]

/-- **The datum on the model is the datum `S`** (given reconstruction and rigidity). -/
def modelEquiv [IsTopologicalGroup G] [T2Space G] (hr : OrbitEquivRecon G G) (hb : HasONSBasis G)
    (hc : IsONSComplete G) (hA : A.InnerTrivial) : S ≃ Shell A (OrbitObj G) :=
  Equiv.ofBijective (ofModel A) ⟨ofModel_injective hb hc hA, ofModel_surjective hr⟩

theorem modelEquiv_apply [IsTopologicalGroup G] [T2Space G] (hr : OrbitEquivRecon G G)
    (hb : HasONSBasis G) (hc : IsONSComplete G) (hA : A.InnerTrivial) (x : S) :
    modelEquiv hr hb hc hA x = ofModel A x := rfl

end Shell

end Iut.Multiradial.LogShell
