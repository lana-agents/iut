/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.Frame
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tensor packets read through families of identifications (MR30 WP-A3)

IUT III, Proposition 3.2: the tensor packet `⊗_{t ∈ ι} ⊕_{v} 𝓘(†D^⊢_{t,v})` of a capsule of
`D^⊢`-prime-strips. Every constituent `†D^⊢_{t,v}` is only a category equivalent to `B(G_v)⁰`, so
(as in `LogShell/Frame.lean` for one constituent) the packet is the contracted product

`Packet A X = {(e, x) | e_{t,v} : X_{t,v} ≌ B(G_v)⁰, x ∈ ⊗_t ⊕_v F_v} / ∏_{t,v} Aut(G_v)`,

where `F_v` is the model of the factor at `v` (in the application, `K_v` with its `ℚ_p`-structure,
`LogShell/TensorPacket.lean`), on which `Aut(G_v)` acts `R`-linearly (`LinAutFamily`), and an
element `σ = (σ_{t,v})` acts on the packet by `⊗_t ⊕_v σ_{t,v}` (`packetAct`). Changing the
identifications by `σ` changes the packet element by `σ`. No choice is made.

## Main definitions and results

* `packetAct A σ = ⊗_t ⊕_v A_v(σ_{t,v})`, functorial (`packetAct_refl`, `packetAct_trans`);
* **`Packet A X`**, the contracted product, and `Packet.mk e x`;
* **`Packet.map π c`**: transport along a bijection `π` of the labels and classes of equivalences
  `c_{s,v} : X_{π⁻¹ s, v} ⥲ Y_{s,v}` (isomorphisms in the sense of IUT I, §0); `Packet.map_id`,
  `Packet.map_comp`. This is how isomorphisms of processions act on the packets of a capsule;
* **`Packet.modelEquiv`**: given the rigidity of `B(G_v)⁰` and the triviality of the action of
  inner automorphisms, reading through any identifications `e` is a bijection
  `⊗_t ⊕_v F_v ≃ Packet A X`;
* `Packet.exists_mk_eq_mk_act`: two families of identifications differ by an element `σ`
  (given the reconstruction of self-equivalences of `B(G_v)⁰`, [Mzk2], Proposition 3.2);
* `LinAutFamily.packetProj R c`: the projection `⊗_t ⊕_v F_v → ⊗_t F_{c t}` to the summand
  indexed by a choice
  `c` of a place for every label (distributivity of `⊗` over `⊕`); `proj_packetAct`;
* `Packet.mapEquiv_injective`, `Packet.reading_mapEquiv`: the transport is injective, and the
  reading of a transported region through the transported identifications is the relabelling;
* **`Packet.reading e S`**: the reading of a region `S` of the packet through identifications `e`,
  and **`Packet.proj_reading`**: changing `e` changes the reading of every summand `c` by the
  map `⊗_t A_{c t}(σ_{t, c t})`. So every invariant of regions of `⊗_t F_{c t}` that is invariant
  under these maps (e.g. the log-volume, `LogShell/TensorPacket.lean`) is an invariant of the
  regions of the packet.
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open CategoryTheory Iut.Frobenioid Iut.Multiradial.Theater Iut.Multiradial.PrimeStrip
open scoped TensorProduct

/-- **A functorial `R`-linear action of the automorphisms of the topological groups `G v` on the
`R`-modules `F v`.** -/
structure LinAutFamily (R : Type*) [CommRing R] {V : Type*} (G : V → Type) [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] (F : V → Type*) [∀ v, AddCommGroup (F v)]
    [∀ v, Module R (F v)] where
  /-- The action of `σ : G v ≃ₜ* G v` on `F v`. -/
  act : ∀ v, (G v ≃ₜ* G v) → F v ≃ₗ[R] F v
  act_refl : ∀ v x, act v (ContinuousMulEquiv.refl (G v)) x = x
  act_trans : ∀ v σ τ x, act v (σ.trans τ) x = act v τ (act v σ x)

namespace LinAutFamily

variable {R : Type*} [CommRing R] {V : Type*} {G : V → Type} [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] {F : V → Type*} [∀ v, AddCommGroup (F v)] [∀ v, Module R (F v)]
  (A : LinAutFamily R G F)

theorem act_symm_act (v : V) (σ : G v ≃ₜ* G v) (x : F v) :
    A.act v σ.symm (A.act v σ x) = x := by
  rw [← A.act_trans]
  have : σ.trans σ.symm = ContinuousMulEquiv.refl (G v) := by ext; simp
  rw [this, A.act_refl]

theorem act_act_symm (v : V) (σ : G v ≃ₜ* G v) (x : F v) :
    A.act v σ (A.act v σ.symm x) = x := by
  rw [← A.act_trans]
  have : σ.symm.trans σ = ContinuousMulEquiv.refl (G v) := by ext; simp
  rw [this, A.act_refl]

/-! ### The action on `⊕_v F_v` and on the tensor packets -/

/-- `⊕_v σ_v` on `⊕_v F_v` (a product over the places; `⊕` and `∏` agree for finitely many
places). -/
def sumAct (σ : ∀ v, G v ≃ₜ* G v) : (∀ v, F v) →ₗ[R] (∀ v, F v) :=
  LinearMap.pi fun v => (A.act v (σ v)).toLinearMap ∘ₗ LinearMap.proj v

@[simp] theorem sumAct_apply (σ : ∀ v, G v ≃ₜ* G v) (x : ∀ v, F v) (v : V) :
    A.sumAct σ x v = A.act v (σ v) (x v) := rfl

variable {ι : Type*}

/-- **The action of `σ = (σ_{t,v})` on the tensor packet**: `⊗_t ⊕_v A_v(σ_{t,v})`. -/
def packetAct (σ : ι → ∀ v, G v ≃ₜ* G v) :
    (⨂[R] _ : ι, ∀ v, F v) →ₗ[R] ⨂[R] _ : ι, ∀ v, F v :=
  PiTensorProduct.map fun t => A.sumAct (σ t)

theorem packetAct_refl (x : ⨂[R] _ : ι, ∀ v, F v) :
    A.packetAct (fun _ v => ContinuousMulEquiv.refl (G v)) x = x := by
  have h : (fun _ : ι => A.sumAct fun v => ContinuousMulEquiv.refl (G v)) =
      fun _ => LinearMap.id := by
    funext t
    exact LinearMap.ext fun y => funext fun v => A.act_refl v (y v)
  rw [packetAct, h, PiTensorProduct.map_id]
  rfl

theorem packetAct_trans (σ τ : ι → ∀ v, G v ≃ₜ* G v) (x : ⨂[R] _ : ι, ∀ v, F v) :
    A.packetAct (fun t v => (σ t v).trans (τ t v)) x = A.packetAct τ (A.packetAct σ x) := by
  have h : (fun t : ι => A.sumAct fun v => (σ t v).trans (τ t v)) =
      fun t => A.sumAct (τ t) ∘ₗ A.sumAct (σ t) := by
    funext t
    exact LinearMap.ext fun y => funext fun v => A.act_trans v (σ t v) (τ t v) (y v)
  rw [packetAct, h, PiTensorProduct.map_comp]
  rfl

theorem packetAct_symm_act (σ : ι → ∀ v, G v ≃ₜ* G v) (x : ⨂[R] _ : ι, ∀ v, F v) :
    A.packetAct (fun t v => (σ t v).symm) (A.packetAct σ x) = x := by
  rw [← packetAct_trans]
  have : (fun t v => (σ t v).trans (σ t v).symm) =
      fun (_ : ι) v => ContinuousMulEquiv.refl (G v) := by
    funext t v
    ext
    simp
  rw [this, packetAct_refl]

theorem packetAct_act_symm (σ : ι → ∀ v, G v ≃ₜ* G v) (x : ⨂[R] _ : ι, ∀ v, F v) :
    A.packetAct σ (A.packetAct (fun t v => (σ t v).symm) x) = x := by
  rw [← packetAct_trans]
  have : (fun t v => (σ t v).symm.trans (σ t v)) =
      fun (_ : ι) v => ContinuousMulEquiv.refl (G v) := by
    funext t v
    ext
    simp
  rw [this, packetAct_refl]

theorem packetAct_of_forall (σ : ι → ∀ v, G v ≃ₜ* G v) (h : ∀ t v y, A.act v (σ t v) y = y)
    (x : ⨂[R] _ : ι, ∀ v, F v) : A.packetAct σ x = x := by
  have h' : (fun t : ι => A.sumAct (σ t)) = fun _ => LinearMap.id := by
    funext t
    exact LinearMap.ext fun y => funext fun v => h t v (y v)
  rw [packetAct, h', PiTensorProduct.map_id]
  rfl

/-- The packet action commutes with relabelling (`PiTensorProduct.reindex`). -/
theorem packetAct_reindex (π : ι ≃ ι) (σ : ι → ∀ v, G v ≃ₜ* G v) (x : ⨂[R] _ : ι, ∀ v, F v) :
    A.packetAct (fun s => σ (π.symm s)) (PiTensorProduct.reindex R (fun _ => ∀ v, F v) π x) =
      PiTensorProduct.reindex R (fun _ => ∀ v, F v) π (A.packetAct σ x) :=
  PiTensorProduct.map_reindex (fun t => A.sumAct (σ t)) π x

/-! ### Projections to the summands -/

variable (R) in
/-- **The projection to the summand of a choice `c` of a place for every label**:
`⊗_t ⊕_v F_v → ⊗_t F_{c t}` (distributivity of `⊗` over `⊕`). -/
def packetProj (c : ι → V) : (⨂[R] _ : ι, ∀ v, F v) →ₗ[R] ⨂[R] t, F (c t) :=
  PiTensorProduct.map fun t => LinearMap.proj (c t)

/-- **The projections are equivariant**:
`proj_c ∘ (⊗_t ⊕_v σ_{t,v}) = (⊗_t σ_{t, c t}) ∘ proj_c`. -/
theorem proj_packetAct (c : ι → V) (σ : ι → ∀ v, G v ≃ₜ* G v) (x : ⨂[R] _ : ι, ∀ v, F v) :
    packetProj R c (A.packetAct σ x) =
      PiTensorProduct.map (fun t => (A.act (c t) (σ t (c t))).toLinearMap)
        (packetProj R c x) := by
  rw [packetProj, packetAct, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  rfl

end LinAutFamily

/-! ### The contracted product -/

variable {R : Type*} [CommRing R] {V : Type*} {G : V → Type} [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] {F : V → Type*} [∀ v, AddCommGroup (F v)] [∀ v, Module R (F v)]
  (A : LinAutFamily R G F) {ι : Type*}

namespace Packet

variable (X : ι → V → Type) [∀ t v, Category.{0} (X t v)]

/-- The identifications `X_{t,v} ≌ B(G_v)⁰`. -/
abbrev Frames : Type _ := ∀ t v, X t v ≌ OrbitObj (G v)

/-- **The relation of the contracted product**: `(e, x) ∼ (e', x')` iff
`e'_{t,v} ≅ e_{t,v} ⋙ σ_{t,v,*}`
for all `t, v` and `x' = σ · x`, for an element `σ` of `∏_{t,v} Aut(G_v)`. -/
def Rel (a b : Frames (G := G) X × ⨂[R] _ : ι, ∀ v, F v) : Prop :=
  ∃ σ : ι → ∀ v, G v ≃ₜ* G v,
    (∀ t v, Nonempty ((b.1 t v).functor ≅ (a.1 t v).functor ⋙ OrbitObj.isoFunctor (σ t v))) ∧
      b.2 = A.packetAct σ a.2

variable {A X}

theorem rel_refl (a : Frames (G := G) X × ⨂[R] _ : ι, ∀ v, F v) : Rel A X a a :=
  ⟨fun _ v => ContinuousMulEquiv.refl (G v), fun t v => ⟨Shell.isoReflRight (a.1 t v).functor⟩,
    (A.packetAct_refl a.2).symm⟩

theorem rel_symm {a b : Frames (G := G) X × ⨂[R] _ : ι, ∀ v, F v} (h : Rel A X a b) :
    Rel A X b a := by
  obtain ⟨σ, hi, hx⟩ := h
  refine ⟨fun t v => (σ t v).symm, fun t v => ?_, ?_⟩
  · obtain ⟨i⟩ := hi t v
    exact ⟨(Functor.rightUnitor (a.1 t v).functor).symm ≪≫
      Functor.isoWhiskerLeft (a.1 t v).functor (isoFunctorSymmComp (σ t v)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i.symm _⟩
  · rw [hx, A.packetAct_symm_act]

theorem rel_trans {a b c : Frames (G := G) X × ⨂[R] _ : ι, ∀ v, F v} (h : Rel A X a b)
    (h' : Rel A X b c) : Rel A X a c := by
  obtain ⟨σ, hi, hx⟩ := h
  obtain ⟨τ, hj, hy⟩ := h'
  refine ⟨fun t v => (σ t v).trans (τ t v), fun t v => ?_, ?_⟩
  · obtain ⟨i⟩ := hi t v
    obtain ⟨j⟩ := hj t v
    exact ⟨j ≪≫ Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (a.1 t v).functor (isoFunctorTrans (σ t v) (τ t v)).symm⟩
  · rw [hy, hx, A.packetAct_trans]

variable (A X) in
/-- The setoid of the contracted product. -/
def setoid : Setoid (Frames (G := G) X × ⨂[R] _ : ι, ∀ v, F v) :=
  ⟨Rel A X, ⟨rel_refl, rel_symm, rel_trans⟩⟩

end Packet

/-- **The tensor packet `⊗_t ⊕_v F(X_{t,v})` of a family of categories `X_{t,v} ≃ B(G_v)⁰`**:
the contracted product of the families of identifications `X_{t,v} ≌ B(G_v)⁰` with the model
packet `⊗_t ⊕_v F_v` over `∏_{t,v} Aut(G_v)`. -/
def Packet (X : ι → V → Type) [∀ t v, Category.{0} (X t v)] : Type _ :=
  Quotient (Packet.setoid A X)

namespace Packet

variable {A}
variable {X Y Z : ι → V → Type} [∀ t v, Category.{0} (X t v)] [∀ t v, Category.{0} (Y t v)]
  [∀ t v, Category.{0} (Z t v)]

/-- The class of `(e, x)`. -/
def mk (e : Frames (G := G) X) (x : ⨂[R] _ : ι, ∀ v, F v) : Packet A X :=
  Quotient.mk (setoid A X) (e, x)

theorem mk_eq_mk {e e' : Frames (G := G) X} {x x' : ⨂[R] _ : ι, ∀ v, F v} :
    (mk e x : Packet A X) = mk e' x' ↔ Rel A X (e, x) (e', x') :=
  Quotient.eq (r := setoid A X)

theorem mk_surjective (s : Packet A X) : ∃ e x, s = mk e x := by
  obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.mk_surjective s
  exact ⟨e, x, rfl⟩

/-! ### Transport along relabellings and equivalences -/

/-- **Transport along a relabelling `π` and equivalences `f_{s,v} : X_{π⁻¹ s, v} ≌ Y_{s,v}`**:
`[(e, x)] ↦ [((f_{s,v})⁻¹ ⋙ e_{π⁻¹ s, v})_{s,v}, π_* x]`. -/
def mapEquiv (π : ι ≃ ι) (f : ∀ s v, X (π.symm s) v ≌ Y s v) : Packet A X → Packet A Y :=
  Quotient.map (sa := setoid A X) (sb := setoid A Y)
    (fun a => (fun s v => (f s v).symm.trans (a.1 (π.symm s) v),
      PiTensorProduct.reindex R (fun _ => ∀ v, F v) π a.2))
    fun a b ⟨σ, hi, hx⟩ => ⟨fun s => σ (π.symm s), fun s v => by
      obtain ⟨i⟩ := hi (π.symm s) v
      exact ⟨Functor.isoWhiskerLeft (f s v).inverse i ≪≫ (Functor.associator _ _ _).symm⟩, by
      change PiTensorProduct.reindex R _ π b.2 = _
      rw [hx, A.packetAct_reindex]⟩

@[simp] theorem mapEquiv_mk (π : ι ≃ ι) (f : ∀ s v, X (π.symm s) v ≌ Y s v)
    (e : Frames (G := G) X) (x : ⨂[R] _ : ι, ∀ v, F v) :
    mapEquiv π f (mk e x : Packet A X) =
      mk (fun s v => (f s v).symm.trans (e (π.symm s) v))
        (PiTensorProduct.reindex R (fun _ => ∀ v, F v) π x) := rfl

/-- **The transport depends only on the classes of the equivalences.** -/
theorem mapEquiv_congr (π : ι ≃ ι) {f f' : ∀ s v, X (π.symm s) v ≌ Y s v}
    (h : ∀ s v, Nonempty ((f s v).functor ≅ (f' s v).functor)) :
    (mapEquiv π f : Packet A X → Packet A Y) = mapEquiv π f' := by
  funext s
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rw [mapEquiv_mk, mapEquiv_mk]
  refine mk_eq_mk.2 ⟨fun _ v => ContinuousMulEquiv.refl (G v), fun s v => ?_,
    (A.packetAct_refl _).symm⟩
  obtain ⟨i⟩ := h s v
  exact ⟨Functor.isoWhiskerRight (Iso.isoInverseOfIsoFunctor i).symm (e (π.symm s) v).functor ≪≫
    Shell.isoReflRight _⟩

/-- **Transport along a relabelling and classes of equivalences** `c_{s,v} : X_{π⁻¹ s, v} ⥲ Y_{s,v}`
(isomorphisms in the sense of IUT I, §0). -/
def map (π : ι ≃ ι) (c : ∀ s v, CatIsom (X (π.symm s) v) (Y s v)) : Packet A X → Packet A Y :=
  mapEquiv π fun s v => (c s v).out

theorem map_mk' (π : ι ≃ ι) (f : ∀ s v, X (π.symm s) v ≌ Y s v) :
    (map π (fun s v => CatIsom.mk (f s v)) : Packet A X → Packet A Y) = mapEquiv π f :=
  mapEquiv_congr π fun s v => Quotient.mk_out (s := equivSetoid _ _) (f s v)

theorem map_eq_mapEquiv (π : ι ≃ ι) (c : ∀ s v, CatIsom (X (π.symm s) v) (Y s v))
    (f : ∀ s v, X (π.symm s) v ≌ Y s v) (h : ∀ s v, c s v = CatIsom.mk (f s v)) :
    (map π c : Packet A X → Packet A Y) = mapEquiv π f := by
  rw [← map_mk']
  congr 1
  funext s v
  exact h s v

theorem map_id' (c : ∀ s v, CatIsom (X s v) (X s v)) (hc : ∀ s v, c s v = CatIsom.refl _)
    (x : Packet A X) : map (Equiv.refl ι) c x = x := by
  refine (congrFun (map_eq_mapEquiv (Equiv.refl ι) c
    (fun _ _ => CategoryTheory.Equivalence.refl) hc) x).trans ?_
  obtain ⟨e, y, rfl⟩ := mk_surjective x
  refine (mapEquiv_mk _ _ e y).trans (mk_eq_mk.2 ⟨fun _ v => ContinuousMulEquiv.refl (G v),
    fun s v => ⟨(Functor.leftUnitor _).symm ≪≫ Shell.isoReflRight _⟩, ?_⟩)
  change y = A.packetAct _ (PiTensorProduct.reindex R _ (Equiv.refl ι) y)
  rw [PiTensorProduct.reindex_refl, A.packetAct_refl]
  rfl

theorem map_id (x : Packet A X) : map (Equiv.refl ι) (fun _ _ => CatIsom.refl _) x = x :=
  map_id' _ (fun _ _ => rfl) x

theorem map_comp (π π' : ι ≃ ι) (c : ∀ s v, CatIsom (X (π.symm s) v) (Y s v))
    (c' : ∀ s v, CatIsom (Y (π'.symm s) v) (Z s v))
    (c'' : ∀ s v, CatIsom (X ((π.trans π').symm s) v) (Z s v))
    (h : ∀ s v, c'' s v = (c (π'.symm s) v).trans (c' s v)) (x : Packet A X) :
    map (π.trans π') c'' x = map π' c' (map π c x) := by
  have hc : ∀ s v, c s v = CatIsom.mk (c s v).out := fun s v => (Quotient.out_eq _).symm
  have hc' : ∀ s v, c' s v = CatIsom.mk (c' s v).out := fun s v => (Quotient.out_eq _).symm
  refine (congrFun (map_eq_mapEquiv (π.trans π') c''
    (fun s v => (c (π'.symm s) v).out.trans (c' s v).out) (fun s v => by
      rw [h]
      conv_lhs => rw [hc (π'.symm s) v, hc' s v]
      exact CatIsom.trans_mk _ _)) x).trans ?_
  obtain ⟨e, y, rfl⟩ := mk_surjective x
  refine (mapEquiv_mk _ _ e y).trans ?_
  refine Eq.trans ?_ (congrArg (mapEquiv π' fun s v => (c' s v).out)
    (mapEquiv_mk π (fun s v => (c s v).out) e y)).symm
  refine Eq.trans ?_ (mapEquiv_mk π' _ _ _).symm
  refine mk_eq_mk.2 ⟨fun _ v => ContinuousMulEquiv.refl (G v), fun s v =>
    ⟨(Functor.associator _ _ _).symm ≪≫ Shell.isoReflRight _⟩, ?_⟩
  change PiTensorProduct.reindex R _ π' (PiTensorProduct.reindex R _ π y) =
    A.packetAct _ (PiTensorProduct.reindex R _ (π.trans π') y)
  rw [A.packetAct_refl]
  exact PiTensorProduct.reindex_reindex π π' y

/-! ### Changing the identifications -/

/-- **Any two families of identifications differ by an element of `∏_{t,v} Aut(G_v)`** (given the
reconstruction of the self-equivalences of `B(G_v)⁰`): `[(e', x)] = [(e, σ⁻¹ · x)]`. -/
theorem exists_mk_eq_mk_act (hr : ∀ v, OrbitEquivRecon (G v) (G v)) (e e' : Frames (G := G) X) :
    ∃ σ : ι → ∀ v, G v ≃ₜ* G v, ∀ x,
      (mk e' x : Packet A X) = mk e (A.packetAct (fun t v => (σ t v).symm) x) := by
  choose σ hσ using fun t v => hr v ((e t v).symm.trans (e' t v))
  refine ⟨σ, fun x => Eq.symm (mk_eq_mk.2 ⟨σ, fun t v => ?_, (A.packetAct_act_symm σ x).symm⟩)⟩
  obtain ⟨i⟩ := hσ t v
  exact ⟨(Functor.leftUnitor (e' t v).functor).symm ≪≫
    Functor.isoWhiskerRight (e t v).unitIso _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (e t v).functor i⟩

/-- **Reading through identifications is surjective** (given the reconstruction of the
self-equivalences of `B(G_v)⁰`). -/
theorem mk_surjective_of_frames (hr : ∀ v, OrbitEquivRecon (G v) (G v)) (e : Frames (G := G) X) :
    Function.Surjective (mk (A := A) e) := by
  intro s
  obtain ⟨e', y, rfl⟩ := mk_surjective s
  obtain ⟨σ, hσ⟩ := exists_mk_eq_mk_act (A := A) hr e e'
  exact ⟨_, (hσ y).symm⟩

/-- **Reading through identifications is injective** (given the rigidity of the functors `σ_*`,
`conj_of_isoFunctor_iso`, and the triviality of the action of inner automorphisms). -/
theorem mk_injective_of_frames [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)]
    (hb : ∀ v, HasONSBasis (G v)) (hc : ∀ v, IsONSComplete (G v))
    (hA : ∀ σ : ι → ∀ v, G v ≃ₜ* G v, (∀ t v, ∃ γ : G v, ∀ g, σ t v g = γ * g * γ⁻¹) →
      ∀ x, A.packetAct σ x = x)
    (e : Frames (G := G) X) : Function.Injective (mk (A := A) e) := by
  intro x y h
  obtain ⟨σ, hi, hx⟩ := (mk_eq_mk (A := A)).1 h
  have hinner : ∀ t v, ∃ γ : G v, ∀ g, σ t v g = γ * g * γ⁻¹ := fun t v => by
    obtain ⟨i⟩ := hi t v
    obtain ⟨γ, hγ⟩ := conj_of_isoFunctor_iso (hb v) (hc v) _ (σ t v)
      (isoFunctorRefl ≪≫ (e t v).counitIso.symm ≪≫ Functor.isoWhiskerLeft (e t v).inverse i ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (e t v).counitIso _ ≪≫
        Functor.leftUnitor _)
    exact ⟨γ, fun g => hγ g⟩
  change x = y
  rw [show y = A.packetAct σ x from hx, hA σ hinner x]

/-- **The packet is the model packet `⊗_t ⊕_v F_v`, read through any identifications `e`.** -/
def modelEquiv [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)]
    (hr : ∀ v, OrbitEquivRecon (G v) (G v)) (hb : ∀ v, HasONSBasis (G v))
    (hc : ∀ v, IsONSComplete (G v))
    (hA : ∀ σ : ι → ∀ v, G v ≃ₜ* G v, (∀ t v, ∃ γ : G v, ∀ g, σ t v g = γ * g * γ⁻¹) →
      ∀ x, A.packetAct σ x = x)
    (e : Frames (G := G) X) : (⨂[R] _ : ι, ∀ v, F v) ≃ Packet A X :=
  Equiv.ofBijective (mk e) ⟨mk_injective_of_frames hb hc hA e, mk_surjective_of_frames hr e⟩

/-- **The reading of a region `S` of the packet** through identifications `e`: the region
`{x | [(e, x)] ∈ S}` of the model packet `⊗_t ⊕_v F_v`. -/
def reading (e : Frames (G := G) X) (S : Set (Packet A X)) : Set (⨂[R] _ : ι, ∀ v, F v) :=
  {x | mk e x ∈ S}

/-- **Changing the identifications changes the reading by the action of an element `σ`.** -/
theorem exists_reading_eq (hr : ∀ v, OrbitEquivRecon (G v) (G v)) (e e' : Frames (G := G) X) :
    ∃ σ : ι → ∀ v, G v ≃ₜ* G v, ∀ S : Set (Packet A X),
      reading e' S = A.packetAct σ '' reading e S := by
  obtain ⟨σ, hσ⟩ := exists_mk_eq_mk_act (A := A) hr e e'
  refine ⟨σ, fun S => Set.ext fun x => ?_⟩
  simp only [reading, Set.mem_setOf_eq, Set.mem_image, hσ]
  exact ⟨fun h => ⟨_, h, A.packetAct_act_symm σ x⟩, fun ⟨y, hy, hyx⟩ => by
    rw [← hyx, A.packetAct_symm_act]; exact hy⟩

/-- **Changing the identifications changes the reading of the summand `c`** by the map
`⊗_t A_{c t}(σ_{t, c t})`. -/
theorem exists_proj_reading_eq (hr : ∀ v, OrbitEquivRecon (G v) (G v))
    (e e' : Frames (G := G) X) :
    ∃ σ : ι → ∀ v, G v ≃ₜ* G v, ∀ (c : ι → V) (S : Set (Packet A X)),
      LinAutFamily.packetProj R c '' reading e' S =
        PiTensorProduct.map (fun t => (A.act (c t) (σ t (c t))).toLinearMap) ''
          (LinAutFamily.packetProj R c '' reading e S) := by
  obtain ⟨σ, hσ⟩ := exists_reading_eq (A := A) hr e e'
  refine ⟨σ, fun c S => ?_⟩
  rw [hσ S, Set.image_image, Set.image_image]
  simp_rw [A.proj_packetAct]

/-- **The transport is injective.** -/
theorem mapEquiv_injective (π : ι ≃ ι) (f : ∀ s v, X (π.symm s) v ≌ Y s v) :
    Function.Injective (mapEquiv π f : Packet A X → Packet A Y) := by
  intro a b hab
  obtain ⟨e, x, rfl⟩ := mk_surjective a
  obtain ⟨e', y, rfl⟩ := mk_surjective b
  have hab' := (mapEquiv_mk π f e x).symm.trans (hab.trans (mapEquiv_mk π f e' y))
  obtain ⟨σ', hi, hx⟩ := (mk_eq_mk (A := A)).1 hab'
  refine mk_eq_mk.2 ⟨fun t => σ' (π t), fun t v => ?_, ?_⟩
  · obtain ⟨i⟩ := hi (π t) v
    have hkey : Nonempty ((e' (π.symm (π t)) v).functor ≅
        (e (π.symm (π t)) v).functor ⋙ OrbitObj.isoFunctor (σ' (π t) v)) :=
      ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (f (π t) v).unitIso _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (f (π t) v).functor i ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (f (π t) v).unitIso.symm _ ≪≫ Functor.leftUnitor _) _⟩
    rwa [Equiv.symm_apply_apply] at hkey
  · apply (PiTensorProduct.reindex R (fun _ => ∀ v, F v) π).injective
    change PiTensorProduct.reindex R _ π y = PiTensorProduct.reindex R _ π (A.packetAct _ x)
    rw [← A.packetAct_reindex]
    convert hx using 3
    funext s
    simp

/-- **The reading after transport**: the reading of `mapEquiv π f '' S` through the transported
identifications is the relabelling of the reading of `S`. -/
theorem reading_mapEquiv (π : ι ≃ ι) (f : ∀ s v, X (π.symm s) v ≌ Y s v)
    (e : Frames (G := G) X) (S : Set (Packet A X)) :
    reading (fun s v => (f s v).symm.trans (e (π.symm s) v)) (mapEquiv π f '' S) =
      PiTensorProduct.reindex R (fun _ => ∀ v, F v) π '' reading e S := by
  ext y
  constructor
  · rintro ⟨z, hz, hzy⟩
    refine ⟨(PiTensorProduct.reindex R (fun _ => ∀ v, F v) π).symm y, ?_,
      LinearEquiv.apply_symm_apply _ _⟩
    have h : mapEquiv π f (mk e ((PiTensorProduct.reindex R (fun _ => ∀ v, F v) π).symm y)) =
        mk (fun s v => (f s v).symm.trans (e (π.symm s) v)) y :=
      (mapEquiv_mk π f e _).trans
        (congrArg (mk (A := A) fun s v => (f s v).symm.trans (e (π.symm s) v))
          (LinearEquiv.apply_symm_apply _ _))
    change mk e _ ∈ S
    rw [← mapEquiv_injective π f (hzy.trans h.symm)]
    exact hz
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, mapEquiv_mk π f e x⟩

end Packet

end Iut.Multiradial.LogShell
