/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.TensorFrame

/-!
# Frame-dependent automorphisms of tensor packets (MR30 WP-RAW3)

Generic part of the action of the (Ind2)-indeterminacies `Ism` on the tensor packets of IUT III,
Proposition 3.2 / Theorem 3.11 (i), (Ind2) (`LogShell/IsmPacket.lean`). Everything here is about
an arbitrary `LinAutFamily A` (a functorial `R`-linear action of `Aut(G_v)` on modules `F_v`) and
the contracted product `Packet A X` of `LogShell/TensorFrame.lean`; nothing is specific to IUT.

* `LinAutFamily.tensorAut b = ⊗_t ⊕_v b_{t,v}` for a family `b` of `R`-linear automorphisms of the
  `F_v`; it is functorial (`tensorAut_tensorAut`, `tensorAut_of_forall`), commutes with the packet
  action `A.packetAct σ` when every `b_{t,v}` commutes with `A_v(σ_{t,v})` (`tensorAut_packetAct`),
  with relabellings (`tensorAut_reindex`) and with the projections to the summands
  (`proj_tensorAut`).
* **`Packet.autMap b hb`**: given, for every family of identifications `e` of the packet, a family
  `b e` of automorphisms of the `F_v`, which changes by conjugation with `A_v(σ_{t,v})` when `e` is
  changed by `σ` (`hb`), the map `[(e, x)] ↦ [(e, (⊗_t ⊕_v (b e)_{t,v}) x)]` of the contracted
  product is well defined. `autMap_mk` holds by definition.
* `Packet.reading_image_autMap`: the reading of the image of a region is the image of the reading
  under `tensorAut (b e)`; `Packet.mapEquiv_autMap`: compatibility with the transport along
  relabellings and equivalences, if the families `b` correspond.

**Inputs.** `autMap b hb` uses the frames of a packet element only through `b`. The compatibility
`hb` is the only hypothesis; in the application it is proved (`LogShell/IsmPacket.lean`).
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open CategoryTheory Iut.Frobenioid Iut.Multiradial.Theater
open scoped TensorProduct

variable {R : Type*} [CommRing R] {V : Type*} {G : V → Type} [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] {F : V → Type*} [∀ v, AddCommGroup (F v)] [∀ v, Module R (F v)]
  {ι : Type*}

namespace LinAutFamily

/-- **`⊗_t ⊕_v b_{t,v}`** on the model packet `⊗_t ⊕_v F_v`. -/
noncomputable def tensorAut (b : ι → ∀ v, F v ≃ₗ[R] F v) :
    (⨂[R] _ : ι, ∀ v, F v) →ₗ[R] ⨂[R] _ : ι, ∀ v, F v :=
  PiTensorProduct.map fun t => LinearMap.pi fun v => (b t v).toLinearMap ∘ₗ LinearMap.proj v

theorem tensorAut_tprod (b : ι → ∀ v, F v ≃ₗ[R] F v) (a : ι → ∀ v, F v) :
    tensorAut b (PiTensorProduct.tprod R a) = PiTensorProduct.tprod R fun t v => b t v (a t v) :=
  PiTensorProduct.map_tprod _ _

theorem tensorAut_of_forall (b : ι → ∀ v, F v ≃ₗ[R] F v) (h : ∀ t v y, b t v y = y)
    (x : ⨂[R] _ : ι, ∀ v, F v) : tensorAut b x = x := by
  have h' : (fun t : ι => LinearMap.pi fun v => (b t v).toLinearMap ∘ₗ LinearMap.proj v) =
      fun _ => LinearMap.id := by
    funext t
    exact LinearMap.ext fun y => funext fun v => h t v (y v)
  rw [tensorAut, h', PiTensorProduct.map_id]
  rfl

theorem tensorAut_congr {b b' : ι → ∀ v, F v ≃ₗ[R] F v} (h : ∀ t v y, b t v y = b' t v y)
    (x : ⨂[R] _ : ι, ∀ v, F v) : tensorAut b x = tensorAut b' x := by
  have h' : b = b' := funext fun t => funext fun v => LinearEquiv.ext (h t v)
  rw [h']

theorem tensorAut_tensorAut (b b' : ι → ∀ v, F v ≃ₗ[R] F v) (x : ⨂[R] _ : ι, ∀ v, F v) :
    tensorAut b (tensorAut b' x) = tensorAut (fun t v => (b' t v).trans (b t v)) x := by
  rw [tensorAut, tensorAut, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, tensorAut]
  rfl

/-- **`⊗_t ⊕_v b_{t,v}` commutes with the packet action** of `σ` if `b'_{t,v} ∘ A_v(σ_{t,v}) =
A_v(σ_{t,v}) ∘ b_{t,v}` for all `t, v`. -/
theorem tensorAut_packetAct (A : LinAutFamily R G F) {b b' : ι → ∀ v, F v ≃ₗ[R] F v}
    (σ : ι → ∀ v, G v ≃ₜ* G v)
    (h : ∀ t v y, b' t v (A.act v (σ t v) y) = A.act v (σ t v) (b t v y))
    (x : ⨂[R] _ : ι, ∀ v, F v) :
    tensorAut b' (A.packetAct σ x) = A.packetAct σ (tensorAut b x) := by
  rw [tensorAut, packetAct, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, tensorAut,
    ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  congr 2
  funext t
  exact LinearMap.ext fun y => funext fun v => h t v (y v)

/-- `⊗_t ⊕_v b_{t,v}` commutes with relabelling. -/
theorem tensorAut_reindex (π : ι ≃ ι) (b : ι → ∀ v, F v ≃ₗ[R] F v) (x : ⨂[R] _ : ι, ∀ v, F v) :
    tensorAut (fun s => b (π.symm s)) (PiTensorProduct.reindex R (fun _ => ∀ v, F v) π x) =
      PiTensorProduct.reindex R (fun _ => ∀ v, F v) π (tensorAut b x) :=
  PiTensorProduct.map_reindex
    (fun t => LinearMap.pi fun v => (b t v).toLinearMap ∘ₗ LinearMap.proj v) π x

/-- **The projections are equivariant**:
`proj_c ∘ (⊗_t ⊕_v b_{t,v}) = (⊗_t b_{t, c t}) ∘ proj_c`. -/
theorem proj_tensorAut (c : ι → V) (b : ι → ∀ v, F v ≃ₗ[R] F v) (x : ⨂[R] _ : ι, ∀ v, F v) :
    packetProj R c (tensorAut b x) =
      PiTensorProduct.map (fun t => (b t (c t)).toLinearMap) (packetProj R c x) := by
  rw [packetProj, tensorAut, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  rfl

end LinAutFamily

namespace Packet

open LinAutFamily

variable {A : LinAutFamily R G F} {X : ι → V → Type} [∀ t v, Category.{0} (X t v)]

/-- **The compatibility of a frame-dependent family of factor automorphisms**: changing the
identifications by `σ` conjugates the family by `A(σ)`. -/
noncomputable def FrameCompat (A : LinAutFamily R G F) (X : ι → V → Type) [∀ t v, Category.{0} (X t v)]
    (b : Frames (G := G) X → ι → ∀ v, F v ≃ₗ[R] F v) : Prop :=
  ∀ (e e' : Frames (G := G) X) (σ : ι → ∀ v, G v ≃ₜ* G v),
    (∀ t v, Nonempty ((e' t v).functor ≅ (e t v).functor ⋙ OrbitObj.isoFunctor (σ t v))) →
      ∀ t v y, b e' t v (A.act v (σ t v) y) = A.act v (σ t v) (b e t v y)

/-- **The automorphism of the contracted product defined by a compatible frame-dependent family
`b`**: `[(e, x)] ↦ [(e, (⊗_t ⊕_v (b e)_{t,v}) x)]`. -/
noncomputable def autMap (b : Frames (G := G) X → ι → ∀ v, F v ≃ₗ[R] F v) (hb : FrameCompat A X b) :
    Packet A X → Packet A X :=
  Quotient.map (sa := setoid A X) (sb := setoid A X) (fun a => (a.1, tensorAut (b a.1) a.2))
    fun a c ⟨σ, hi, hx⟩ => ⟨σ, hi, by
      change tensorAut (b c.1) c.2 = _
      rw [hx]
      exact tensorAut_packetAct A σ (hb a.1 c.1 σ hi) a.2⟩

/-- Holds **by definition**. -/
theorem autMap_mk (b : Frames (G := G) X → ι → ∀ v, F v ≃ₗ[R] F v) (hb : FrameCompat A X b)
    (e : Frames (G := G) X) (x : ⨂[R] _ : ι, ∀ v, F v) :
    autMap b hb (mk e x : Packet A X) = mk e (tensorAut (b e) x) := rfl

theorem autMap_of_forall (b : Frames (G := G) X → ι → ∀ v, F v ≃ₗ[R] F v)
    (hb : FrameCompat A X b) (h : ∀ e t v y, b e t v y = y) (s : Packet A X) :
    autMap b hb s = s := by
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rw [autMap_mk, tensorAut_of_forall _ (h e) x]

theorem autMap_autMap (b b' b'' : Frames (G := G) X → ι → ∀ v, F v ≃ₗ[R] F v)
    (hb : FrameCompat A X b) (hb' : FrameCompat A X b') (hb'' : FrameCompat A X b'')
    (h : ∀ e t v y, b'' e t v y = b e t v (b' e t v y)) (s : Packet A X) :
    autMap b hb (autMap b' hb' s) = autMap b'' hb'' s := by
  obtain ⟨e, x, rfl⟩ := mk_surjective s
  rw [autMap_mk, autMap_mk, autMap_mk, tensorAut_tensorAut]
  congr 1
  exact tensorAut_congr (fun t v y => (h e t v y).symm) x

/-- **The reading of the image of a region** through `e` is the image of the reading under
`⊗_t ⊕_v (b e)_{t,v}` (given that reading through `e` is injective and surjective). -/
theorem reading_image_autMap (b : Frames (G := G) X → ι → ∀ v, F v ≃ₗ[R] F v)
    (hb : FrameCompat A X b) (e : Frames (G := G) X)
    (hinj : Function.Injective (mk (A := A) e)) (hsurj : Function.Surjective (mk (A := A) e))
    (S : Set (Packet A X)) :
    reading e (autMap b hb '' S) = tensorAut (b e) '' reading e S := by
  ext y
  constructor
  · rintro ⟨s, hs, hsy⟩
    obtain ⟨x, rfl⟩ := hsurj s
    exact ⟨x, hs, hinj ((autMap_mk b hb e x).symm.trans hsy)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, autMap_mk b hb e x⟩

/-- **Compatibility with the transport** along a relabelling `π` and equivalences `f`, if the
family `b'` on the target read through the transported identifications is the relabelled
family `b`. -/
theorem mapEquiv_autMap {Y : ι → V → Type} [∀ t v, Category.{0} (Y t v)] (π : ι ≃ ι)
    (f : ∀ s v, X (π.symm s) v ≌ Y s v)
    (b : Frames (G := G) X → ι → ∀ v, F v ≃ₗ[R] F v) (hb : FrameCompat A X b)
    (b' : Frames (G := G) Y → ι → ∀ v, F v ≃ₗ[R] F v) (hb' : FrameCompat A Y b')
    (h : ∀ e s v y, b' (fun s v => (f s v).symm.trans (e (π.symm s) v)) s v y =
      b e (π.symm s) v y)
    (x : Packet A X) :
    mapEquiv π f (autMap b hb x) = autMap b' hb' (mapEquiv π f x) := by
  obtain ⟨e, x, rfl⟩ := mk_surjective x
  rw [autMap_mk, mapEquiv_mk, mapEquiv_mk, autMap_mk]
  congr 1
  rw [tensorAut_congr (b' := fun s => b e (π.symm s)) (h e), tensorAut_reindex]

end Packet

end Iut.Multiradial.LogShell
