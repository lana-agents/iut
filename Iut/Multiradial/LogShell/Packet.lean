/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.Ism
import Iut.Multiradial.PrimeStrip.ArcLogShell

/-!
# The log-shells of the capsules of a procession and their (Ind2)-indeterminacy (MR30 WP-A3)

IUT III, Proposition 3.2 and Theorem 3.11 (i)(a): for an `ℓ^±`-procession `P` of
`D^⊢`-prime-strips (the input of the multiradial algorithm, `Iut.Multiradial.Input`), the
`j`-th capsule `{P_{j,t}}_{t ≤ j}` carries, at every place `v ∈ V`, the mono-analytic log-shells
`𝓘(P_{j,t,v})`. These are the *factors* of the tensor packet `⊗_{t ≤ j} ⊕_{v} 𝓘(P_{j,t,v})`.
Each factor carries its own copy of the local indeterminacy group (Ind2): `Ism(P_{j,t,v})` at
`v ∈ V^non` and `ℤ/2` at `v ∈ V^arc` ("independent copies", Theorem 3.11 (i), (Ind2)).

## Main definitions

* `Procession.Hom.isoAt f j s : P_{j, π⁻¹ s} ≅ Q_{j,s}` for an isomorphism `f` of processions
  with label bijection `π`; **`Procession.capsuleProd L`**: for a functor `L : C ⥤ Type`, the
  functor `P ↦ ∏_{j, t} L(P_{j,t})` on processions (label permutations included).
* **`stripShells D : DVdashStrip D ⥤ Type`**: `P ↦ ∏_{v ∈ V^non} 𝓘(P_v) × ∏_{v ∈ V^arc} 𝓘(P_v)`,
  assembled from `logShellFunctor'` (WP-A1, `LogShell/Ism.lean`) and `arcLogShellFunctor`
  (WP-A2, `PrimeStrip/ArcLogShell.lean`).
* **`capsuleShells D : Input D ⥤ Type`**: `P ↦ ∏_{j ≤ ℓ*} ∏_{t ≤ j} ∏_{v ∈ V} 𝓘(P_{j,t,v})`.
* **`IsmFull P`** for a `D^⊢`-strip `P`: `∏_{v ∈ V^non} Ism(P_v) × ∏_{v ∈ V^arc} ℤ/2`, acting on
  `stripShells D` at `P`; **`Ind2At P`** for a procession: one copy of `IsmFull` for every
  component `P_{j,t}`, acting on `capsuleShells D` at `P`.

## Main results

* `IsmFull.map f`, `Ind2At.map f`: isomorphisms of strips (processions) transport the (Ind2)-groups
  as group homomorphisms, and **`stripShells_map_smul`, `capsuleShells_map_smul`**: the transport
  of log-shells is equivariant. At `V^non` this holds **by construction**: `IsmFull.map` is
  *defined* as conjugation by the transport of log-shells (`ismOnMap`), so the equivariance is
  `coe_ismOnMap_apply` plus `Shell.map_symm_map`. The real inputs are `IsmOn.permCongr_mem` (WP-A1:
  the conjugate stays in `Ism`) and, at `V^arc`, `arcLogShellFunctor_map_smul` (WP-A2).

## Remark on the (Ind2)-group of `Main.lean`

`Main.lean` uses a *fixed* group `Ind2 D` (with the field-side `IsmV D v`), and `RawOutput`
(`Spec.lean`) asks this fixed group to act compatibly with *all* isomorphisms of processions.
This cannot hold for the genuine packets, for two reasons. First, `IsmV D v` does not commute with
`Aut(G_v)` (`LogShell/NonArch.lean`). Second, the copies of (Ind2) are attached to the labels `t`
of a capsule, and isomorphisms of processions permute the labels: an element acting on the
factor `t` only does not commute with a relabelling `t ↦ t'`. The natural object is the group
`Ind2At P` that depends on the input, with the transport `Ind2At.map`. WP-RAW must adapt
`RawOutput` accordingly (e.g. the multiradial representation as the orbit under
`Aut P × Ind2At P`, with `capsuleShells_map_smul` in place of `RawOutput.natural`).
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory

/-! ### Products over the capsules of a procession -/

namespace Procession

universe u v w

variable {C : Type u} [Category.{v} C] {n : ℕ}

/-- **The component isomorphism ending at the label `s`**: for `f : P ⟶ Q` with label bijection
`π` of the capsule `j`, the isomorphism `P_{j, π⁻¹ s} ≅ Q_{j,s}`. -/
def Hom.isoAt {P Q : Procession C n} (f : P ⟶ Q) (j : Fin n) (s : Fin (j + 1)) :
    P.obj j ((Hom.perm f j).symm s) ≅ Q.obj j s :=
  Hom.iso f j _ ≪≫ eqToIso (congrArg (Q.obj j) (Equiv.apply_symm_apply _ s))

theorem Hom.isoAt_id (P : Procession C n) (j : Fin n) (s : Fin (j + 1)) :
    (Hom.isoAt (𝟙 P) j s).hom =
      eqToHom (congrArg (P.obj j) (Equiv.apply_symm_apply (Hom.perm (𝟙 P) j) s)) :=
  Category.id_comp _

theorem Hom.comp_eqToHom_aux {P Q S : Procession C n} (f : P ⟶ Q) (g : Q ⟶ S) (j : Fin n)
    (t u s : Fin (j + 1)) (hu : Hom.perm f j t = u) (hs : Hom.perm g j u = s) :
    ((Hom.iso f j t).hom ≫ (Hom.iso g j (Hom.perm f j t)).hom) ≫
        eqToHom (congrArg (S.obj j) ((congrArg (Hom.perm g j) hu).trans hs)) =
      ((Hom.iso f j t).hom ≫ eqToHom (congrArg (Q.obj j) hu)) ≫
        ((Hom.iso g j u).hom ≫ eqToHom (congrArg (S.obj j) hs)) := by
  subst hu hs
  simp

theorem Hom.isoAt_comp {P Q S : Procession C n} (f : P ⟶ Q) (g : Q ⟶ S) (j : Fin n)
    (s : Fin (j + 1)) :
    (Hom.isoAt (f ≫ g) j s).hom =
      (Hom.isoAt f j ((Hom.perm g j).symm s)).hom ≫ (Hom.isoAt g j s).hom :=
  Hom.comp_eqToHom_aux f g j _ _ s (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)

theorem map_eqToHom_apply (P : Procession C n) (L : C ⥤ Type w) (j : Fin n)
    (x : ∀ t : Fin (j + 1), L.obj (P.obj j t)) {a b : Fin (j + 1)} (h : a = b) :
    L.map (eqToHom (congrArg (P.obj j) h)) (x a) = x b := by
  subst h
  simp

/-- **The product over the capsules**: for `L : C ⥤ Type`, `P ↦ ∏_{j, t} L(P_{j,t})`, functorial
in isomorphisms of processions (an isomorphism with label bijections `π_j` sends the factor `t`
of the capsule `j` to the factor `π_j t`). -/
def capsuleProd (L : C ⥤ Type w) : Procession C n ⥤ Type w where
  obj P := ∀ (j : Fin n) (t : Fin (j + 1)), L.obj (P.obj j t)
  map f := TypeCat.ofHom fun x j s => L.map (Hom.isoAt f j s).hom (x j _)
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro x
    funext j s
    change L.map (Hom.isoAt (𝟙 P) j s).hom (x j _) = x j s
    rw [Hom.isoAt_id]
    exact map_eqToHom_apply P L j (x j) (Equiv.apply_symm_apply (Hom.perm (𝟙 P) j) s)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    funext j s
    change L.map (Hom.isoAt (f ≫ g) j s).hom (x j _) =
      L.map (Hom.isoAt g j s).hom (L.map (Hom.isoAt f j _).hom (x j _))
    rw [← Functor.map_comp_apply]
    exact congrArg (fun φ => L.map φ (x j ((Hom.perm (f ≫ g) j).symm s))) (Hom.isoAt_comp f g j s)

theorem capsuleProd_map_apply (L : C ⥤ Type w) {P Q : Procession C n} (f : P ⟶ Q)
    (x : (capsuleProd L).obj P) (j : Fin n) (s : Fin (j + 1)) :
    (capsuleProd L).map f x j s = L.map (Hom.isoAt f j s).hom (x j ((Hom.perm f j).symm s)) :=
  rfl

end Procession

namespace LogShell

open NumberField Iut.Frobenioid Iut.Multiradial.Theater Iut.Multiradial.PrimeStrip

variable {D : InitialThetaData.{0}}

/-! ### The log-shells of a `D^⊢`-prime-strip at all places -/

variable (D) in
/-- **The mono-analytic log-shells of a `D^⊢`-prime-strip at all places** (IUT III, Proposition
1.2 (vii), (ix)): `P ↦ ∏_{v ∈ V^non} 𝓘(P_v) × ∏_{v ∈ V^arc} 𝓘(P_v)`, with `𝓘(P_v) ⊆ k∼(P_v)` at
`V^non` (`logShellFunctor'`) and the closed `π`-disc of `TM^⊢` at `V^arc` (`arcLogShellFunctor`);
a functor on the groupoid of `D^⊢`-prime-strips. -/
def stripShells : DVdashStrip D ⥤ Type where
  obj P := (logShellFunctor' D).obj P × ∀ v : Varc D, P.arcLogShell v
  map f := TypeCat.ofHom fun x =>
    ((logShellFunctor' D).map f x.1, fun v => (DVdashStrip.arcLogShellFunctor D v).map f (x.2 v))
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro x
    change ((logShellFunctor' D).map (𝟙 P) x.1,
      fun v => (DVdashStrip.arcLogShellFunctor D v).map (𝟙 P) (x.2 v)) = x
    refine Prod.ext ?_ (funext fun v => ?_)
    · exact Functor.map_id_apply (logShellFunctor' D) P x.1
    · exact Functor.map_id_apply (DVdashStrip.arcLogShellFunctor D v) P (x.2 v)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change ((logShellFunctor' D).map (f ≫ g) x.1,
      fun v => (DVdashStrip.arcLogShellFunctor D v).map (f ≫ g) (x.2 v)) =
      ((logShellFunctor' D).map g ((logShellFunctor' D).map f x.1),
        fun v => (DVdashStrip.arcLogShellFunctor D v).map g
          ((DVdashStrip.arcLogShellFunctor D v).map f (x.2 v)))
    refine Prod.ext ?_ (funext fun v => ?_)
    · exact Functor.map_comp_apply (logShellFunctor' D) f g x.1
    · exact Functor.map_comp_apply (DVdashStrip.arcLogShellFunctor D v) f g (x.2 v)

theorem stripShells_map_apply {P Q : DVdashStrip D} (f : P ⟶ Q) (x : (stripShells D).obj P) :
    (stripShells D).map f x =
      ((logShellFunctor' D).map f x.1,
        fun v => (DVdashStrip.arcLogShellFunctor D v).map f (x.2 v)) :=
  rfl

variable (D) in
/-- **The log-shells of the capsules of a procession** (IUT III, Theorem 3.11 (i)(a), the factors
of the tensor packets of Proposition 3.2): `P ↦ ∏_{j ≤ ℓ*} ∏_{t ≤ j} ∏_{v ∈ V} 𝓘(P_{j,t,v})`, a
functor on the input groupoid `Input D` (isomorphisms of processions, label permutations
included). -/
def capsuleShells : Input D ⥤ Type :=
  Procession.capsuleProd (stripShells D)

/-! ### The (Ind2)-indeterminacy of a strip -/

/-- **The local indeterminacies of a `D^⊢`-prime-strip** (IUT III, Proposition 1.2 (vi), (vii);
Theorem 3.11 (i), (Ind2)): `Ism(P_v)` at `v ∈ V^non` (`IsmOn`, built from `G_v`, natural in
`P`), and `ℤ/2` (the automorphism of order 2 of the closed `π`-disc) at `v ∈ V^arc`. -/
def IsmFull (P : DVdashStrip D) : Type :=
  IsmStrip P × (Varc D → Multiplicative (ZMod 2))

instance (P : DVdashStrip D) : Group (IsmFull P) :=
  inferInstanceAs (Group (IsmStrip P × (Varc D → Multiplicative (ZMod 2))))

instance (P : DVdashStrip D) : MulAction (IsmFull P) ((stripShells D).obj P) where
  smul β x := (β.1 • x.1, fun v => β.2 v • x.2 v)
  one_smul x := Prod.ext (one_smul _ x.1) (funext fun v => one_smul _ (x.2 v))
  mul_smul β γ x := Prod.ext (mul_smul β.1 γ.1 x.1) (funext fun v => mul_smul (β.2 v) (γ.2 v) _)

theorem ismFull_smul_def {P : DVdashStrip D} (β : IsmFull P) (x : (stripShells D).obj P) :
    β • x = (β.1 • x.1, fun v => β.2 v • x.2 v) := rfl

/-- `(Shell.mapEquivOfClass c).symm = Shell.mapEquivOfClass c.symm`. -/
theorem mapEquivOfClass_symm {v : Vnon D} {X Y : DVdashComp D v} (c : CatIsom X.C Y.C) :
    (Shell.mapEquivOfClass (A := logShellAct' (Gv D v)) c).symm =
      Shell.mapEquivOfClass (A := logShellAct' (Gv D v)) c.symm :=
  Equiv.ext fun _ => rfl

/-- Conjugation by `e : α ≃ β`, as an isomorphism of subgroups of permutations. -/
def permCongrSubgroup {α β : Type*} (e : α ≃ β) (H : Subgroup (Equiv.Perm α))
    (K : Subgroup (Equiv.Perm β)) (h₁ : ∀ φ ∈ H, e.permCongr φ ∈ K)
    (h₂ : ∀ ψ ∈ K, e.symm.permCongr ψ ∈ H) : H ≃* K where
  toFun φ := ⟨e.permCongr φ, h₁ _ φ.2⟩
  invFun ψ := ⟨e.symm.permCongr ψ, h₂ _ ψ.2⟩
  left_inv φ := Subtype.ext (Equiv.ext fun x => by simp)
  right_inv ψ := Subtype.ext (Equiv.ext fun x => by simp)
  map_mul' φ ψ := Subtype.ext (Equiv.ext fun x => by simp [Equiv.permCongr_apply])

/-- **Transport of `Ism(P_v)` along an isomorphism of constituents** (conjugation by the
transport of log-shells), a group isomorphism `IsmOn X ≃* IsmOn Y`. -/
def ismOnMap {v : Vnon D} {X Y : DVdashComp D v} (c : CatIsom X.C Y.C) :
    IsmOn X ≃* IsmOn Y :=
  permCongrSubgroup (Shell.mapEquivOfClass (A := logShellAct' (Gv D v)) c) (IsmOn X) (IsmOn Y)
    (fun _ h => IsmOn.permCongr_mem c h) (fun _ h => by
      rw [mapEquivOfClass_symm]
      exact IsmOn.permCongr_mem c.symm h)

theorem coe_ismOnMap_apply {v : Vnon D} {X Y : DVdashComp D v} (c : CatIsom X.C Y.C)
    (φ : IsmOn X) (x : LogShellV' Y) :
    ((ismOnMap c φ : IsmOn Y) : Equiv.Perm (LogShellV' Y)) x =
      Shell.map c ((φ : Equiv.Perm (LogShellV' X)) (Shell.map c.symm x)) := rfl

/-- **Transport of the local indeterminacies along an isomorphism of `D^⊢`-prime-strips.** -/
def IsmFull.map {P Q : DVdashStrip D} (f : P ⟶ Q) : IsmFull P ≃* IsmFull Q :=
  MulEquiv.prodCongr (MulEquiv.piCongrRight fun v => ismOnMap ((f : P.IsoClass Q).1 v))
    (MulEquiv.refl _)

/-- **The transport of log-shells is (Ind2)-equivariant**: for an isomorphism `f : P ⟶ Q` of
`D^⊢`-prime-strips, `f_*(β · x) = f_*(β) · f_*(x)`.

At `V^non` this holds **by construction**: `IsmFull.map` (`ismOnMap`) is defined as conjugation by
the transport of log-shells, so the proof is `coe_ismOnMap_apply` plus `Shell.map_symm_map`. The real
input is `IsmOn.permCongr_mem` (WP-A1: the conjugate stays in `Ism`). At `V^arc` the input is
`DVdashStrip.arcLogShellFunctor_map_smul` (WP-A2). -/
theorem stripShells_map_smul {P Q : DVdashStrip D} (f : P ⟶ Q) (β : IsmFull P)
    (x : (stripShells D).obj P) :
    (stripShells D).map f (β • x) = IsmFull.map f β • (stripShells D).map f x := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · change Shell.map ((f : P.IsoClass Q).1 v)
        (((β.1 v : IsmOn (P.non.comp v)) : Equiv.Perm (LogShellV' (P.non.comp v))) (x.1 v)) =
      ((ismOnMap ((f : P.IsoClass Q).1 v) (β.1 v) : IsmOn (Q.non.comp v)) :
        Equiv.Perm (LogShellV' (Q.non.comp v))) (Shell.map ((f : P.IsoClass Q).1 v) (x.1 v))
    rw [coe_ismOnMap_apply, Shell.map_symm_map]
  · exact DVdashStrip.arcLogShellFunctor_map_smul v f (β.2 v) (x.2 v)

/-! ### The (Ind2)-indeterminacy of a procession -/

/-- **The (Ind2)-group of an input procession** (IUT III, Theorem 3.11 (i), (Ind2)): independent
copies of the local indeterminacies `IsmFull P_{j,t}`, one for every component `P_{j,t}` of every
capsule, acting on the corresponding factor. -/
def Ind2At (P : Input D) : Type :=
  ∀ (j : Fin (lstar D + 1)) (t : Fin (j + 1)), IsmFull (P.obj j t)

instance (P : Input D) : Group (Ind2At P) :=
  inferInstanceAs (Group (∀ (j : Fin (lstar D + 1)) (t : Fin (j + 1)), IsmFull (P.obj j t)))

/-- The action of `Ind2At P` on the log-shells of the capsules: the copy at `P_{j,t}` acts on the
factor `t` of the capsule `j`. -/
def Ind2At.act {P : Input D} (β : Ind2At P) (x : (capsuleShells D).obj P) :
    (capsuleShells D).obj P :=
  fun j t => (β j t : IsmFull (P.obj j t)) • (x j t : (stripShells D).obj (P.obj j t))

instance (P : Input D) : MulAction (Ind2At P) ((capsuleShells D).obj P) where
  smul := Ind2At.act
  one_smul x := funext fun j => funext fun t => by
    change (1 : IsmFull (P.obj j t)) • (x j t : (stripShells D).obj (P.obj j t)) = x j t
    exact one_smul _ _
  mul_smul β γ x := funext fun j => funext fun t => by
    change (β j t * γ j t : IsmFull (P.obj j t)) • (x j t : (stripShells D).obj (P.obj j t)) =
      β j t • γ j t • (x j t : (stripShells D).obj (P.obj j t))
    exact mul_smul _ _ _

theorem ind2At_smul_apply {P : Input D} (β : Ind2At P) (x : (capsuleShells D).obj P)
    (j : Fin (lstar D + 1)) (t : Fin (j + 1)) :
    (β • x) j t = (β j t : IsmFull (P.obj j t)) • (x j t : (stripShells D).obj (P.obj j t)) :=
  rfl

/-- **Transport of the (Ind2)-group along an isomorphism of processions**: the copy at the
component `P_{j, π⁻¹ s}` goes to the copy at `Q_{j,s}`. -/
def Ind2At.map {P Q : Input D} (f : P ⟶ Q) : Ind2At P →* Ind2At Q where
  toFun β j s := IsmFull.map (Procession.Hom.isoAt f j s).hom (β j _)
  map_one' := funext fun _ => funext fun _ => map_one (IsmFull.map _)
  map_mul' β γ := funext fun _ => funext fun _ => map_mul (IsmFull.map _) (β _ _) (γ _ _)

/-- **The transport of the log-shells of the capsules is (Ind2)-equivariant**: for an
isomorphism `f : P ⟶ Q` of input processions, `f_*(β · x) = f_*(β) · f_*(x)`.

At `V^non` this holds **by construction** (see `stripShells_map_smul`): `Ind2At.map` is defined via
conjugation by the transport of log-shells. The real inputs are `IsmOn.permCongr_mem` (WP-A1) and,
at `V^arc`, `arcLogShellFunctor_map_smul` (WP-A2). -/
theorem capsuleShells_map_smul {P Q : Input D} (f : P ⟶ Q) (β : Ind2At P)
    (x : (capsuleShells D).obj P) :
    (capsuleShells D).map f (β • x) = Ind2At.map f β • (capsuleShells D).map f x :=
  funext fun j => funext fun s => by
    change (stripShells D).map (Procession.Hom.isoAt f j s).hom
        ((β j ((Procession.Hom.perm f j).symm s) : IsmFull _) •
          (x j ((Procession.Hom.perm f j).symm s) : (stripShells D).obj _)) =
      (IsmFull.map (Procession.Hom.isoAt f j s).hom (β j ((Procession.Hom.perm f j).symm s)) :
          IsmFull _) •
        ((stripShells D).map (Procession.Hom.isoAt f j s).hom
          (x j ((Procession.Hom.perm f j).symm s)) : (stripShells D).obj _)
    exact stripShells_map_smul _ _ _

end LogShell

end Iut.Multiradial

end
