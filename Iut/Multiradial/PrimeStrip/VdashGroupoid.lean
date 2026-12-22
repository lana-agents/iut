/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.RlfClass

/-!
# The groupoid of `D⊢`-prime-strips

IUT I, Definition 4.1 (iii), (iv), with isomorphisms in the sense of IUT I, §0: classes of
equivalences of the constituents `B(G_v)⁰` at `V^non` (`CatIsom`) and isomorphisms in `TM^⊢` at
`V^arc` (`DVdashStrip.IsoClass`). The laws of `CatIsom` and of `TMVdash.Iso` are proved here.

Moved out of `Iut/Multiradial/Main.lean` (MR30 Phase I skeleton) so that the constructions of the
output of Theorem 3.11, which are functors on this groupoid (`ArcLogShell.lean`, WP-A2 of
`Plans/MR30Phase1.md`), can be imported by `Main.lean`.
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory NumberField

namespace PrimeStrip

section CatIsomLaws

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]
  {F : Type u₃} [Category.{v₃} F] {G : Type u₄} [Category.{v₄} G]

theorem CatIsom.refl_trans (a : CatIsom C E) : (CatIsom.refl C).trans a = a := by
  obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
  change CatIsom.mk ((CategoryTheory.Equivalence.refl : C ≌ C).trans e) = CatIsom.mk e
  exact CatIsom.mk_eq_mk.2 ⟨Functor.leftUnitor e.functor⟩

theorem CatIsom.trans_refl (a : CatIsom C E) : a.trans (CatIsom.refl E) = a := by
  obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
  change CatIsom.mk (e.trans (CategoryTheory.Equivalence.refl : E ≌ E)) = CatIsom.mk e
  exact CatIsom.mk_eq_mk.2 ⟨Functor.rightUnitor e.functor⟩

theorem CatIsom.trans_assoc (a : CatIsom C E) (b : CatIsom E F) (c : CatIsom F G) :
    (a.trans b).trans c = a.trans (b.trans c) := by
  obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
  obtain ⟨f, rfl⟩ := CatIsom.mk_surjective b
  obtain ⟨g, rfl⟩ := CatIsom.mk_surjective c
  change CatIsom.mk ((e.trans f).trans g) = CatIsom.mk (e.trans (f.trans g))
  exact CatIsom.mk_eq_mk.2 ⟨Functor.associator e.functor f.functor g.functor⟩

theorem CatIsom.trans_symm (a : CatIsom C E) : a.trans a.symm = CatIsom.refl C := by
  obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
  change CatIsom.mk (e.trans e.symm) = CatIsom.mk (CategoryTheory.Equivalence.refl : C ≌ C)
  exact CatIsom.mk_eq_mk.2 ⟨e.unitIso.symm⟩

theorem CatIsom.symm_trans (a : CatIsom C E) : a.symm.trans a = CatIsom.refl E := by
  obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
  change CatIsom.mk (e.symm.trans e) = CatIsom.mk (CategoryTheory.Equivalence.refl : E ≌ E)
  exact CatIsom.mk_eq_mk.2 ⟨e.counitIso⟩

end CatIsomLaws

namespace TMVdash.Iso

variable {X Y Z W : TMVdash}

theorem refl_trans (f : X.Iso Y) : (refl X).trans f = f :=
  ext' fun _ => rfl

theorem trans_refl (f : X.Iso Y) : f.trans (refl Y) = f :=
  ext' fun _ => rfl

theorem trans_assoc (f : X.Iso Y) (g : Y.Iso Z) (h : Z.Iso W) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  ext' fun _ => rfl

theorem trans_symm (f : X.Iso Y) : f.trans f.symm = refl X :=
  ext' fun x => f.e.symm_apply_apply x

theorem symm_trans (f : X.Iso Y) : f.symm.trans f = refl Y :=
  ext' fun y => f.e.apply_symm_apply y

end TMVdash.Iso

variable {D : InitialThetaData.{0}}

namespace DVdashStrip.IsoClass

/-- The identity class of a `D⊢`-prime-strip. -/
def refl (P : DVdashStrip D) : P.IsoClass P :=
  (fun _ => CatIsom.refl _, fun _ => TMVdash.Iso.refl _)

/-- The composite of classes of isomorphisms of `D⊢`-prime-strips. -/
def trans {P Q R : DVdashStrip D} (a : P.IsoClass Q) (b : Q.IsoClass R) : P.IsoClass R :=
  (fun v => (a.1 v).trans (b.1 v), fun v => (a.2 v).trans (b.2 v))

/-- The inverse class. -/
def symm {P Q : DVdashStrip D} (a : P.IsoClass Q) : Q.IsoClass P :=
  (fun v => (a.1 v).symm, fun v => (a.2 v).symm)

theorem refl_trans {P Q : DVdashStrip D} (a : P.IsoClass Q) : (refl P).trans a = a :=
  Prod.ext (funext fun v => CatIsom.refl_trans (a.1 v))
    (funext fun v => TMVdash.Iso.refl_trans (a.2 v))

theorem trans_refl {P Q : DVdashStrip D} (a : P.IsoClass Q) : a.trans (refl Q) = a :=
  Prod.ext (funext fun v => CatIsom.trans_refl (a.1 v))
    (funext fun v => TMVdash.Iso.trans_refl (a.2 v))

theorem trans_assoc {P Q R S : DVdashStrip D} (a : P.IsoClass Q) (b : Q.IsoClass R)
    (c : R.IsoClass S) : (a.trans b).trans c = a.trans (b.trans c) :=
  Prod.ext (funext fun v => CatIsom.trans_assoc (a.1 v) (b.1 v) (c.1 v))
    (funext fun v => TMVdash.Iso.trans_assoc (a.2 v) (b.2 v) (c.2 v))

theorem trans_symm {P Q : DVdashStrip D} (a : P.IsoClass Q) : a.trans a.symm = refl P :=
  Prod.ext (funext fun v => CatIsom.trans_symm (a.1 v))
    (funext fun v => TMVdash.Iso.trans_symm (a.2 v))

theorem symm_trans {P Q : DVdashStrip D} (a : P.IsoClass Q) : a.symm.trans a = refl Q :=
  Prod.ext (funext fun v => CatIsom.symm_trans (a.1 v))
    (funext fun v => TMVdash.Iso.symm_trans (a.2 v))

end DVdashStrip.IsoClass

/-- **The groupoid of `D⊢`-prime-strips** (IUT I, Definition 4.1 (iii), (iv)): isomorphisms in
the sense of IUT I, §0, i.e. classes of equivalences of the constituents `B(G_v)⁰` at `V^non`
(`CatIsom`) and isomorphisms of the `TM^⊢`-objects at `V^arc` (`DVdashStrip.IsoClass`).
Caveat H5: at `V^arc` the `D_v` is the fixed torus `E_{Λ₀}`, not the orbispace of `E_v`. -/
instance DVdashStrip.groupoid : Groupoid (DVdashStrip D) where
  Hom P Q := P.IsoClass Q
  id := DVdashStrip.IsoClass.refl
  comp := DVdashStrip.IsoClass.trans
  id_comp := DVdashStrip.IsoClass.refl_trans
  comp_id := DVdashStrip.IsoClass.trans_refl
  assoc := DVdashStrip.IsoClass.trans_assoc
  inv := DVdashStrip.IsoClass.symm
  inv_comp := DVdashStrip.IsoClass.symm_trans
  comp_inv := DVdashStrip.IsoClass.trans_symm

end PrimeStrip

end Iut.Multiradial

end
