/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.IsoClass
import Iut.Multiradial.Theater.Global

/-!
# The groupoid of `D^⊚`s (IUT I, Definition 4.1 (v), §0)

A `D^⊚` is a category equivalent to `D^⊚ = B(C̲_K)⁰` (`Theater.DCircCat`), and an isomorphism of
`D^⊚`s is an isomorphism of categories in the sense of IUT I, §0: a class of equivalences up to
natural isomorphism (`PrimeStrip.CatIsom`). This file makes `DCircCat D` a groupoid, so that
functors of a `D^⊚` (the global data (c) of IUT III, Theorem 3.11 (i), `Global/Mod.lean`) and the
input groupoid of the multiradial algorithm (`Main.lean`) can be stated.

The groupoid laws of `CatIsom` are proved here directly (with the same proofs as for the
`D⊢`-strips in `Main.lean`) to avoid an import of `Main.lean`.
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory Iut.Multiradial.PrimeStrip

variable {D : InitialThetaData.{0}}

/-- **The groupoid of `D^⊚`s** (IUT I, Definition 4.1 (v), with the isomorphisms of IUT I, §0:
classes of equivalences of categories). -/
instance DCircCat.groupoid : Groupoid (DCircCat D) where
  Hom A B := CatIsom A.C B.C
  id A := CatIsom.refl A.C
  comp a b := a.trans b
  id_comp a := by
    obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
    change CatIsom.mk ((CategoryTheory.Equivalence.refl).trans e) = CatIsom.mk e
    exact CatIsom.mk_eq_mk.2 ⟨Functor.leftUnitor e.functor⟩
  comp_id a := by
    obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
    change CatIsom.mk (e.trans (CategoryTheory.Equivalence.refl)) = CatIsom.mk e
    exact CatIsom.mk_eq_mk.2 ⟨Functor.rightUnitor e.functor⟩
  assoc a b c := by
    obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
    obtain ⟨f, rfl⟩ := CatIsom.mk_surjective b
    obtain ⟨g, rfl⟩ := CatIsom.mk_surjective c
    change CatIsom.mk ((e.trans f).trans g) = CatIsom.mk (e.trans (f.trans g))
    exact CatIsom.mk_eq_mk.2 ⟨Functor.associator e.functor f.functor g.functor⟩
  inv a := a.symm
  inv_comp a := by
    obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
    change CatIsom.mk (e.symm.trans e) = CatIsom.mk (CategoryTheory.Equivalence.refl)
    exact CatIsom.mk_eq_mk.2 ⟨e.counitIso⟩
  comp_inv a := by
    obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
    change CatIsom.mk (e.trans e.symm) = CatIsom.mk (CategoryTheory.Equivalence.refl)
    exact CatIsom.mk_eq_mk.2 ⟨e.unitIso.symm⟩

lemma DCircCat.hom_def (A B : DCircCat D) : (A ⟶ B) = CatIsom A.C B.C := rfl

lemma DCircCat.id_def (A : DCircCat D) : 𝟙 A = CatIsom.refl A.C := rfl

lemma DCircCat.comp_def {A B E : DCircCat D} (a : A ⟶ B) (b : B ⟶ E) :
    a ≫ b = CatIsom.trans (C := A.C) (E := B.C) a b := rfl

/-- Any two `D^⊚`s are isomorphic. -/
lemma DCircCat.nonempty_hom (A B : DCircCat D) : Nonempty (A ⟶ B) :=
  ⟨CatIsom.mk (DCircCat.nonempty_equiv A B).some⟩

end Iut.Multiradial.Theater
