/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.Transport
import Iut.Frobenioid.OrbitMap

/-!
# Model Frobenioids over a category equivalent to their base (WP-L)

A model Frobenioid ([FrdI], Theorem 5.2) over a base `D` can be rebuilt over any category `D'`
equivalent to `D`: pull the divisor monoid `Φ`, the rational functions `B` and `Div_B` back along
the functor `E : D' ⥤ D` of an equivalence (`DivMonoid.comap`, `GrpOn.comap`, `DivHom.comap` of
`Iut/Frobenioid/OrbitMap.lean`). The log-link of IUT III, Definition 1.1 uses this: the
Frobenioid `log(†F_v)` is constructed over the base `†D_v` of the given `F`-prime-strip
(Proposition 1.2 (i): the log-link does not change the `D`-prime-strip).

## Main definitions and results

* `isFSM_functor_map`: the functor of an equivalence maps FSM-morphisms to FSM-morphisms;
* `FrobCat.rebase E Φ B divB`: the model Frobenioid of the pulled-back data, over `D'`
  (`FrobCat.rebase_D`: its base is `D'`, on the nose);
* `FrobCat.rebaseIso E Φ B divB`: the isomorphism with the model Frobenioid over `D`, whose
  base equivalence is `E` (`FrobCat.rebaseIso_D`).
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory Iut.Frobenioid

section Rebase

variable {D' D : Type} [Category.{0} D'] [Category.{0} D] (E : D' ≌ D)

/-- **The functor of an equivalence maps FSM-morphisms to FSM-morphisms** (monomorphisms are
preserved by equivalences; fibrewise surjectivity is transported through the inverse). -/
theorem isFSM_functor_map {A B : D'} (f : A ⟶ B) (hf : IsFSM f) : IsFSM (E.functor.map f) := by
  haveI := hf.1
  refine ⟨E.functor.map_mono f, fun Z γ => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : E.inverse.obj (E.functor.obj B) ⟶ B, u = E.unitInv.app B := ⟨_, rfl⟩
  have hFu : E.functor.map u = E.counit.app (E.functor.obj B) := by
    rw [hu]
    exact (E.counit_app_functor B).symm
  obtain ⟨Y, δB, δX, h⟩ := hf.2 (E.inverse.map γ ≫ u)
  refine ⟨E.functor.obj Y, E.functor.map δB, E.functor.map δX ≫ E.counit.app Z, ?_⟩
  have key : E.functor.map (E.inverse.map γ) ≫ E.functor.map u = E.counit.app Z ≫ γ := by
    rw [hFu]
    exact E.counit.naturality γ
  have h' := congrArg E.functor.map h
  simp only [Functor.map_comp] at h'
  rw [h', key]
  exact (Category.assoc _ _ _).symm

variable (Φ : DivMonoid.{0} D) (B : GrpOn.{0} D) (divB : DivHom B Φ.toGrpOn)

/-- **The model Frobenioid rebuilt over `D'`**: the model Frobenioid of `Φ ∘ E`, `B ∘ E`,
`Div_B ∘ E` for an equivalence `E : D' ≌ D` (its base is `D'`). -/
def FrobCat.rebase : FrobCat :=
  FrobCat.ofModel
    (Model (Φ.comap E.functor (isFSM_functor_map E)) (B.comap E.functor (isFSM_functor_map E))
      (divB.comap E.functor (isFSM_functor_map E)))
    (Model.toElem (Φ.comap E.functor (isFSM_functor_map E))
      (B.comap E.functor (isFSM_functor_map E)) (divB.comap E.functor (isFSM_functor_map E)))

/-- The base of the rebuilt Frobenioid is `D'`. -/
@[simp] theorem FrobCat.rebase_D : (FrobCat.rebase E Φ B divB).D = Cat.of D' := rfl

/-- The pull-back along the counit `ε_A : E(E⁻¹ A) ⟶ A` is bijective. -/
theorem pb_counit_bijective (B : GrpOn.{0} D) (A : D) :
    Function.Bijective (B.pb (E.counit.app A)) :=
  B.pb_bijective_of_fsm _ (isFSM_of_isIso _)

/-- `ε^* : B(A) ≅ B(E(E⁻¹ A))`. -/
def pbCounit (B : GrpOn.{0} D) (A : D) : B.obj A ≃+ B.obj (E.functor.obj (E.inverse.obj A)) :=
  AddEquiv.ofBijective (B.pb (E.counit.app A)) (pb_counit_bijective E B A)

theorem pbCounit_apply (B : GrpOn.{0} D) (A : D) (x : B.obj A) :
    pbCounit E B A x = B.pb (E.counit.app A) x := rfl

/-- `ε⁻¹^* ∘ ε^* = id`. -/
theorem pb_counitInv_pb_counit (B : GrpOn.{0} D) (A : D) (x : B.obj A) :
    B.pb (E.counitInv.app A) (B.pb (E.counit.app A) x) = x := by
  refine (B.pb_comp _ _ x).symm.trans ?_
  erw [E.counitIso_inv_hom_id_app]
  exact B.pb_id _ x

/-- Naturality of `ε^*`. -/
theorem pb_counit_natural (B : GrpOn.{0} D) {A A' : D} (f : A ⟶ A') (x : B.obj A') :
    B.pb (E.counit.app A) (B.pb f x) =
      B.pb (E.functor.map (E.inverse.map f)) (B.pb (E.counit.app A') x) := by
  refine (B.pb_comp _ _ x).symm.trans (Eq.trans ?_ (B.pb_comp _ _ x))
  exact congrArg (fun g => B.pb g x) (E.counit.naturality f).symm

/-- The triangle identity, pulled back: `(E η_A)^* ∘ ε_{E A}^* = id`. -/
theorem pb_unit_pb_counit (B : GrpOn.{0} D) (A : D') (x : B.obj (E.functor.obj A)) :
    B.pb (E.functor.map (E.unit.app A)) (B.pb (E.counit.app (E.functor.obj A)) x) = x := by
  refine (B.pb_comp _ _ x).symm.trans ?_
  erw [E.functor_unit_comp]
  exact B.pb_id _ x

/-- **The rebuilt Frobenioid is isomorphic to the model Frobenioid over `D`**, with base
equivalence `E` (identity on divisors and rational functions; `ε^*` in the other direction). -/
def FrobCat.rebaseIso :
    (FrobCat.rebase E Φ B divB).Iso (FrobCat.ofModel (Model Φ B divB) (Model.toElem Φ B divB)) :=
  FrobCat.Iso.ofTransport E (fun _ => AddEquiv.refl _) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
    (fun _ => AddMonoidHom.id _) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun A => pbCounit E Φ.toGrpOn A)
    (fun A x => ⟨fun hx => Φ.pb_mem _ hx, fun hx => by
      have := Φ.pb_mem (E.counitInv.app A) hx
      have h2 : Φ.pb (E.counitInv.app A) (pbCounit E Φ.toGrpOn A x) = x :=
        pb_counitInv_pb_counit E Φ.toGrpOn A x
      exact (congrArg (· ∈ Φ.pos A) h2).mp this⟩)
    (fun f x => pb_counit_natural E Φ.toGrpOn f x)
    (fun A => (pbCounit E B A).toAddMonoidHom)
    (fun f u => pb_counit_natural E B f u)
    (fun A u => divB.natural (E.counit.app A) u)
    (fun A x => pb_unit_pb_counit E Φ.toGrpOn A x)
    (fun A u => pb_unit_pb_counit E B A u)
    (fun A x => pb_counitInv_pb_counit E Φ.toGrpOn A x)
    (fun A u => pb_counitInv_pb_counit E B A u)

/-- The base equivalence of `FrobCat.rebaseIso` is `E`. -/
theorem FrobCat.rebaseIso_D : (FrobCat.rebaseIso E Φ B divB).D = E := rfl

end Rebase

end PrimeStrip

end Multiradial

end Iut
