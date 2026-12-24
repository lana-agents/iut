/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.ModelAutRigid

/-!
# From the divisor monoid to the rational functions (WP-H2d)

IUT I, Corollary 5.3 (iv), proof (`references/iut1.txt`, l.8855–8895): for `α` over the identity
of `D_v`, it suffices that `α` induces the identity on the rational function and divisor monoids
(`ModelAut.rel_refl_of_fixes`). IUT treats the rational functions first (Kummer theory with the
cyclotomic rigidity of [EtTh], Proposition 5.5 / Theorem 5.6) and the divisors second.

This file prepares the other order for an arbitrary model Frobenioid `Model Φ B divB`. An
automorphism `h` over the identity (through `β`) induces on `B(X_D)` the additive map
`θ_X = ε_X^* ∘ F^birat` (`ModelAut.thetaB`), with `F = h.C.functor` and `ε_X : X_D ≅ F(X)_D`.

* `thetaB_pb`: `θ` is natural for all morphisms of Frobenius degree `1`. In particular `θ` on the
  zero objects (`thetaZ`) is a natural endomorphism of the functor `B` on `D` (`thetaZ_pb`, for
  *all* base morphisms).
* `thetaB_eq_thetaZ`: `θ_X` depends only on `X_D`.
* `divB_thetaZ`: if `h` fixes the divisor monoid (`FixesDiv h β`), then `θ` preserves divisors
  (`div ∘ θ = div`).
* `fixesRat_of_thetaZ`: `θ = id` on zero objects implies `FixesRat h β`.
* **`modelFrob_autRigid_of_fixesDiv`**: if every automorphism over the identity fixes the
  divisor monoid, and every natural divisor-preserving endomorphism of `B` is the identity (for
  `FieldPrimes.data` this is `FieldPrimes.eq_self_of_kummer`, from `KummerInputs`), then
  `(modelFrob Φ B divB).AutRigid`.

All statements are formal consequences of the model structure ([FrdI], Theorem 5.2); none is a
statement about IUT's `F_v` by itself.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory Iut.Frobenioid

variable {D : Type} [Category.{0} D] {Φ : DivMonoid.{0} D} {B : GrpOn.{0} D}
  {divB : DivHom B Φ.toGrpOn}

namespace ModelAut

variable (h : (modelFrob Φ B divB).Iso (modelFrob Φ B divB))
  (β : h.D.functor ≅ 𝟭 (modelFrob Φ B divB).D)

/-- `F^birat` on `B(X_D)` for `F = h.C.functor`. -/
abbrev mU {X : Model Φ B divB} (c : B.obj X.base) : B.obj ((autF h).obj X).base :=
  Model.mapUnit (autF h) (autF_hpre h β) c

/-- **Naturality of `F^birat` for morphisms of Frobenius degree `1`** (not only pre-steps; the
proof of `Model.mapUnit_pb` uses only the degrees). -/
lemma mU_pb {X Y : Model Φ B divB} (φ : X ⟶ Y) (hφ : φ.deg = 1) (c : B.obj Y.base) :
    mU h β (B.pb φ.base c) = B.pb ((autF h).map φ).base (mU h β c) := by
  have hφ' : ((autF h).map φ).deg = 1 := (autF_map_deg h φ).trans hφ
  have e := congrArg (Model.biratFunctor (autF h) fun _ _ φ hh => (autF_hpre h β φ).1 hh).map
    (Model.toBirat_comp_birUnit φ hφ c)
  rw [Functor.map_comp, Functor.map_comp, Model.biratFunctor_map_toBirat,
    Model.map_birUnit' (autF h) (autF_hpre h β) (autF_hbe h β),
    Model.map_birUnit' (autF h) (autF_hpre h β) (autF_hbe h β)] at e
  have eu := congrArg Model.BHom.u e
  change B.pb ((autF h).map φ).base (mU h β c) + ((1 : ℕ+) : ℕ) • ((autF h).map φ).u =
    B.pb (𝟙 _) ((autF h).map φ).u + (((autF h).map φ).deg : ℕ) • mU h β (B.pb φ.base c) at eu
  rw [hφ', GrpOn.pb_id', PNat.one_coe, one_smul, one_smul, add_comm] at eu
  exact (add_left_cancel eu).symm

/-- **`θ_X = ε_X^* ∘ F^birat`** on `B(X_D)`. -/
def thetaB (X : Model Φ B divB) : B.obj X.base →+ B.obj X.base :=
  (B.pb (eps h β X).hom).comp (Model.mapUnitHom (autF h) (autF_hpre h β) (autF_hbe h β) X)

lemma thetaB_apply (X : Model Φ B divB) (c : B.obj X.base) :
    thetaB h β X c = B.pb (eps h β X).hom (mU h β c) := rfl

/-- `θ` is natural for morphisms of Frobenius degree `1`. -/
lemma thetaB_pb {X Y : Model Φ B divB} (φ : X ⟶ Y) (hφ : φ.deg = 1) (c : B.obj Y.base) :
    thetaB h β X (B.pb φ.base c) = B.pb φ.base (thetaB h β Y c) := by
  rw [thetaB_apply, thetaB_apply, mU_pb h β φ hφ, autF_map_base h β φ, ← GrpOn.pb_comp',
    ← GrpOn.pb_comp']
  congr 1
  simp

/-- The morphism `(1, f, 0, 0)` between objects with divisor `0`. -/
def liftZ {A A' : D} (f : A ⟶ A') :
    Model.zeroObj Φ B divB A ⟶ Model.zeroObj Φ B divB A' :=
  Model.mk1 f 0 (Φ.pos A).zero_mem 0 (by
    change (0 : Φ.obj A) + 0 = Φ.pb f 0 + divB.app A 0
    simp)

/-- `θ` on the objects with divisor `0`. -/
abbrev thetaZ (A : D) : B.obj A →+ B.obj A := thetaB h β (Model.zeroObj Φ B divB A)

/-- **`θ` on zero objects is natural for all base morphisms.** -/
lemma thetaZ_pb {A A' : D} (f : A ⟶ A') (c : B.obj A') :
    thetaZ h β A (B.pb f c) = B.pb f (thetaZ h β A' c) :=
  thetaB_pb h β (liftZ f) rfl c

/-- `θ_X` depends only on `X_D`: compare `X` and the zero object through `(X_D, −q)`, where
`X.α = p − q` with `p, q` effective. -/
lemma thetaB_eq_thetaZ (X : Model Φ B divB) (c : B.obj X.base) :
    thetaB h β X c = thetaZ h β X.base c := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Φ.generating X.α
  let W : Model Φ B divB := ⟨X.base, -q⟩
  let φ₁ : W ⟶ X := Model.mk1 (𝟙 X.base) p hp 0 (by
    change -q + p = Φ.pb (𝟙 X.base) X.α + divB.app X.base 0
    rw [GrpOn.pb_id', map_zero, hpq]; abel)
  let φ₂ : W ⟶ Model.zeroObj Φ B divB X.base := Model.mk1 (𝟙 X.base) q hq 0 (by
    change -q + q = Φ.pb (𝟙 X.base) 0 + divB.app X.base 0
    simp)
  have e1 := thetaB_pb h β φ₁ rfl c
  have e2 := thetaB_pb h β φ₂ rfl c
  change thetaB h β W (B.pb (𝟙 _) c) = B.pb (𝟙 _) (thetaB h β X c) at e1
  change thetaB h β W (B.pb (𝟙 _) c) = B.pb (𝟙 _) (thetaZ h β X.base c) at e2
  rw [GrpOn.pb_id', GrpOn.pb_id'] at e1 e2
  exact e1.symm.trans e2

/-- **The divisor of `F^birat(b)`**: `Div(F^birat b) = P(F X ≅ h_D X)^* φ_h(Div b)` on the zero
object `X = (A, 0)` (the computation of `fixesDiv_divB`, before using `FixesRat`). -/
lemma divB_mU (A : D) (b : B.obj A) :
    divB.app _ (mU h β (X := Model.zeroObj Φ B divB A) b) =
      Φ.pb (cP h (Model.zeroObj Φ B divB A)).base (h.phi A (divB.app A b)) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Φ.generating (divB.app A b)
  let X : Model Φ B divB := ⟨A, 0⟩
  let Y : Model Φ B divB := ⟨A, q⟩
  let s : X ⟶ Y := Model.mk1 (𝟙 A) p hp b (by
    change (0 : Φ.obj A) + p = Φ.pb (𝟙 A) q + divB.app A b
    rw [GrpOn.pb_id', hpq]; abel)
  let t : X ⟶ Y := Model.mk1 (𝟙 A) q hq 0 (by
    change (0 : Φ.obj A) + q = Φ.pb (𝟙 A) q + divB.app A 0
    rw [GrpOn.pb_id', map_zero]; abel)
  have hs : IsPreStep (Model.toElem Φ B divB) s := ⟨rfl, inferInstanceAs (IsIso (𝟙 A))⟩
  have ht : IsPreStep (Model.toElem Φ B divB) t := ⟨rfl, inferInstanceAs (IsIso (𝟙 A))⟩
  have hu := Model.mapUnit_u_sub (autF h) (autF_hpre h β) (autF_hbe h β) hs ht rfl
  have hb : ((autF h).map s).base = ((autF h).map t).base := by
    rw [autF_map_base h β s, autF_map_base h β t]; rfl
  have r1 := ((autF h).map s).rel
  have r2 := ((autF h).map t).rel
  rw [autF_map_deg, autF_map_div, hb] at r1
  rw [autF_map_deg, autF_map_div] at r2
  change ((1 : ℕ+) : ℕ) • _ + Φ.pb (cP h X).base (h.phi A p) = _ + _ at r1
  change ((1 : ℕ+) : ℕ) • _ + Φ.pb (cP h X).base (h.phi A q) = _ + _ at r2
  have e1 : Φ.pb (cP h X).base (h.phi A (divB.app A b)) =
      divB.app _ (((autF h).map s).u - ((autF h).map t).u) := by
    have k1 : h.phi A (p - q) = h.phi A p - h.phi A q := map_sub _ _ _
    have k2 : Φ.pb (cP h X).base (h.phi A p - h.phi A q) =
        Φ.pb (cP h X).base (h.phi A p) - Φ.pb (cP h X).base (h.phi A q) := map_sub _ _ _
    have k3 : divB.app ((autF h).obj X).base (((autF h).map s).u - ((autF h).map t).u) =
        divB.app ((autF h).obj X).base ((autF h).map s).u -
          divB.app ((autF h).obj X).base ((autF h).map t).u := map_sub _ _ _
    rw [hpq, k1, k2, k3]
    exact (add_sub_add_left_eq_sub _ _ _).symm.trans
      ((congrArg₂ (· - ·) r1 r2).trans (add_sub_add_left_eq_sub _ _ _))
  have e2 : ((autF h).map s).u - ((autF h).map t).u = mU h β (X := X) b := by
    rw [← hu]
    change Model.mapUnit (autF h) (autF_hpre h β) (b - 0) = _
    rw [sub_zero]
  rw [e2] at e1
  exact e1.symm

variable {h β}

/-- **If `h` fixes the divisor monoid, `θ` preserves divisors.** -/
lemma divB_thetaZ (hphi : FixesDiv h β) (A : D) (b : B.obj A) :
    divB.app A (thetaZ h β A b) = divB.app A b := by
  rw [thetaB_apply, divB.natural, divB_mU, hphi]
  have : (eps h β (Model.zeroObj Φ B divB A)).hom ≫
      (cP h (Model.zeroObj Φ B divB A)).base ≫ β.hom.app A = 𝟙 _ := by
    have e := (eps h β (Model.zeroObj Φ B divB A)).hom_inv_id
    rw [eps_inv] at e
    exact e
  calc _ = Φ.pb ((eps h β (Model.zeroObj Φ B divB A)).hom ≫
        (cP h (Model.zeroObj Φ B divB A)).base ≫ β.hom.app A) (divB.app A b) := by
          rw [Φ.pb_comp, Φ.pb_comp]; rfl
    _ = divB.app A b := by rw [this]; exact Φ.pb_id _ _

/-- **`θ = id` on zero objects gives `FixesRat`.** -/
lemma fixesRat_of_thetaZ (hθ : ∀ (A : D) (c : B.obj A), thetaZ h β A c = c) : FixesRat h β := by
  intro X x
  have e : thetaB h β X x = x := (thetaB_eq_thetaZ h β X x).trans (hθ _ _)
  rw [thetaB_apply] at e
  have := congrArg (B.pb (eps h β X).inv) e
  rw [← GrpOn.pb_comp', Iso.inv_hom_id, GrpOn.pb_id'] at this
  exact this

end ModelAut

open ModelAut in
/-- **IUT I, Corollary 5.3 (iv), injectivity, with the divisors first**: if every automorphism over
the identity fixes the divisor monoid, and every natural divisor-preserving endomorphism of the
functor `B` is the identity (the Kummer step; for `FieldPrimes.data` this is
`FieldPrimes.eq_self_of_kummer`), then `modelFrob Φ B divB` is `FrobCat.AutRigid`. -/
theorem modelFrob_autRigid_of_fixesDiv
    (hdiv : ∀ (h : (modelFrob Φ B divB).Iso (modelFrob Φ B divB))
      (β : h.D.functor ≅ 𝟭 (modelFrob Φ B divB).D), FixesDiv h β)
    (hK : ∀ θ : ∀ A : D, B.obj A →+ B.obj A,
      (∀ {A A' : D} (f : A ⟶ A') (x : B.obj A'), θ A (B.pb f x) = B.pb f (θ A' x)) →
      (∀ (A : D) (x : B.obj A), divB.app A (θ A x) = divB.app A x) →
      ∀ (A : D) (x : B.obj A), θ A x = x) :
    (modelFrob Φ B divB).AutRigid := fun h ⟨β⟩ =>
  rel_refl_of_fixes (hdiv h β) (fixesRat_of_thetaZ
    (hK (thetaZ h β) (fun f x => thetaZ_pb h β f x) (fun A x => divB_thetaZ (hdiv h β) A x)))

end PrimeStrip

end Multiradial

end Iut
