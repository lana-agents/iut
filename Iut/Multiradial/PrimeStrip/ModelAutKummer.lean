/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.ModelAutPsi

/-!
# From the divisor monoid to the rational functions (WP-H2d)

IUT I, Corollary 5.3 (iv), proof (`references/iut1.txt`, l.8855–8895): for `α` over the identity
of `D_v`, it suffices that `α` induces the identity on the rational function and divisor monoids
(`ModelAut.rel_refl_of_fixes`). IUT treats the rational functions first (Kummer theory with the
cyclotomic rigidity of [EtTh], Proposition 5.5 / Theorem 5.6) and the divisors second.

This file records the other order for an arbitrary model Frobenioid `Model Φ B divB`, using the
automorphism `ψ_A` of the rational functions induced by an automorphism `h` over the identity
(`ModelAut.psi`, `PrimeStrip/ModelAutPsi.lean`, WP-H2c: natural in all base morphisms,
`psi_natural`, and `Div(ψ_A b) = ρ_A(Div b)`, `divB_psi`):

* `divB_psi_of_fixesDiv`: if `h` fixes the divisor monoid (`FixesDiv h β`, i.e. `ρ = id`), then
  `ψ` preserves divisors;
* **`modelFrob_autRigid_of_fixesDiv`**: if every automorphism over the identity fixes the divisor
  monoid, and every natural divisor-preserving endomorphism of the functor `B` is the identity
  (the Kummer step; for `FieldPrimes.data` this is `FieldPrimes.eq_self_of_kummer`), then
  `(modelFrob Φ B divB).AutRigid`.

Both are formal consequences of the model structure ([FrdI], Theorem 5.2); neither is a statement
about IUT's `F_v` by itself.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory Iut.Frobenioid

variable {D : Type} [Category.{0} D] {Φ : DivMonoid.{0} D} {B : GrpOn.{0} D}
  {divB : DivHom B Φ.toGrpOn}

namespace ModelAut

variable {h : (modelFrob Φ B divB).Iso (modelFrob Φ B divB)}
  {β : h.D.functor ≅ 𝟭 (modelFrob Φ B divB).D}

/-- **If `h` fixes the divisor monoid, `ψ` preserves divisors.** -/
lemma divB_psi_of_fixesDiv (hphi : FixesDiv h β) (A : D) (b : B.obj A) :
    divB.app A (psi h β A b) = divB.app A b := by
  rw [divB_psi]
  exact fixesDiv_iff.1 hphi A _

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
  rel_refl_of_fixes (hdiv h β) (fixesRat_of_psi h β
    (hK (psi h β) (fun f x => psi_natural h β f x)
      (fun A x => divB_psi_of_fixesDiv (hdiv h β) A x)))

end PrimeStrip

end Multiradial

end Iut
