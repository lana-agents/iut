/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Frobenioid.Tempered.FieldKummer
import Iut.Multiradial.PrimeStrip.ModelAutKummer

/-!
# `AutRigid` for the tempered Frobenioid of a field with prime orders (WP-H2d)

IUT I, Corollary 5.3 (iv), injectivity, for the model Frobenioid of `F.data`
(`Frobenioid/Tempered/FieldFrob.lean`), reduced to the divisor monoid:

* **`autRigid_fieldData`**: if every automorphism over the identity of `B^temp(G)⁰` fixes the
  divisor monoid (`ModelAut.FixesDiv`), and `F` satisfies the Kummer inputs (`KummerInputs`), then
  `modelFrob F.data.Φ₀ F.data.B₀ F.data.div₀` is `FrobCat.AutRigid`.

Proof: `modelFrob_autRigid_of_fixesDiv` (`ModelAutKummer.lean`, formal) with the Kummer step
`FieldPrimes.eq_self_of_kummer` (`FieldKummer.lean`, proved from `KummerInputs`). The divisor part
is a hypothesis; it is not proved here.
-/

noncomputable section

namespace Iut.Multiradial.PrimeStrip

open CategoryTheory Iut.Frobenioid

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [Field M] [MulSemiringAction G M] (F : FieldPrimes G M)

/-- **IUT I, Corollary 5.3 (iv), injectivity, for `F.data`**, from the divisor part and the Kummer
inputs (see the module docstring). -/
theorem autRigid_fieldData (hK : F.KummerInputs)
    (hdiv : ∀ (h : (modelFrob F.data.Φ₀ F.data.B₀ F.data.div₀).Iso
        (modelFrob F.data.Φ₀ F.data.B₀ F.data.div₀))
      (β : h.D.functor ≅ 𝟭 (modelFrob F.data.Φ₀ F.data.B₀ F.data.div₀).D), ModelAut.FixesDiv h β) :
    (modelFrob F.data.Φ₀ F.data.B₀ F.data.div₀).AutRigid :=
  modelFrob_autRigid_of_fixesDiv hdiv fun θ hnat hd => FieldPrimes.eq_self_of_kummer θ hnat hd hK

end Iut.Multiradial.PrimeStrip
