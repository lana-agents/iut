/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Input
import Iut.Multiradial.PrimeStrip.ArcMonoAn
import Iut.Multiradial.Theater.HT

/-!
# The procession of `D⊢`-prime-strips of a `Θ^{±ell}NF`-Hodge theater (WP-H2c part 2)

IUT I, Proposition 6.9 (`references/iut1.txt`), quoted:

> "(i) (Holomorphic Processions) Given a D-Θ±-bridge `†φ^Θ±_± : †D_T → †D_≻`, […] denote by
> `Prc(†D_T)` the `l^±`-procession of D-prime-strips […] determined by considering the
> [“sub”]capsules of the capsule `†D_|T|` of Definition 6.4, (i), corresponding to the subsets
> `S^±_1 ⊆ … ⊆ S^±_t = {0, 1, 2, …, t−1} ⊆ … ⊆ S^±_{l^±} = |F_l|` […], relative to the bijection
> `|T| ≅ |F_l|` determined by the `F^±_l`-group structure of `T`."
>
> "(ii) (Mono-analytic Processions) By composing the functor of (i) with the
> mono-analyticization operation discussed in Definition 4.1, (iv), one obtains a natural
> functor […] `†φ^Θ±_± ↦ Prc(†D⊢_T)`."

`Main.lean` defines the input of IUT III, Theorem 3.11 as processions of `D⊢`-prime-strips and the
procession `Prc(n,∘D⊢_T)` (`coricProc`) from the tautological `D⊢`-prime-strip.

## Contents

* **`HT.labelRep A t`**: for `t ∈ {0, …, ℓ*}`, the element of `T` with chart value `t`.
* **`HT.vdashStrip h A t`**: the `D⊢`-prime-strip of the component `†F_t` of the capsule `†F_T`:
  the mono-analyticisation (`DStrip.toVdash`, IUT I, Definition 4.1 (iv); new at `V^arc`,
  `PrimeStrip/ArcMonoAn.lean`) of the associated `D`-prime-strip. Inputs at `V^non`: those of
  `DStripNon.toVdash`, taken from `ResInputs`.
* **`HT.vdashProc h A`**: the `ℓ^±`-procession whose capsule `j` has the components
  `vdashStrip (labelRep t)`, `t = 0, …, j`.
* **`HT.nonempty_vdashProc_hom`**: `HT.vdashProc h A` is isomorphic to `coricProc D n` in the
  groupoid of processions (`Main.lean`). **This holds by construction**: every `D⊢`-prime-strip
  is isomorphic to the tautological one (`DVdashStrip.nonempty_iso`), so any two processions of
  the same shape are isomorphic. It is not a proof of the label statements of Proposition 6.9.

## Deviations from IUT I, Proposition 6.9 (not done)

* `HT` does not record the `Θ^±`-bridge `†F_T → †F_≻` (Definition 6.11 (i)), so the capsule
  `†D_|T|` of Definition 6.4 (i) (the components indexed by `t` and `−t` identified through the
  bridge) is not available. `vdashProc` uses the representative `labelRep t` with chart value `t`
  instead; it depends on `A` only through the `F`-prime-strips `†F_t`, `t = labelRep 0, …,
  labelRep ℓ*`, and the chart of `T`.
* Functoriality in isomorphisms of `HT`s (Proposition 6.9 (i), (ii): "a natural functor") is not
  proved: an isomorphism of `HT`s may change the sign of the chart, mapping `†F_t` to `‡F_{−t'}`,
  and without the `Θ^±`-bridge there is no canonical identification `‡D_{−t'} ≅ ‡D_{t'}`.
* The archimedean mono-analyticisation is defined on objects only (see `ArcMonoAn.lean`).
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory Iut.HodgeTheater PrimeStrip

variable {D : InitialThetaData.{0}}

namespace HT

/-- **The element of `T` labelled `t`**: the preimage of `t ∈ F_ℓ` under the chart of `T`. -/
def labelRep (A : HT D) (t : ℕ) : A.T.carrier := A.T.chart.symm (t : ZMod D.ℓ)

/-- **The `D⊢`-prime-strip of the component `†F_t`** of the capsule `†F_T`: the
mono-analyticisation (IUT I, Definition 4.1 (iv)) of its associated `D`-prime-strip, with the
inputs at `V^non` taken from `ResInputs`. -/
def vdashStrip (h : ∀ v : Vnon D, ResInputs D v) (A : HT D) (t : A.T.carrier) : DVdashStrip D :=
  DStrip.toVdash D (A.FT t).toD (fun v => ⟨(h v).1, (h v).2.2.1⟩) (fun v => (h v).2.1)

/-- **The procession of `D⊢`-prime-strips of `A`** (IUT I, Proposition 6.9 (ii), with the
deviation of the module docstring): the capsule `j ∈ {0, …, ℓ*}` has the components
`vdashStrip (labelRep t)` for `t = 0, …, j`. -/
def vdashProc (h : ∀ v : Vnon D, ResInputs D v) (A : HT D) : Input D :=
  ⟨fun _ t => A.vdashStrip h (A.labelRep t.val)⟩

/-- An isomorphism of `D⊢`-prime-strips in the groupoid `DVdashStrip.groupoid`. -/
def dvdashIso (P Q : DVdashStrip D) : P ≅ Q :=
  let f := Classical.choice (DVdashStrip.nonempty_iso P Q)
  asIso (show P ⟶ Q from ((fun v => CatIsom.mk (f.1 v)), f.2))

/-- **The procession of `D⊢`-prime-strips of an `HT` is isomorphic to `Prc(n,∘D⊢_T)`**
(`coricProc`, `Main.lean`). Holds by construction: every `D⊢`-prime-strip is isomorphic to the
tautological one (`DVdashStrip.nonempty_iso`); the isomorphism of processions has the identity
bijections of the index sets. -/
theorem nonempty_vdashProc_hom (h : ∀ v : Vnon D, ResInputs D v) (A : HT D) (n : ℤ) :
    Nonempty (A.vdashProc h ≅ coricProc D n) :=
  ⟨asIso (show A.vdashProc h ⟶ coricProc D n from
    ⟨fun _ => Equiv.refl _, fun _ _ => dvdashIso _ _⟩)⟩

end HT

end Iut.Multiradial.Theater
