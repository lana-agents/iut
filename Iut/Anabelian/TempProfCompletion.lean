/-
Copyright (c) 2027 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.Genuine.TateChar
import Iut.Anabelian.ProfiniteCompletionExtend

/-!
# `tempToEtale` as the profinite completion map; extension of automorphisms (WP-TAE)

For a model orbicurve `X` (`Iut.Anabelian.Tempered`), the tempered fundamental group
`X.temperedPi1` (tfg's integral-model construction, identified with tfg's formalisation of
André's group by `Orbicurve.temperedEquivAndre`) maps to the genuine étale fundamental group
`X.genuinePi1` by the continuous comparison `X.tempToEtale`. The published statement is:

> "the profinite completion of `π₁^{tp}(X)` (respectively, `π₁^{tp}(X_{\bar k})`) is naturally
> isomorphic to the usual étale fundamental group `π₁(X)` (respectively, `π₁(X_{\bar k})`)"

([AbsTopI] §4, the discussion before Proposition 4.10, `references/abstop1.txt` l.3228–3241,
for `k` an MLF [a finite extension of `ℚ_p`] and `X` a hyperbolic orbicurve over `k`, citing
[André] §4 and [Mzk10] = [SemiAnbd] Examples 3.10, 5.6; also [SemiAnbd] §6,
`references/semianbd.txt` l.3438–3447, "`Π_{X_K} = (Π^{temp}_{X_K})^∧`", citing [André] §4.5).

In the form used here (`IsProfiniteCompletionMap`, `ProfiniteCompletionExtend.lean`) it has three
parts: continuity of `tempToEtale` (**proved**, `Orbicurve.continuous_tempToEtale`), density of its
image, and `TempFinIndexOpen`: every open subgroup of finite index of `X.temperedPi1` contains
`tempToEtale⁻¹(U)` for an open subgroup `U` of `X.genuinePi1`.

* `Orbicurve.TempFinIndexOpen X` — **named statement** (debt `TempFinIndexOpen`,
  `scripts/debts.txt`): the "injectivity" half of the quoted [AbsTopI] §4 sentence, for tfg's
  model. **Model caveat:** published for André's `π₁^{tp}`; tfg's group is identified with
  (tfg's formalisation of) André's by `Orbicurve.temperedEquivAndre`, but the compatibility of
  that identification with `tempToEtale` is not formalised, and tfg does not prove that
  tempered coverings of finite degree are finite étale (the mathematical content; [André] III
  via Berkovich's finite topological coverings / formal algebraisation). Outside characteristic
  `0` `tempToEtale` is a junk value (trivial) and the statement is not meant to hold there.
* `Orbicurve.isProfiniteCompletionMap_tempToEtale` (proved): from density and
  `TempFinIndexOpen`.
* **`Orbicurve.tempAutExtends_of_denseRange`** (proved): from density and `TempFinIndexOpen`,
  every continuous automorphism of `X.temperedPi1` extends along `X.tempToEtale` to a continuous
  automorphism of `X.genuinePi1` — the statement `PrimeStrip.TempAutExtends X`, unfolded.
  This is a proof of the extension from the two hypotheses; it is not a proof of [AbsTopI] §4.
* `Orbicurve.denseRange_tempToEtale_iff` (proved): in characteristic `0`, density of
  `X.tempToEtale` is density of tfg's `temperedToEtale` of the presentation
  `Genuine.orbifold X.E X.level X.M pm` (any `pm = X.pm`);
  `Orbicurve.denseRange_tempToEtale_of_galois` takes it in the form of `TempEtaleDenseV`
  (`MonoTheta/TempDenseKer.lean`).
-/

namespace Iut.Anabelian

open TemperedFundamentalGroups

universe u

-- the decidability instances of `Iut.Anabelian.Model` (as in `Iut.Anabelian.Tempered`)
attribute [local instance low] Classical.propDecidable

noncomputable section

variable {k : Type u} [Field k]

/-- **Statement `TempFinIndexOpen`** (named debt; [AbsTopI] §4, `references/abstop1.txt`
l.3228–3241, "the profinite completion of `π₁^{tp}(X)` … is naturally isomorphic to … `π₁(X)`",
for hyperbolic orbicurves over an MLF, citing [André] §4; its "injectivity" half): every open
subgroup of finite index of the tempered group `X.temperedPi1` contains the preimage under
`X.tempToEtale` of an open subgroup of `X.genuinePi1`. **Model caveat:** stated for tfg's model
`temperedPi1`/`tempToEtale`; published for André's group (see the module docstring). A junk
statement outside characteristic `0`. -/
def Orbicurve.TempFinIndexOpen (X : Orbicurve k) : Prop :=
  ∀ N : Subgroup X.temperedPi1, IsOpen (N : Set X.temperedPi1) → N.FiniteIndex →
    ∃ U : OpenSubgroup X.genuinePi1, (U : Subgroup X.genuinePi1).comap X.tempToEtale ≤ N

/-- **`tempToEtale` is the profinite completion map** (proved from density and
`TempFinIndexOpen`; continuity is `Orbicurve.continuous_tempToEtale`). -/
theorem Orbicurve.isProfiniteCompletionMap_tempToEtale (X : Orbicurve k)
    (hd : DenseRange X.tempToEtale) (hfi : X.TempFinIndexOpen) :
    IsProfiniteCompletionMap X.tempToEtale :=
  ⟨X.continuous_tempToEtale, hd, hfi⟩

/-- **Automorphisms of `π₁^{tp}(X)` extend to `π₁(X)` along `tempToEtale`** (proved from the
density of `tempToEtale` and `TempFinIndexOpen`, by `IsProfiniteCompletionMap.exists_extend`):
the statement `PrimeStrip.TempAutExtends X`, unfolded. -/
theorem Orbicurve.tempAutExtends_of_denseRange (X : Orbicurve k)
    (hd : DenseRange X.tempToEtale) (hfi : X.TempFinIndexOpen) :
    ∀ σ : X.temperedPi1 ≃ₜ* X.temperedPi1, ∃ σ' : X.genuinePi1 ≃ₜ* X.genuinePi1,
      ∀ g, X.tempToEtale (σ g) = σ' (X.tempToEtale g) :=
  (X.isProfiniteCompletionMap_tempToEtale hd hfi).exists_extend

/-- Density of a presentation's comparison, transported along the identification of the
étale fundamental groups (a homeomorphism). -/
lemma denseRange_presentation_iff {Y : AffineOrbifold k} {G : Type u} [TopologicalSpace G]
    (O : ValuationSubring k) (e : Y.etalePi1 ≃ₜ G) :
    DenseRange (e ∘ Y.temperedToEtale O) ↔ DenseRange (Y.temperedToEtale O) := by
  refine ⟨fun h => ?_, fun h => e.surjective.denseRange.comp h e.continuous⟩
  have := e.symm.surjective.denseRange.comp h e.symm.continuous
  simpa [Function.comp_def] using this

/-- **Density of `X.tempToEtale`, in characteristic `0`, is density of tfg's comparison**
`temperedToEtale` of the Galois presentation `Genuine.orbifold X.E X.level X.M pm` (for any
`pm = X.pm`), at the valuation `canonicalValuationSubring k` (proved). -/
theorem Orbicurve.denseRange_tempToEtale_iff [CharZero k] (X : Orbicurve k) (pm : Bool)
    (hpm : X.pm = pm) :
    DenseRange X.tempToEtale ↔
      DenseRange ((Genuine.orbifold X.E X.level X.M pm).temperedToEtale
        (canonicalValuationSubring k)) := by
  subst hpm
  have key : ∀ P : Σ Y : AffineOrbifold k, {φ : Y.etalePi1 →* X.genuinePi1 // Continuous φ},
      (hP : P = ⟨Genuine.orbifold X.E X.level X.M X.pm,
        ((Genuine.etaleEquiv X.E X.level X.M X.pm).trans
          (Genuine.pi1EquivC X.E X.level X.M X.pm)).toMulEquiv.toMonoidHom,
        ((Genuine.etaleEquiv X.E X.level X.M X.pm).trans
          (Genuine.pi1EquivC X.E X.level X.M X.pm)).continuous⟩) →
      (DenseRange (P.2.1.comp (P.1.temperedToEtale (canonicalValuationSubring k))) ↔
        DenseRange ((Genuine.orbifold X.E X.level X.M X.pm).temperedToEtale
          (canonicalValuationSubring k))) := by
    rintro P rfl
    exact denseRange_presentation_iff (canonicalValuationSubring k)
      ((Genuine.etaleEquiv X.E X.level X.M X.pm).trans
        (Genuine.pi1EquivC X.E X.level X.M X.pm)).toHomeomorph
  exact key _ X.temperedPresentation_of_charZero

/-- **Density of `X.tempToEtale` from the density of tfg's comparison in the form of a Galois
datum** `DG = Genuine.galoisData X.E X.level X.M pm` and valuation subring `V = Genuine.tempV …`
(proved; `denseRange_tempToEtale_iff`). Stated for a variable `DG` (with the equation as a
hypothesis) so that instances are found at `DG.R`, as in `MonoTheta.TempEtaleDenseV`; this avoids
expensive unification at concrete curves. -/
theorem Orbicurve.denseRange_tempToEtale_of_galois [CharZero k] (X : Orbicurve k) (pm : Bool)
    (hpm : X.pm = pm) (DG : Pi1.Orbifold.GaloisData k (Genuine.xG X.E))
    (hDG : DG = Genuine.galoisData X.E X.level X.M pm) (V : ValuationSubring (Genuine.Ω X.E))
    (hVe : V = Genuine.tempV X.E X.level X.M pm)
    (hV : V.comap (algebraMap k (Genuine.Ω X.E)) = canonicalValuationSubring k)
    (hd : DenseRange (temperedToEtale (canonicalValuationSubring k) DG.R DG.A V hV)) :
    DenseRange X.tempToEtale := by
  subst hDG hVe
  exact (X.denseRange_tempToEtale_iff pm hpm).2 hd

end

end Iut.Anabelian
