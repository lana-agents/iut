/-
Copyright (c) 2027 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.TempProfCompletion
import Iut.Anabelian.TemperedAndre

/-!
# André's comparison map and `TempFinIndexOpen` from the statement for André's group (WP-TFI)

`Orbicurve.TempFinIndexOpen X` (`Iut.Anabelian.TempProfCompletion`, debt of the same name) is the
"injectivity" half of

> "the profinite completion of `π₁^{tp}(X)` (respectively, `π₁^{tp}(X_{\bar k})`) is naturally
> isomorphic to the usual étale fundamental group `π₁(X)` (respectively, `π₁(X_{\bar k})`)"

([AbsTopI] §4, the discussion before Proposition 4.10, `references/abstop1.txt` l.3228–3241,
`k` an MLF, `X` a hyperbolic orbicurve over `k`, citing [André] §4), stated for the tempered
group of lana-agents/tempered-fundamental-groups (tfg) built from **all** projective integral
models. The published statement is about **André's** tempered group and André's natural map to
`π₁(X)` (restriction of automorphisms to the finite étale coverings, which are tempered
coverings). WP-TAE recorded as model caveat that (a) the compatibility of tfg's identification
`Orbicurve.temperedEquivAndre` (Theorem A, `TemperedFundamentalGroups.andreEquiv'`) with
`tempToEtale` is not formalised, and (b) tfg does not prove that tempered coverings of finite
degree are finite étale.

This file proves (a) and states the published claim for André's group.

**The swap to André's group changes no logical strength.** `AndreFinIndexOpen hp X ↔
TempFinIndexOpen X` (`Orbicurve.andreFinIndexOpen_iff`) holds by transport along the homeomorphic
isomorphism `temperedEquivAndre`, since `Orbicurve.andreToEtale := tempToEtale ∘
temperedEquivAndre⁻¹`. The new input only rephrases the old one for André's group. Any reduction
of the risk that the statement is "false as formalised" comes from the proved compatibility (a)
and applies equally to `TempFinIndexOpen`.

**What holds by construction.** That `andreToEtale` is restriction to finite étale coverings
follows from the definitions (tfg's `temperedToEtale` is `FibreAut.restrict` along
`etaleToTemp`; `andreEquiv'` is restriction, `rfl`) plus naturality. The only non-definitional
content is uniqueness (`eq_of_isAndreComparison`, via tfg's `andreInput`).

## Proved (generic, for `[Spec R / A]` over a valued field `(K, O)`)

* `IsAndreComparison φ` (definition): a homomorphism `φ : andreGroup → π₁ᵉᵗ` is **restriction
  to finite étale coverings**: for every tempered covering `W` presented through a semistable
  model, every finite étale covering `Y` (`etaleToTemp Y`, the trivial model and the one-sheeted
  covering) and every morphism `m : W ⟶ etaleToTemp Y` of tempered coverings, `φ β` acts on the
  geometric fibre of `Y` at the image of `w` by the image of `β w`.
* `andreToEtaleOf E`: for an identification `E : temperedPi1 ≃* andreGroup`, the map
  `temperedToEtale ∘ E⁻¹`. **`isAndreComparison_andreToEtaleOf`**: if `E` is restriction of
  automorphisms to the semistable coverings (`IsAndreRestriction E`), then `andreToEtaleOf E`
  is restriction to finite étale coverings. Proof: naturality of automorphisms of the fibre
  functor along `m`.
* `isAndreRestriction_andreEquiv'`: tfg's Theorem A isomorphism `andreEquiv'` is restriction
  (true by construction: `FibreAut.restrictEquivOfPhiSpans` is `restrictD`).
* **`eq_of_isAndreComparison`**: restriction to finite étale coverings determines the map, as
  soon as every finite étale covering receives a morphism, surjective on fibres, from a
  semistable tempered covering; `exists_semistable_bijective`: this holds under the hypotheses
  of Theorem A (tfg's `andreInput`: a semistable refinement of the level, W10 =
  `SemistableReduction.Statement.strongA`, and pull-back of coverings).

## Proved (model orbicurves, characteristic `0`, complete DVR with perfect residue field of
mixed characteristic)

* `Orbicurve.andreToEtale hp X : X.andrePi1 →* X.genuinePi1` (definition:
  `X.tempToEtale ∘ (X.temperedEquivAndre hp)⁻¹`), with `Orbicurve.isAndreComparison_andreToEtale`
  (it is the comparison of the presentation followed by the identification of étale groups, and
  the former is restriction to finite étale coverings) and
  `Orbicurve.eq_andreToEtale_of_isAndreComparison` (uniqueness). So `andreToEtale` is André's
  natural map, as characterised in tfg's model of André's category; this is the compatibility
  (a), proved.
* `Orbicurve.AndreFinIndexOpen hp X` — **named statement** (debt `AndreFinIndexOpen`,
  `scripts/debts.txt`): every open subgroup of finite index of André's group `X.andrePi1`
  contains `andreToEtale⁻¹(U)` for an open subgroup `U` of `X.genuinePi1`: the injectivity half
  of the quoted [AbsTopI] §4 sentence for André's group and André's map.
* **`Orbicurve.tempFinIndexOpen_of_andre`**: `AndreFinIndexOpen hp X → TempFinIndexOpen X`
  (transport along the homeomorphic isomorphism `temperedEquivAndre`, using
  `tempToEtale = andreToEtale ∘ temperedEquivAndre`); `Orbicurve.denseRange_andreToEtale_iff`
  for the density half; `Orbicurve.tempAutExtends_of_andre`.

## What is not proved

(b): that tempered coverings of finite degree are finite étale (the mathematical content of the
published statement: [André] III / Lütkebohmert's Riemann existence theorem via finite
topological coverings of the skeleton). It is **not** proved here; it is part of the published
statement `AndreFinIndexOpen`, which is stated for tfg's formalisation `andreGroup` of André's
group (automorphisms of the fibre functor on tempered coverings presented through semistable
models, André III.2.1.5 / Lepage; Blueprint §10 of tfg). **Remaining model caveat:** that
`andreGroup` is André's group (defined through Berkovich étale coverings) is cited in tfg's
Blueprint, not formalised.
-/

namespace Iut.Anabelian

open TemperedFundamentalGroups CategoryTheory Pi1.Orbifold

universe u

noncomputable section

/-! ### Generic: André's comparison map -/

section Generic

variable {K : Type u} [Field K] (O : ValuationSubring K)
  (R : Type u) [CommRing R] [Algebra K R] (A : Type u) [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

/-- **Restriction to finite étale coverings** (definition): `φ : andreGroup → π₁ᵉᵗ` is computed
on every finite étale covering `Y` from the action of André's group on any semistable tempered
covering `W` mapping to it: `φ β` sends the image of `w` in the geometric fibre of `Y` to the
image of `β w`. This is how André's natural map `π₁^{tp} → π₁` is defined (finite étale
coverings are tempered coverings). -/
def IsAndreComparison (φ : andreGroup O R A V hV →* etalePi1 R A Ω) : Prop :=
  ∀ (β : andreGroup O R A V hV) (c : (semistableObj O R A).FullSubcategory) (Y : EquivEtale R A)
    (m : (semistableObj O R A).ι.obj c ⟶ (etaleToTemp O R A).obj Y)
    (w : (tempFibre O R A V hV).obj ((semistableObj O R A).ι.obj c)),
    (φ β).app Y ((etaleToTempFibreIso O R A V hV).hom.app Y ((tempFibre O R A V hV).map m w)) =
      (etaleToTempFibreIso O R A V hV).hom.app Y ((tempFibre O R A V hV).map m (β.app c w))

/-- An identification of tfg's tempered group with André's group is **restriction** of
automorphisms of the fibre functor to the tempered coverings presented through semistable
models (definition). -/
def IsAndreRestriction (E : temperedPi1 O R A V hV ≃* andreGroup O R A V hV) : Prop :=
  ∀ (α : temperedPi1 O R A V hV) (c : (semistableObj O R A).FullSubcategory)
    (x : (tempFibre O R A V hV).obj ((semistableObj O R A).ι.obj c)),
    (E α).app c x = α.app ((semistableObj O R A).ι.obj c) x

/-- **The comparison map of André's group** along an identification `E`: tfg's comparison
`temperedToEtale` composed with `E⁻¹` (definition). -/
def andreToEtaleOf (E : temperedPi1 O R A V hV ≃* andreGroup O R A V hV) :
    andreGroup O R A V hV →* etalePi1 R A Ω :=
  (temperedToEtale O R A V hV).comp E.symm.toMonoidHom

/-- `temperedToEtale` factors through `andreToEtaleOf E` (by definition). -/
lemma andreToEtaleOf_apply (E : temperedPi1 O R A V hV ≃* andreGroup O R A V hV)
    (α : temperedPi1 O R A V hV) :
    andreToEtaleOf O R A V hV E (E α) = temperedToEtale O R A V hV α := by
  simp [andreToEtaleOf]

/-- **`andreToEtaleOf E` is restriction to finite étale coverings** when `E` is restriction to
semistable coverings (proved: naturality of automorphisms of the fibre functor along
`m : W ⟶ etaleToTemp Y`). -/
theorem isAndreComparison_andreToEtaleOf (E : temperedPi1 O R A V hV ≃* andreGroup O R A V hV)
    (hE : IsAndreRestriction O R A V hV E) :
    IsAndreComparison O R A V hV (andreToEtaleOf O R A V hV E) := by
  intro β c Y m w
  obtain ⟨α, rfl⟩ := E.surjective β
  rw [andreToEtaleOf_apply, temperedToEtale, FibreAut.restrict_app, Iso.hom_inv_id_app_apply,
    FibreAut.app_naturality, hE]

/-- **Uniqueness of the comparison** (proved): if every finite étale covering receives a
morphism, surjective on geometric fibres, from a tempered covering presented through a
semistable model, then at most one homomorphism `andreGroup → π₁ᵉᵗ` is restriction to finite
étale coverings. -/
theorem eq_of_isAndreComparison
    (hcov : ∀ Y : EquivEtale R A, ∃ (c : (semistableObj O R A).FullSubcategory)
      (m : (semistableObj O R A).ι.obj c ⟶ (etaleToTemp O R A).obj Y),
      Function.Surjective ((tempFibre O R A V hV).map m))
    {φ ψ : andreGroup O R A V hV →* etalePi1 R A Ω} (hφ : IsAndreComparison O R A V hV φ)
    (hψ : IsAndreComparison O R A V hV ψ) : φ = ψ := by
  ext β Y y
  obtain ⟨c, m, hm⟩ := hcov Y
  obtain ⟨w, hw⟩ := hm ((etaleToTempFibreIso O R A V hV).inv.app Y y)
  have hy : y = (etaleToTempFibreIso O R A V hV).hom.app Y ((tempFibre O R A V hV).map m w) := by
    rw [hw, Iso.inv_hom_id_app_apply]
  rw [hy, hφ, hψ]

end Generic

/-! ### Under the hypotheses of Theorem A -/

section TheoremA

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {R : Type u} [CommRing R] [Algebra K R]
  [Algebra.Smooth K R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Finite A]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω] [IsAlgClosed Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  [IsDomain R] [PerfectField (IsLocalRing.ResidueField O)]

/-- tfg's Theorem A isomorphism is restriction to the semistable coverings (true by
construction: `FibreAut.restrictEquivOfPhiSpans` is `restrictD`). -/
theorem isAndreRestriction_andreEquiv'
    (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1) :
    IsAndreRestriction O R A V hV (andreEquiv' V hV hp hR).toMulEquiv :=
  fun _ _ _ => rfl

/-- **Every tempered covering receives a morphism, bijective on geometric fibres, from a
tempered covering presented through a semistable model** (proved from tfg's `andreInput`: a
semistable admissible refinement of its level, W10 `SemistableReduction.Statement.strongA`, and
the pull-back of the covering along it). -/
theorem exists_semistable_bijective
    (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)
    (X : TempObj O R A) :
    ∃ (c : (semistableObj O R A).FullSubcategory) (m : (semistableObj O R A).ι.obj c ⟶ X),
      Function.Bijective ((tempFibre O R A V hV).map m) := by
  have hI := andreInput (R := R) (A := A) V hV SemistableReduction.Statement.strongA hp hR
  obtain ⟨Lv₃, ℓ, hss, hbc⟩ := hI.refinement X.Lv
  obtain ⟨P', m, -, hm, -⟩ := hI.pullback X Lv₃ ℓ (hI.bc_isRefinement ℓ hbc)
  exact ⟨⟨⟨Lv₃, P'⟩, hss⟩, m, hm⟩

end TheoremA

/-! ### Model orbicurves -/

open IsLocalRing

variable {k : Type u} [Field k]

-- the decidability instances of `Iut.Anabelian.Model` (as in `Iut.Anabelian.Tempered`)
attribute [local instance low] Classical.propDecidable

/-- `genuineAndreEquiv` (Theorem A at the Galois presentation of a model orbicurve) is
restriction to the semistable coverings (proved; by construction). -/
theorem isAndreRestriction_genuineAndreEquiv [CharZero k]
    [IsDiscreteValuationRing (canonicalValuationSubring k)]
    [IsAdicComplete (maximalIdeal (canonicalValuationSubring k)) (canonicalValuationSubring k)]
    [PerfectField (ResidueField (canonicalValuationSubring k))]
    (hp : ∃ p : ℕ, p.Prime ∧ (p : canonicalValuationSubring k) ∈ maximalIdeal _)
    (E : WeierstrassCurve k) [E.IsElliptic] (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point)
    (pm : Bool) (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M pm) :
    IsAndreRestriction (canonicalValuationSubring k) Y.R Y.A (Y.V (canonicalValuationSubring k))
      (Y.V_comap (canonicalValuationSubring k))
      (genuineAndreEquiv hp E ℓ M pm Y hY).toMulEquiv := by
  subst hY
  exact fun _ _ _ => rfl

/-- `exists_semistable_bijective` for an affine orbifold presentation over `k` with the
hypotheses of Theorem A as instances. -/
theorem exists_semistable_bijective_orb [CharZero k]
    [IsDiscreteValuationRing (canonicalValuationSubring k)]
    [IsAdicComplete (maximalIdeal (canonicalValuationSubring k)) (canonicalValuationSubring k)]
    [PerfectField (ResidueField (canonicalValuationSubring k))]
    (hp : ∃ p : ℕ, p.Prime ∧ (p : canonicalValuationSubring k) ∈ maximalIdeal _)
    (Y : AffineOrbifold k) [Algebra.Smooth k Y.R] [IsDomain Y.R] [Finite Y.A] [IsAlgClosed Y.Ω]
    (hR : ringKrullDim Y.R = 1) (X : TempObj (canonicalValuationSubring k) Y.R Y.A) :
    ∃ (c : (semistableObj (canonicalValuationSubring k) Y.R Y.A).FullSubcategory)
      (m : (semistableObj (canonicalValuationSubring k) Y.R Y.A).ι.obj c ⟶ X),
      Function.Bijective ((tempFibre (canonicalValuationSubring k) Y.R Y.A
        (Y.V (canonicalValuationSubring k)) (Y.V_comap (canonicalValuationSubring k))).map m) :=
  exists_semistable_bijective _ _ hp hR X

/-- `exists_semistable_bijective` at the Galois presentation of a model orbicurve. -/
theorem exists_semistable_bijective_genuine [CharZero k]
    [IsDiscreteValuationRing (canonicalValuationSubring k)]
    [IsAdicComplete (maximalIdeal (canonicalValuationSubring k)) (canonicalValuationSubring k)]
    [PerfectField (ResidueField (canonicalValuationSubring k))]
    (hp : ∃ p : ℕ, p.Prime ∧ (p : canonicalValuationSubring k) ∈ maximalIdeal _)
    (E : WeierstrassCurve k) [E.IsElliptic] (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point)
    (pm : Bool) (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M pm)
    (X : TempObj (canonicalValuationSubring k) Y.R Y.A) :
    ∃ (c : (semistableObj (canonicalValuationSubring k) Y.R Y.A).FullSubcategory)
      (m : (semistableObj (canonicalValuationSubring k) Y.R Y.A).ι.obj c ⟶ X),
      Function.Bijective ((tempFibre (canonicalValuationSubring k) Y.R Y.A
        (Y.V (canonicalValuationSubring k)) (Y.V_comap (canonicalValuationSubring k))).map m) := by
  subst hY
  haveI : PerfectField k := PerfectField.ofCharZero
  haveI : Algebra.Smooth k (Genuine.orbifold E ℓ M pm).R :=
    Pi1.Orbifold.GaloisData.smooth_R (Genuine.galoisData E ℓ M pm)
  haveI : IsDomain (Genuine.orbifold E ℓ M pm).R :=
    inferInstanceAs (IsDomain (Genuine.galoisData E ℓ M pm).R)
  haveI : Finite (Genuine.orbifold E ℓ M pm).A :=
    inferInstanceAs (Finite (Genuine.galoisData E ℓ M pm).A)
  haveI : IsAlgClosed (Genuine.orbifold E ℓ M pm).Ω :=
    inferInstanceAs (IsAlgClosed (Genuine.Ω E))
  exact exists_semistable_bijective_orb hp _
    (Pi1.Orbifold.GaloisData.ringKrullDim_R (Genuine.galoisData E ℓ M pm)) X

variable [CharZero k] [IsDiscreteValuationRing (canonicalValuationSubring k)]
  [IsAdicComplete (maximalIdeal (canonicalValuationSubring k)) (canonicalValuationSubring k)]
  [PerfectField (ResidueField (canonicalValuationSubring k))]
  (hp : ∃ p : ℕ, p.Prime ∧ (p : canonicalValuationSubring k) ∈ maximalIdeal _)

/-- **André's comparison map** of a model orbicurve, `X.andrePi1 → X.genuinePi1` (definition:
`X.tempToEtale ∘ (X.temperedEquivAndre hp)⁻¹`). It is restriction to finite étale coverings
(`Orbicurve.isAndreComparison_andreToEtale`) and the unique such map
(`Orbicurve.eq_andreToEtale_of_isAndreComparison`). -/
def Orbicurve.andreToEtale (X : Orbicurve k) : X.andrePi1 →* X.genuinePi1 :=
  X.tempToEtale.comp (X.temperedEquivAndre hp).symm.toMulEquiv.toMonoidHom

/-- `tempToEtale = andreToEtale ∘ temperedEquivAndre` (by definition). -/
lemma Orbicurve.andreToEtale_apply (X : Orbicurve k) (α : X.temperedPi1) :
    X.andreToEtale hp (X.temperedEquivAndre hp α) = X.tempToEtale α := by
  change X.tempToEtale ((X.temperedEquivAndre hp).symm (X.temperedEquivAndre hp α)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

/-- `andreToEtale` is continuous. -/
lemma Orbicurve.continuous_andreToEtale (X : Orbicurve k) : Continuous (X.andreToEtale hp) :=
  X.continuous_tempToEtale.comp (X.temperedEquivAndre hp).symm.continuous

/-- `andreToEtale` is the comparison map `andreToEtaleOf` of the presentation, followed by the
identification of its étale fundamental group with `X.genuinePi1` (by definition). -/
lemma Orbicurve.andreToEtale_eq (X : Orbicurve k) :
    X.andreToEtale hp = X.temperedPresentation.2.1.comp
      (andreToEtaleOf (canonicalValuationSubring k) X.temperedPresentation.1.R
        X.temperedPresentation.1.A (X.temperedPresentation.1.V (canonicalValuationSubring k))
        (X.temperedPresentation.1.V_comap (canonicalValuationSubring k))
        (X.temperedEquivAndre hp).toMulEquiv) :=
  rfl

/-- **`andreToEtale` is André's natural map** (proved): the comparison of the presentation
through which it factors (`Orbicurve.andreToEtale_eq`) is restriction of automorphisms of the
fibre functor to the finite étale coverings (`IsAndreComparison`). -/
theorem Orbicurve.isAndreComparison_andreToEtale (X : Orbicurve k) :
    IsAndreComparison (canonicalValuationSubring k) X.temperedPresentation.1.R
      X.temperedPresentation.1.A (X.temperedPresentation.1.V (canonicalValuationSubring k))
      (X.temperedPresentation.1.V_comap (canonicalValuationSubring k))
      (andreToEtaleOf (canonicalValuationSubring k) X.temperedPresentation.1.R
        X.temperedPresentation.1.A (X.temperedPresentation.1.V (canonicalValuationSubring k))
        (X.temperedPresentation.1.V_comap (canonicalValuationSubring k))
        (X.temperedEquivAndre hp).toMulEquiv) :=
  isAndreComparison_andreToEtaleOf _ _ _ _ _ _
    (isAndreRestriction_genuineAndreEquiv hp X.E X.level X.M X.pm _ _)

/-- **Uniqueness of André's comparison** (proved): a homomorphism from André's group of the
presentation to its étale group which is restriction to finite étale coverings is the one through
which `andreToEtale` factors. -/
theorem Orbicurve.eq_andreToEtale_of_isAndreComparison (X : Orbicurve k)
    (φ : X.andrePi1 →* X.temperedPresentation.1.etalePi1)
    (hφ : IsAndreComparison (canonicalValuationSubring k) X.temperedPresentation.1.R
      X.temperedPresentation.1.A (X.temperedPresentation.1.V (canonicalValuationSubring k))
      (X.temperedPresentation.1.V_comap (canonicalValuationSubring k)) φ) :
    φ = andreToEtaleOf (canonicalValuationSubring k) X.temperedPresentation.1.R
        X.temperedPresentation.1.A (X.temperedPresentation.1.V (canonicalValuationSubring k))
        (X.temperedPresentation.1.V_comap (canonicalValuationSubring k))
        (X.temperedEquivAndre hp).toMulEquiv :=
  eq_of_isAndreComparison _ _ _ _ _
    (fun _ => (exists_semistable_bijective_genuine hp X.E X.level X.M X.pm _
      (congrArg Sigma.fst X.temperedPresentation_of_charZero) _).imp fun _ h =>
        h.imp fun _ hm => hm.2)
    hφ (X.isAndreComparison_andreToEtale hp)

/-- **Statement `AndreFinIndexOpen`** (named debt; [AbsTopI] §4, `references/abstop1.txt`
l.3228–3241, "the profinite completion of `π₁^{tp}(X)` … is naturally isomorphic to … `π₁(X)`",
for hyperbolic orbicurves over an MLF, citing [André] §4; its "injectivity" half): every open
subgroup of finite index of André's tempered group `X.andrePi1` contains the preimage under
André's natural map `X.andreToEtale hp` of an open subgroup of `X.genuinePi1`. **Model caveat:**
`X.andrePi1` is tfg's formalisation of André's group (tempered coverings presented through
semistable models, André III.2.1.5); its identification with André's definition through
Berkovich étale coverings is cited in tfg's Blueprint, not formalised. The natural map is
proved to be restriction to finite étale coverings (`Orbicurve.isAndreComparison_andreToEtale`,
unique by `Orbicurve.eq_andreToEtale_of_isAndreComparison`). **Equivalent** to `TempFinIndexOpen X`
(`Orbicurve.andreFinIndexOpen_iff`, transport along `temperedEquivAndre`): the same logical
strength, rephrased for André's group. -/
def Orbicurve.AndreFinIndexOpen (X : Orbicurve k) : Prop :=
  ∀ N : Subgroup X.andrePi1, IsOpen (N : Set X.andrePi1) → N.FiniteIndex →
    ∃ U : OpenSubgroup X.genuinePi1, (U : Subgroup X.genuinePi1).comap (X.andreToEtale hp) ≤ N

/-- **`TempFinIndexOpen` from the statement for André's group** (proved): transport along the
homeomorphic isomorphism `temperedEquivAndre`, using `tempToEtale = andreToEtale ∘
temperedEquivAndre`. -/
theorem Orbicurve.tempFinIndexOpen_of_andre (X : Orbicurve k) (h : X.AndreFinIndexOpen hp) :
    X.TempFinIndexOpen := by
  intro N hN hfi
  set e := X.temperedEquivAndre hp
  let N' : Subgroup X.andrePi1 := N.comap e.symm.toMulEquiv.toMonoidHom
  have hN' : IsOpen (N' : Set X.andrePi1) := hN.preimage e.symm.continuous
  have hfi' : N'.FiniteIndex := by
    refine ⟨?_⟩
    rw [Subgroup.index_comap_of_surjective _ e.symm.surjective]
    exact hfi.index_ne_zero
  obtain ⟨U, hU⟩ := h N' hN' hfi'
  refine ⟨U, fun g hg => ?_⟩
  have hmem : e g ∈ N' := hU (by
    change X.andreToEtale hp (e g) ∈ U
    rw [X.andreToEtale_apply hp]
    exact hg)
  have : e.symm (e g) ∈ N := hmem
  rwa [ContinuousMulEquiv.symm_apply_apply] at this

/-- **`AndreFinIndexOpen` from `TempFinIndexOpen`** (proved): the converse of
`Orbicurve.tempFinIndexOpen_of_andre`, by the same transport with `e` and `e⁻¹` swapped. -/
theorem Orbicurve.andreFinIndexOpen_of_temp (X : Orbicurve k) (h : X.TempFinIndexOpen) :
    X.AndreFinIndexOpen hp := by
  intro N hN hfi
  set e := X.temperedEquivAndre hp
  let N' : Subgroup X.temperedPi1 := N.comap e.toMulEquiv.toMonoidHom
  have hN' : IsOpen (N' : Set X.temperedPi1) := hN.preimage e.continuous
  have hfi' : N'.FiniteIndex := by
    refine ⟨?_⟩
    rw [Subgroup.index_comap_of_surjective _ e.surjective]
    exact hfi.index_ne_zero
  obtain ⟨U, hU⟩ := h N' hN' hfi'
  refine ⟨U, fun g hg => ?_⟩
  have hmem : e.symm g ∈ N' := hU (by
    change X.tempToEtale (e.symm g) ∈ U
    exact hg)
  have : e (e.symm g) ∈ N := hmem
  rwa [ContinuousMulEquiv.apply_symm_apply] at this

/-- **`AndreFinIndexOpen ↔ TempFinIndexOpen`** (proved). The two statements are the same
statement transported along the homeomorphic isomorphism `temperedEquivAndre`, because
`andreToEtale = tempToEtale ∘ temperedEquivAndre⁻¹` by definition. The swap changes no logical
strength; it only rephrases the input for André's group. -/
theorem Orbicurve.andreFinIndexOpen_iff (X : Orbicurve k) :
    X.AndreFinIndexOpen hp ↔ X.TempFinIndexOpen :=
  ⟨X.tempFinIndexOpen_of_andre hp, X.andreFinIndexOpen_of_temp hp⟩

/-- The density halves agree: `andreToEtale` has dense range iff `tempToEtale` has (proved; the
two maps differ by the isomorphism `temperedEquivAndre`). -/
theorem Orbicurve.denseRange_andreToEtale_iff (X : Orbicurve k) :
    DenseRange (X.andreToEtale hp) ↔ DenseRange X.tempToEtale := by
  have : Set.range (X.andreToEtale hp) = Set.range X.tempToEtale := by
    ext y
    constructor
    · rintro ⟨β, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨α, rfl⟩
      exact ⟨X.temperedEquivAndre hp α, X.andreToEtale_apply hp α⟩
  simp only [DenseRange, this]

/-- **Automorphisms of `π₁^{tp}(X)` extend to `π₁(X)` along `tempToEtale`** from the two halves
of the published statement for André's group (proved from `DenseRange (X.andreToEtale hp)` and
`AndreFinIndexOpen`; `Orbicurve.tempAutExtends_of_denseRange`). -/
theorem Orbicurve.tempAutExtends_of_andre (X : Orbicurve k)
    (hd : DenseRange (X.andreToEtale hp)) (hfi : X.AndreFinIndexOpen hp) :
    ∀ σ : X.temperedPi1 ≃ₜ* X.temperedPi1, ∃ σ' : X.genuinePi1 ≃ₜ* X.genuinePi1,
      ∀ g, X.tempToEtale (σ g) = σ' (X.tempToEtale g) :=
  X.tempAutExtends_of_denseRange ((X.denseRange_andreToEtale_iff hp).1 hd)
    (X.tempFinIndexOpen_of_andre hp hfi)

end

end Iut.Anabelian
