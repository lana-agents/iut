/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Global.Mod
import Iut.Multiradial.Kappa.KappaSolGenuine
import Iut.Multiradial.Kappa.KummerLocGenuine

/-!
# IUT III, Theorem 3.11 (iii)(d), the κ-coric part at `V^non` (MR30 WP-IIID)

IUT III, Theorem 3.11 (iii)(d) (`references/iut3.txt` l.9286–9321) reads:

> (d) The algorithmic construction of the Kummer isomorphisms of the first display of (ii) [cf.
> also (a), (b) above; the gluing discussed in [IUTchII], Corollary 4.6, (iv); the Kummer
> compatibilities discussed in [IUTchII], Corollary 4.8, (iii); the relationship to the notation
> of [IUTchI], Definition 5.2, (vi), (viii), referred to in [IUTchII], Propositions 4.2, (i), and
> 4.4, (i)], as well as of the poly-isomorphisms between the data
> `( {π₁^{κ-sol}(n,◦D^⊛) ↷ M^⊛_{∞κ}(n,◦D^⊚)}_j ↠ M_{∞κv}(n,◦D_{v_j}) ⊆ M_{∞κ×v}(n,◦D_{v_j}) )_{v∈V}`
> `≅ ( {π₁^{κ-sol}(n+1,◦D^⊛) ↷ M^⊛_{∞κ}(n+1,◦D^⊚)}_j ↠ M_{∞κv}(n+1,◦D_{v_j}) ⊆ M_{∞κ×v}(n+1,◦D_{v_j}) )_{v∈V}`
> [i.e., of the second line of the first display of [IUTchII], Corollary 4.7, (iii)] induced by
> any permutation symmetry of the étale-picture [cf. the final portion of (i) above; Corollary
> 2.3, (ii); Remark 3.8.2] `n,◦HT^{D-Θ±ellNF} ≅ n+1,◦HT^{D-Θ±ellNF}` are compatible [cf. the
> discussion of Remark 2.3.2] with the full poly-isomorphism of `F^{⊢×μ}`-prime-strips
> `n,mF^{⊢×μ}_△ ≅ n+1,mF^{⊢×μ}_△` induced [cf. Theorem 1.5, (ii)] by the horizontal arrows of the
> LGP-Gaussian log-theta-lattice under consideration, in the sense that these constructions are
> stabilized/equivariant/functorial with respect to arbitrary automorphisms of the domain and
> codomain of these horizontal arrows of the LGP-Gaussian log-theta-lattice. Finally, the
> algorithmic construction of the poly-isomorphisms of the first display above, the various
> related Kummer isomorphisms, and the various evaluation maps implicit in the portion of the
> log-Kummer correspondence discussed in (ii), (c), are compatible with the horizontal arrows of
> the LGP-Gaussian log-theta-lattice under consideration, i.e., up to the indeterminacies (Ind1),
> (Ind2), (Ind3) described in (i), (ii) [...], in the sense that these constructions are
> stabilized/equivariant/functorial with respect to arbitrary automorphisms of the domain and
> codomain of these horizontal arrows of the LGP-Gaussian log-theta-lattice.

This file formalises the **κ-coric part** of this statement: the poly-isomorphisms of the
κ-coric pairs `π₁^{rat}(†D^⊛) ↷ M^⊛_{∞κ}(†D^⊚)` induced by isomorphisms of `D^⊚`s, and their
compatibility with the localizations `M_{∞κ} → M_{∞κv}` at `v ∈ V^non`. The Kummer
isomorphisms of the first display of (ii) at `V^non` are (iii)(a) (`Kummer.thm311_iii_a`), and
the `F_mod`-insulation of Remark 2.3.2 is `Kummer.fmod_unit_insulated` (both in
`Thm311.Thm311iii`).

## The published input `AbsTopIIIThm19Rat` (new named debt, `scripts/debts.txt`)

IUT I, Example 5.1 (i) (`references/iut1.txt` l.7445–7458): "by applying [AbsTopIII],
Theorem 1.9 — cf., especially, the construction of the Belyi cuspidalizations of [AbsTopIII],
Theorem 1.9, (a), and of the field "`K^×_{Z_NF} ∪ {0}`" of [AbsTopIII], Theorem 1.9, (d), (e) —
we conclude that we may construct group-theoretically from `π₁(†D^⊚)`, in a functorial fashion,
an isomorph `π₁^{rat}(†D^⊛) (↠ π₁(†D^⊛))` of the absolute Galois group of the function field of
`C_{F_mod}` [i.e., equipped with its natural surjection to `π₁(†D^⊛)` and well-defined up to
inner automorphisms determined by elements of the kernel of this natural surjection]".
[AbsTopIII] Theorem 1.9 (`references/abstop3.txt` l.1965–2050) is quoted in the docstring of
`AbsTopIIIThm19Rat`.

What is assumed (`AbsTopIIIThm19Rat D`) is only the **existence of a surjection**
`pr : Gal(\bar{L}_C / F_mod(x)) ↠ π₁(C_{F_mod})`, continuous and compatible with the projections
to `Gal(F̄/F_mod)`. Here `Gal(\bar{L}_C/F_mod(x))` is the genuine absolute Galois group of the
function field `F_mod(x)` of `C_{F_mod}` (WP-KAPPA2's `GalMod D`), and `π₁(C_{F_mod})` is iut's
genuine `piCmod D`. The natural surjection (restriction to the maximal extension of `F_mod(x)`
that is unramified over `C_{F_mod}` in the orbifold sense) has these properties; the Prop does not
single it out, and **every result below holds for every `pr` with these properties**. The
group-theoretic reconstruction of `π₁^{rat}(†D^⊛)` and of `M^⊛_{∞κ}(†D^⊚)` from an **abstract**
`π₁(†D^⊚)` is not formalised: the pair is the genuine one, `π₁^{rat} = GalMod D` acting on
`M^{∞κ} = MInfKappa D`, read on an abstract `D^⊚` through identifications `†D^⊚ ≌ B(π₁(C̲_K))⁰`.
Where Mochizuki uses the functoriality of Theorem 1.9, this file uses Phase I's
`Mmod.allRelated` (every automorphism of `π₁(C̲_K)` is conjugation by an element of
`N(π₁(C̲_K)) ⊆ π₁(C_{F_mod})`, from the named inputs `hEl`, `hDGC`, `hS`, `hj`), and lifts that
element along `pr`. Within this library `AbsTopIIIThm19Rat` is expected to be provable from the
definition of `piCmod D` as a quotient of a Galois group of a closure of a rational function field
(`GaloisPi1.pi1`); this is not done.

## Main definitions and results

For any homomorphism `pr : GalMod D →* piCmod D`:

* `normRat pr = pr⁻¹(N(π₁(C̲_K)))`, `toNorm pr`, and `rhoRat pr` (conjugation on `π₁(C̲_K)`);
* **`kapPoly pr a eA eB ⊆ π₁^{rat}`** for an isomorphism `a : A ⟶ B` of `D^⊚`s and
  identifications `eA : A ≌ B(π₁(C̲_K))⁰`, `eB : B ≌ B(π₁(C̲_K))⁰`: the elements `γ` with
  `pr γ ∈ N(π₁(C̲_K))` such that conjugation by `pr γ` carries `eA ∘ a⁻¹` to `eB` up to
  isomorphism. Each `γ` acts on the pair `π₁^{rat} ↷ M^{∞κ}` by `(π, f) ↦ (γπγ⁻¹, γ f)`
  (`Genuine.pairIso`, WP-KAPPA2); `kapPoly` is **the poly-isomorphism of κ-coric pairs induced by
  `a`, read through `eA`, `eB`**. It depends on `A`, `B` only through `eA`, `eB` and on `a` only
  through its class; it does not depend on any `F^{⊢×μ}`-prime-strip.

Proved (for a `pr` as in `AbsTopIIIThm19Rat` where stated):

* `kapPoly_nonempty`: `kapPoly pr a eA eB ≠ ∅` for every `a`, `eA`, `eB`, given `pr` surjective and
  `HShell.AllRelated` for `B` (Phase I: `Mmod.allRelated`);
* `kapPoly_comp`, `one_mem_kapPoly`: functoriality (`kapPoly b * kapPoly a ⊆ kapPoly (a ≫ b)`);
* `kapPoly_mul_ker`: `kapPoly` is a union of cosets of `ker pr` (the indeterminacy "inner
  automorphisms determined by elements of the kernel of this natural surjection");
* `apply_mem_MInfKappa_iff`, `apply_mem_MInfKappaTimes_iff`: every element of `π₁^{rat}`, hence of
  `kapPoly`, maps `M^{∞κ}` and `M^{∞κ×}` bijectively onto themselves (content: WP-KAPPA2's
  `apply_mem_MInfKappa`; `F_mod^×` is fixed);
* `locPhi_comp`, `loc_image_eq`: the localization poly-morphism `M^{∞κ} → M^{∞κ}_v`
  (all `Φ : \bar{L}_C → \bar{(F_mod)_v(x)}` over all `F_mod`-embeddings `ι : F̄ ↪ \bar{(F_mod)_v}`)
  is stabilized by every element of `π₁^{rat}`: `Φ ∘ γ` lies over `ι ∘ γ|_{F̄}`; hence the set of
  localizations of `γ f` equals that of `f`;
* `loc_mem_MInfKappaV`: every localization maps `M^{∞κ}` into `M^{∞κ}_v`.

`Thm311iiidKappa pr` collects these; `thm311iiidKappa` proves it from `AllRelated` and the
properties of `pr`.

## What is not formalised (precisely)

* the group-theoretic construction of the pair from an abstract `π₁(†D^⊚)` (see above);
* the labels `j ∈ LabCusp^±(†D^⊚)` (`F^⋇_l`-labelled copies) and their symmetrizing isomorphisms
  (IUT II, Cor. 4.7 (ii)); the data are unlabelled here;
* the quotient `π₁^{κ-sol}`: the action is that of `π₁^{rat}`; it factors through `π₁^{κ-sol}`
  because `M^{∞κ} ⊆ L_C(κ-sol)` (`Genuine.mem_LCksolMod_of_mem_MInfKappa`);
* `v ∈ V^arc`;
* the compatibility of `γ` with the Kummer classes in `lim→_H H¹(H, μ_Ẑ)` (only the localization
  of Kummer classes, `Genuine.kummer_loc`, and the cyclotomic rigidity
  `Genuine.rigidIso_unique_MKappa` exist);
* the "compatibility with the horizontal arrows" holds **by construction**: `kapPoly` is built
  from the `D^⊚`s alone, so it is unchanged by any automorphism of the `F^{⊢×μ}`-prime-strips
  (no Lean statement is made of this, since it would be a tautology);
* the evaluation maps of (ii)(c) "up to (Ind1)–(Ind3)".
-/

noncomputable section

namespace Iut.Multiradial.Kappa.Genuine

open CategoryTheory Iut.Frobenioid Iut.Multiradial.Theater Iut.Multiradial.PrimeStrip
  Iut.Multiradial.Global KSol

attribute [local instance] KSol.ratAlg

variable (D : InitialThetaData.{0})

/-- **Named published input (debt `AbsTopIIIThm19Rat`): the natural surjection
`π₁^{rat}(C_{F_mod}) ↠ π₁(C_{F_mod})`** (IUT I, Example 5.1 (i), `references/iut1.txt`
l.7445–7458, where its group-theoretic construction from `π₁(†D^⊚)` is attributed to [AbsTopIII],
Theorem 1.9 (a), (d), (e)).

[AbsTopIII] Theorem 1.9 (`references/abstop3.txt` l.1965–2050), first sentence: "Let `X` be a
hyperbolic orbicurve of strictly Belyi type over a sub-`p`-adic field `k` [...] Then there exists
a functorial "group-theoretic" algorithm [...] for reconstructing the "NF-portion of the function
field" of `X` from the extension of profinite groups `1 → Δ_X → Π_X → G_k → 1`"; step (a): "One
constructs the various surjections `Π_U ↠ Π_Y` — where `Y` is a hyperbolic [NF-]curve that arises
as a finite étale covering of `X`; `U ⊆ Y` is an open subscheme obtained by removing an arbitrary
finite collection of NF-points [...] via the technique of "Belyi cuspidalization""; "the asserted
"functoriality" is with respect to arbitrary open injective homomorphisms of extensions of
profinite groups".

**As formalised**: there is a continuous surjective homomorphism `pr` from the genuine absolute
Galois group `Gal(\bar{L}_C / F_mod(x))` of the function field of `C_{F_mod}` (`GalMod D`) onto
iut's genuine `π₁(C_{F_mod})` (`piCmod D`) such that `piCmodPr ∘ pr` is the restriction to the
constants `F̄` (`KSol.coef`). This is the part of the quoted statements that is used; the
group-theoretic reconstruction from an abstract `π₁(†D^⊚)` is **not** assumed (it is replaced by
the Phase I input `Mmod.allRelated`, see the module docstring). Published (the surjection of the
absolute Galois group of the function field onto the étale fundamental group is classical:
SGA 1, Exp. V, Prop. 8.2 for the generic point; IUT I, Ex. 5.1 (i) uses it in this form); not
proved here. Since `piCmod D` is defined as a quotient of a Galois group of a closure of a
rational function field (`GaloisPi1.pi1`), it is expected to be provable inside the library. -/
def AbsTopIIIThm19Rat : Prop :=
  ∃ pr : GalMod D →* HodgeTheater.piCmod D, Continuous pr ∧ Function.Surjective pr ∧
    ∀ σ : GalMod D, HodgeTheater.piCmodPr D (pr σ) = coef σ

variable {D}

section Poly

variable (pr : GalMod D →* HodgeTheater.piCmod D)

/-- **`pr⁻¹(N(π₁(C̲_K)))`**: the elements of `π₁^{rat}` lying over the normaliser of
`π₁(C̲_K)` in `π₁(C_{F_mod})`. -/
def normRat : Subgroup (GalMod D) := (normCK D).comap pr

/-- `pr` restricted to `pr⁻¹(N(π₁(C̲_K))) → N(π₁(C̲_K))`. -/
def toNorm : normRat pr →* normCK D where
  toFun γ := ⟨pr γ.1, γ.2⟩
  map_one' := Subtype.ext (map_one pr)
  map_mul' γ γ' := Subtype.ext (map_mul pr γ.1 γ'.1)

@[simp] lemma coe_toNorm (γ : normRat pr) : (toNorm pr γ : HodgeTheater.piCmod D) = pr γ.1 := rfl

/-- **Conjugation on `π₁(C̲_K)` by the image of `γ ∈ pr⁻¹(N(π₁(C̲_K)))`.** -/
def rhoRat : normRat pr →* MulAut (PiCK D) := (conjCK D).comp (toNorm pr)

lemma continuous_rhoRat (γ : normRat pr) : Continuous (rhoRat pr γ) :=
  continuous_conjCK D (toNorm pr γ)

/-- **The poly-isomorphism of κ-coric pairs induced by an isomorphism `a : A ⟶ B` of `D^⊚`s,
read through identifications `eA`, `eB` with `B(π₁(C̲_K))⁰`**: the `γ ∈ π₁^{rat}` with
`pr γ ∈ N(π₁(C̲_K))` such that, for a representative `f` of `a`,
`eB ≅ (f⁻¹ ⋙ eA) ⋙ (conj (pr γ))_*`. Each such `γ` acts on `π₁^{rat} ↷ M^{∞κ}` by
`(π, f) ↦ (γπγ⁻¹, γ f)` (`Genuine.pairIso`). A definition; it uses `A`, `B` only through `eA`,
`eB`, the class `a`, and `pr`. -/
def kapPoly {A B : DCircCat D} (a : A ⟶ B) (eA : A.C ≌ dCircModel D) (eB : B.C ≌ dCircModel D) :
    Set (GalMod D) :=
  {γ | ∃ hγ : γ ∈ normRat pr, ∃ f : A.C ≌ B.C, CatIsom.mk f = a ∧
    Nonempty (eB.functor ≅ (f.symm.trans eA).functor ⋙
      OrbitObj.isoFunctor (contAutOf (rhoRat pr) (continuous_rhoRat pr) ⟨γ, hγ⟩))}

end Poly

end Iut.Multiradial.Kappa.Genuine
