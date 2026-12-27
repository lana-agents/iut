/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Global.Mod
import Iut.Multiradial.Kappa.KappaSolGenuine
import Iut.Multiradial.Kappa.KummerLocGenuine
import Iut.Multiradial.Kappa.RatSurjMod

/-!
# IUT III, Theorem 3.11 (iii)(d), the κ-coric part at `V^non` (MR30 WP-IIID)

IUT III, Theorem 3.11 (iii)(d) (`references/iut3.txt` l.9286–9321) reads:

> (d) The algorithmic construction of the Kummer isomorphisms of the first display of (ii) [cf.
> also (a), (b) above; the gluing discussed in [IUTchII], Corollary 4.6, (iv); the Kummer
> compatibilities discussed in [IUTchII], Corollary 4.8, (iii); the relationship to the notation
> of [IUTchI], Definition 5.2, (vi), (viii), referred to in [IUTchII], Propositions 4.2, (i), and
> 4.4, (i)], as well as of the poly-isomorphisms between the data
> `( {π₁^{κ-sol}(n,◦D^⊛) ↷ M^⊛_{∞κ}(n,◦D^⊚)}_j ↠ M_{∞κv}(n,◦D_{v_j})`
> `⊆ M_{∞κ×v}(n,◦D_{v_j}) )_{v∈V}`
> `≅ ( {π₁^{κ-sol}(n+1,◦D^⊛) ↷ M^⊛_{∞κ}(n+1,◦D^⊚)}_j ↠ M_{∞κv}(n+1,◦D_{v_j})`
> `⊆ M_{∞κ×v}(n+1,◦D_{v_j}) )_{v∈V}`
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

## The input `AbsTopIIIThm19Rat` (introduced as a named debt by WP-IIID; proved by WP-SGA)

IUT I, Example 5.1 (i) (`references/iut1.txt` l.7445–7458): "by applying [AbsTopIII],
Theorem 1.9 — cf., especially, the construction of the Belyi cuspidalizations of [AbsTopIII],
Theorem 1.9, (a), and of the field "`K^×_{Z_NF} ∪ {0}`" of [AbsTopIII], Theorem 1.9, (d), (e) —
we conclude that we may construct group-theoretically from `π₁(†D^⊚)`, in a functorial fashion,
an isomorph `π₁^{rat}(†D^⊛) (↠ π₁(†D^⊛))` of the absolute Galois group of the function field of
`C_{F_mod}` [i.e., equipped with its natural surjection to `π₁(†D^⊛)` and well-defined up to
inner automorphisms determined by elements of the kernel of this natural surjection]".
[AbsTopIII] Theorem 1.9 (`references/abstop3.txt` l.1965–2050) is quoted in the docstring of
`AbsTopIIIThm19Rat`.

`AbsTopIIIThm19Rat D` states only the **existence of a surjection**
`pr : Gal(\bar{L}_C / F_mod(x)) ↠ π₁(C_{F_mod})` that is continuous and compatible with the
projections to `Gal(F̄/F_mod)`. Here `Gal(\bar{L}_C/F_mod(x))` is the genuine absolute Galois group
of the function field `F_mod(x)` of `C_{F_mod}` (WP-KAPPA2's `GalMod D`), and `π₁(C_{F_mod})` is
iut's genuine `piCmod D`. The name is historical (WP-IIID). The statement is **proved** here
(`absTopIIIThm19Rat`, WP-SGA), and it is no longer a conjunct of `Phase1Hyp`.
The surjection used is `prRat D` (`Kappa/RatSurjMod.lean`). It is the quotient map
`Gal(Ω/F_mod(x)) ↠ Gal(Ω/F_mod(x)) ⧸ ⟨⟨inertia⟩⟩` (`Ω = K(Ē_mod)^alg`, curves-jacobian's model of
`π₁(C_{F_mod})`, `genuinePi1HemiEquiv`), composed with conjugation by a field isomorphism
`\bar{L}_C ≃ Ω` that extends `F̄(x) → Ω`, `c ↦ c`, `x ↦ x`. This isomorphism is **a choice**; on
`F̄` it is fixed by the identification `F̄ ≅ constFmod` that `piCmodPr` already uses.
So it is the classical natural surjection, up to this choice.
**The results below hold for every `pr` with the stated properties.** The group-theoretic
reconstruction of `π₁^{rat}(†D^⊛)` and of `M^⊛_{∞κ}(†D^⊚)` from an **abstract** `π₁(†D^⊚)`
(the actual content of [AbsTopIII] Thm. 1.9 used in IUT I Ex. 5.1 (i)) is not formalised.
Instead, the pair is the genuine one, `π₁^{rat} = GalMod D` acting on `M^{∞κ} = MInfKappa D`,
read on an abstract `D^⊚` through identifications `†D^⊚ ≌ B(π₁(C̲_K))⁰`.
Where Mochizuki uses the functoriality of Theorem 1.9, this file uses Phase I's
`Mmod.allRelated`: every automorphism of `π₁(C̲_K)` is conjugation by an element of
`N(π₁(C̲_K)) ⊆ π₁(C_{F_mod})`, from the named inputs `hEl`, `hDGC`, `hS`, `hj`. It then lifts
that element along `pr`.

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

/-- **The natural surjection `π₁^{rat}(C_{F_mod}) ↠ π₁(C_{F_mod})`, as an existence statement**
(introduced by WP-IIID as the named debt `AbsTopIIIThm19Rat`; **proved** by WP-SGA as
`absTopIIIThm19Rat`, so it is no longer a debt). IUT I, Example 5.1 (i),
`references/iut1.txt` l.7445–7458, uses this surjection and attributes its group-theoretic
construction from `π₁(†D^⊚)` to [AbsTopIII], Theorem 1.9 (a), (d), (e).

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
constants `F̄` (`KSol.coef`). This is the part of the quoted statements that is used. The name is
historical: this statement is **not** [AbsTopIII] Thm. 1.9. It is the classical fact that the
absolute Galois group of the function field surjects onto the étale fundamental group (SGA 1,
Exp. V, Prop. 8.2, as cited by WP-IIID; not checked against the text here). In the library it
holds because `piCmod D` is a quotient of a Galois group `Gal(Ω/F_mod(x))` of an algebraic
closure `Ω` of `F_mod(x)` (`GaloisPi1.pi1`). The
group-theoretic reconstruction from an abstract `π₁(†D^⊚)` is **not** formalised; it is replaced
by the Phase I input `Mmod.allRelated` (see the module docstring). -/
def AbsTopIIIThm19Rat : Prop :=
  ∃ pr : GalMod D →* HodgeTheater.piCmod D, Continuous pr ∧ Function.Surjective pr ∧
    ∀ σ : GalMod D, HodgeTheater.piCmodPr D (pr σ) = coef σ

/-- **`AbsTopIIIThm19Rat D` holds** (WP-SGA): witnessed by `prRat D` (`Kappa/RatSurjMod.lean`),
the quotient map `Gal(Ω/F_mod(x)) ↠ π₁(C_{F_mod})` composed with conjugation by a chosen
isomorphism `\bar{L}_C ≃ Ω` over `F̄(x) → Ω`. Proved: `continuous_prRat`, `prRat_surjective`,
`piCmodPr_prRat`. -/
theorem absTopIIIThm19Rat : AbsTopIIIThm19Rat D :=
  ⟨prRat D, continuous_prRat D, prRat_surjective D, piCmodPr_prRat D⟩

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

/-- **The poly-isomorphism of κ-coric pairs induced by an isomorphism `a : A ⟶ B` of `D^⊚`s,
read through identifications `eA`, `eB` with `B(π₁(C̲_K))⁰`**: the `γ ∈ π₁^{rat}` with
`pr γ ∈ N(π₁(C̲_K))` such that, for a representative `f` of `a`,
`eB ≅ (f⁻¹ ⋙ eA) ⋙ (conj (pr γ))_*`. Each such `γ` acts on `π₁^{rat} ↷ M^{∞κ}` by
`(π, f) ↦ (γπγ⁻¹, γ f)` (`Genuine.pairIso`). A definition; it uses `A`, `B` only through `eA`,
`eB`, the class `a`, and `pr`, and no `F^{⊢×μ}`-prime-strip. -/
def kapPoly {A B : DCircCat D} (a : A ⟶ B) (eA : A.C ≌ dCircModel D) (eB : B.C ≌ dCircModel D) :
    Set (GalMod D) :=
  {γ | ∃ hγ : γ ∈ normRat pr, ∃ f : A.C ≌ B.C, CatIsom.mk f = a ∧
    Nonempty (eB.functor ≅ (f.symm.trans eA).functor ⋙
      OrbitObj.isoFunctor (contAutOf (conjCK D) (continuous_conjCK D) (toNorm pr ⟨γ, hγ⟩)))}

/-- **`kapPoly` depends only on `pr γ`**: with `γ`, every `γ'` with `pr γ' = pr γ` lies in it.
Proved (formal). -/
theorem mem_kapPoly_of_pr_eq {A B : DCircCat D} {a : A ⟶ B} {eA : A.C ≌ dCircModel D}
    {eB : B.C ≌ dCircModel D} {γ γ' : GalMod D} (hγ : γ ∈ kapPoly pr a eA eB)
    (he : pr γ' = pr γ) : γ' ∈ kapPoly pr a eA eB := by
  obtain ⟨hn, f, hf, hi⟩ := hγ
  have hn' : γ' ∈ normRat pr := by
    change pr γ' ∈ normCK D
    rw [he]; exact hn
  have e : toNorm pr ⟨γ', hn'⟩ = toNorm pr ⟨γ, hn⟩ := Subtype.ext he
  exact ⟨hn', f, hf, by rw [e]; exact hi⟩

/-- **The indeterminacy "inner automorphisms determined by elements of the kernel of this natural
surjection"** (IUT I, Ex. 5.1 (i)): `kapPoly` is a union of cosets of `ker pr`. Proved. -/
theorem kapPoly_mul_ker {A B : DCircCat D} {a : A ⟶ B} {eA : A.C ≌ dCircModel D}
    {eB : B.C ≌ dCircModel D} {γ k : GalMod D} (hγ : γ ∈ kapPoly pr a eA eB)
    (hk : k ∈ pr.ker) : γ * k ∈ kapPoly pr a eA eB ∧ k * γ ∈ kapPoly pr a eA eB := by
  rw [MonoidHom.mem_ker] at hk
  exact ⟨mem_kapPoly_of_pr_eq pr hγ (by rw [map_mul, hk, mul_one]),
    mem_kapPoly_of_pr_eq pr hγ (by rw [map_mul, hk, one_mul])⟩

/-- **The identity of a `D^⊚` induces the identity of the κ-coric pair** (`1 ∈ kapPoly (𝟙 A)`).
Proved. -/
theorem one_mem_kapPoly {A : DCircCat D} (eA : A.C ≌ dCircModel D) :
    (1 : GalMod D) ∈ kapPoly pr (𝟙 A) eA eA := by
  have hn : (1 : GalMod D) ∈ normRat pr := (normRat pr).one_mem
  have e : toNorm pr ⟨1, hn⟩ = 1 := map_one (toNorm pr)
  refine ⟨hn, CategoryTheory.Equivalence.refl, rfl, ?_⟩
  rw [e]
  exact ⟨(Functor.rightUnitor eA.functor).symm ≪≫
    Functor.isoWhiskerLeft eA.functor (isoFunctorOne (conjCK D) (continuous_conjCK D)).symm⟩

/-- **Functoriality**: `kapPoly b * kapPoly a ⊆ kapPoly (a ≫ b)`. Proved. -/
theorem kapPoly_comp {A B C : DCircCat D} {a : A ⟶ B} {b : B ⟶ C} {eA : A.C ≌ dCircModel D}
    {eB : B.C ≌ dCircModel D} {eC : C.C ≌ dCircModel D} {γ γ' : GalMod D}
    (hγ : γ ∈ kapPoly pr a eA eB) (hγ' : γ' ∈ kapPoly pr b eB eC) :
    γ' * γ ∈ kapPoly pr (a ≫ b) eA eC := by
  obtain ⟨hn, f, rfl, ⟨i⟩⟩ := hγ
  obtain ⟨hn', f', rfl, ⟨j⟩⟩ := hγ'
  have hm : γ' * γ ∈ normRat pr := (normRat pr).mul_mem hn' hn
  have e : toNorm pr ⟨γ' * γ, hm⟩ = toNorm pr ⟨γ', hn'⟩ * toNorm pr ⟨γ, hn⟩ :=
    map_mul (toNorm pr) ⟨γ', hn'⟩ ⟨γ, hn⟩
  refine ⟨hm, f.trans f', ?_, ?_⟩
  · rw [DCircCat.comp_def, CatIsom.trans_mk]
  · rw [e]
    exact ⟨j ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft f'.inverse i) _ ≪≫
      Functor.isoWhiskerLeft (f'.inverse ⋙ f.inverse ⋙ eA.functor)
        (isoFunctorMul (conjCK D) (continuous_conjCK D) _ _).symm⟩

/-- **Every isomorphism of `D^⊚`s induces a poly-isomorphism of the κ-coric pairs**:
`kapPoly pr a eA eB` is nonempty, for `pr` surjective and any two identifications of `B` related
by conjugation by `N(π₁(C̲_K))` (Phase I: `Mmod.allRelated`). Proved: the conjugating element is
lifted along `pr`. -/
theorem kapPoly_nonempty (hsurj : Function.Surjective pr) {A B : DCircCat D}
    (hB : HShell.AllRelated (conjCK D) (continuous_conjCK D) B.C) (a : A ⟶ B)
    (eA : A.C ≌ dCircModel D) (eB : B.C ≌ dCircModel D) : (kapPoly pr a eA eB).Nonempty := by
  obtain ⟨f, hf⟩ := CatIsom.mk_surjective (show CatIsom A.C B.C from a)
  obtain ⟨g, ⟨i⟩⟩ := hB (f.symm.trans eA) eB
  obtain ⟨γ, hγ⟩ := hsurj g
  have hn : γ ∈ normRat pr := by
    change pr γ ∈ normCK D
    rw [hγ]; exact g.2
  have e : toNorm pr ⟨γ, hn⟩ = g := Subtype.ext hγ
  exact ⟨γ, hn, f, hf, by rw [e]; exact ⟨i⟩⟩

end Poly

/-! ### Every element of `π₁^{rat}` is an automorphism of the κ-coric pairs -/

/-- **`γ ∈ π₁^{rat}` maps `M^{∞κ}` bijectively onto itself.** Proved (WP-KAPPA2's
`apply_mem_MInfKappa` for `γ` and `γ⁻¹`). -/
theorem apply_mem_MInfKappa_iff (γ : GalMod D) (f : LbarC D) :
    γ f ∈ MInfKappa D ↔ f ∈ MInfKappa D := by
  refine ⟨fun h => ?_, apply_mem_MInfKappa D γ⟩
  have := apply_mem_MInfKappa D γ⁻¹ h
  rwa [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at this

/-- `γ ∈ π₁^{rat}` fixes the elements of `U_L = F_mod^×` (as scalars in `\bar{L}_C`). Proved. -/
lemma apply_C_ULmod (γ : GalMod D) {c : D.Fbarˣ} (hc : c ∈ ULmod D) :
    γ (algebraMap (RatFunc D.Fbar) (LbarC D) (RatFunc.C (c : D.Fbar))) =
      algebraMap (RatFunc D.Fbar) (LbarC D) (RatFunc.C (c : D.Fbar)) := by
  obtain ⟨x, rfl⟩ := hc
  have e : ∀ y : D.Fbar, algebraMap (RatFunc D.Fbar) (LbarC D) (RatFunc.C y) =
      algebraMap D.Fbar (LbarC D) y := fun y => by
    rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
  rw [e, ← coef_commutes]
  congr 1
  exact (coef γ).commutes (x : Fmod D)

/-- **`γ ∈ π₁^{rat}` maps `M^{∞κ×}` bijectively onto itself.** Proved (`U_L` is fixed). -/
theorem apply_mem_MInfKappaTimes_iff (γ : GalMod D) (f : LbarC D) :
    γ f ∈ MInfKappaTimes D ↔ f ∈ MInfKappaTimes D := by
  have key : ∀ (γ : GalMod D) (f : LbarC D), f ∈ MInfKappaTimes D → γ f ∈ MInfKappaTimes D := by
    rintro γ f ⟨c, hc, hf⟩
    refine ⟨c, hc, ?_⟩
    have := apply_mem_MInfKappa D γ hf
    rwa [map_mul, apply_C_ULmod γ hc] at this
  refine ⟨fun h => ?_, key γ f⟩
  have := key γ⁻¹ _ h
  rwa [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at this

/-! ### The localization poly-morphism at `v ∈ V^non` is stabilized by `π₁^{rat}` -/

section Loc

variable {v : NumberField.FinitePlace (Fmod D)}

/-- **`ι ∘ γ|_{F̄}`**: the twist of an `F_mod`-embedding `ι : F̄ ↪ \bar{(F_mod)_v}` by
`γ ∈ π₁^{rat}`. -/
def LocEmb.twist (ι : LocEmb D v) (γ : GalMod D) : LocEmb D v :=
  ⟨ι.1.comp (coef γ : D.Fbar →+* D.Fbar), by
    rw [RingHom.comp_assoc, show ((coef γ : D.Fbar →+* D.Fbar)).comp
      (algebraMap (Fmod D) D.Fbar) = algebraMap (Fmod D) D.Fbar from
        RingHom.ext fun x => (coef γ).commutes x]
    exact ι.2⟩

lemma mapRat_mapRat {k k' k'' : Type*} [Field k] [Field k'] [Field k''] (κ : k →+* k')
    (ι : k' →+* k'') (h : RatFunc k) : mapRat ι (mapRat κ h) = mapRat (ι.comp κ) h := by
  rw [eq_num_div_denom h, mapRat_div, mapRat_div, mapRat_div, Polynomial.map_map,
    Polynomial.map_map]

lemma locAlg_apply (ι : LocEmb D v) (h : RatFunc D.Fbar) :
    letI := locAlg ι
    algebraMap (RatFunc D.Fbar) (KV D v) h = mapRat ι.1 h := by
  change RatFunc.mapRingHom _ _ h = _
  rw [RatFunc.coe_mapRingHom_eq_coe_map]

lemma locAlg_algebraMap_Om (ι : LocEmb D v) (h : RatFunc D.Fbar) :
    letI := locAlg ι
    algebraMap (RatFunc D.Fbar) (OmV D v) h = algebraMap (KV D v) (OmV D v) (mapRat ι.1 h) := by
  letI := locAlg ι
  change algebraMap (KV D v) (OmV D v) (algebraMap (RatFunc D.Fbar) (KV D v) h) = _
  rw [locAlg_apply]

lemma locPhi_algebraMap (ι : LocEmb D v) (Φ : LocPhi ι) (h : RatFunc D.Fbar) :
    Φ.toRingHom (algebraMap (RatFunc D.Fbar) (LbarC D) h) =
      algebraMap (KV D v) (OmV D v) (mapRat ι.1 h) := by
  letI := locAlg ι
  rw [← LocPhi.commutes, locAlg_algebraMap_Om]

/-- **`Φ ∘ γ` lies over `ι ∘ γ|_{F̄}`** for every `Φ` over `ι` and `γ ∈ π₁^{rat}`. Proved
(`γ` acts on `F̄(x)` through its coefficients, `KSol.apply_algebraMap`). -/
theorem locPhi_comp (ι : LocEmb D v) (Φ : LocPhi ι) (γ : GalMod D) :
    ∃ Φ' : LocPhi (ι.twist γ), ∀ x, Φ'.toRingHom x = Φ.toRingHom (γ x) := by
  letI := locAlg (ι.twist γ)
  refine ⟨{ toRingHom := Φ.toRingHom.comp (γ : LbarC D →+* LbarC D), commutes' := ?_ }, ?_⟩
  · intro h
    change Φ.toRingHom (γ (algebraMap (RatFunc D.Fbar) (LbarC D) h)) =
      algebraMap (RatFunc D.Fbar) (OmV D v) h
    rw [apply_algebraMap, locPhi_algebraMap, locAlg_algebraMap_Om, mapRat_mapRat]
    rfl
  · intro x
    rfl

/-- **The localization poly-morphism is stabilized by `π₁^{rat}`**: the set of all
localizations `Φ(f)` (`ι` and `Φ` over `ι` arbitrary) of `γ f` equals that of `f`. Proved. -/
theorem loc_image_eq (γ : GalMod D) (f : LbarC D) :
    {y : OmV D v | ∃ (ι : LocEmb D v) (Φ : LocPhi ι), Φ.toRingHom (γ f) = y} =
      {y | ∃ (ι : LocEmb D v) (Φ : LocPhi ι), Φ.toRingHom f = y} := by
  ext y
  constructor
  · rintro ⟨ι, Φ, rfl⟩
    obtain ⟨Φ', hΦ'⟩ := locPhi_comp ι Φ γ
    exact ⟨_, Φ', hΦ' f⟩
  · rintro ⟨ι, Φ, rfl⟩
    obtain ⟨Φ', hΦ'⟩ := locPhi_comp ι Φ γ⁻¹
    refine ⟨_, Φ', ?_⟩
    rw [hΦ', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

/-- **Every localization maps `M^{∞κ}` into `M^{∞κ}_v`** (IUT II, Cor. 4.8 (iii), the κ-part of
`M_{∞κ} → M_{∞κv}`). Proved (`IsInfKappaCoric.map`). -/
theorem loc_mem_MInfKappaV (ι : LocEmb D v) (Φ : LocPhi ι) {f : LbarC D}
    (hf : f ∈ MInfKappa D) : Φ.toRingHom f ∈ MInfKappaV D v := by
  have hg : gMod D ≠ 0 := by
    intro h; have := natDegree_gMod D; rw [h, Polynomial.natDegree_zero] at this; omega
  have := IsInfKappaCoric.map ι.1 hg Φ.toRingHom (fun h => locPhi_algebraMap ι Φ h) hf
  rwa [map_gMod] at this

end Loc

/-! ### The κ-coric part of IUT III, Theorem 3.11 (iii)(d) -/

/-- **`π₁^{rat}/κ-sol` acts trivially on `M^{∞κ}`**, so the action of `π₁^{rat}` on `M^{∞κ}`
factors through `π₁^{κ-sol}`. Proved (`M^{∞κ} ⊆ L_C(κ-sol)`). -/
theorem piKSol_apply_of_mem_MInfKappa {π : GalMod D} (hπ : π ∈ piKSolMod D) {f : LbarC D}
    (hf : f ∈ MInfKappa D) : π f = f :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hπ f (mem_LCksolMod_of_mem_MInfKappa D hf)

variable (D) in
/-- **IUT III, Theorem 3.11 (iii)(d), the κ-coric part at `V^non`, as formalised** (for a
homomorphism `pr : π₁^{rat} → π₁(C_{F_mod})`; in `thm311` it is `prRat D`, `Kappa/RatSurjMod.lean`):

1. every isomorphism `a` of `D^⊚`s (e.g. the global portion of a permutation symmetry of the
   étale-picture) induces, through any identifications `eA`, `eB`, a nonempty poly-isomorphism
   `kapPoly pr a eA eB` of the κ-coric pairs `π₁^{rat} ↷ M^{∞κ}`;
2. functoriality: `kapPoly b * kapPoly a ⊆ kapPoly (a ≫ b)`;
3. the indeterminacy: `kapPoly` is stable under the kernel of `pr` ("well-defined up to inner
   automorphisms determined by elements of the kernel", IUT I Ex. 5.1 (i));
4. every `γ ∈ π₁^{rat}` (in particular every element of `kapPoly`) is an automorphism of the
   pairs: bijective on `M^{∞κ}` and on `M^{∞κ×}`, with `γ(π f) = (γπγ⁻¹)(γ f)` (formal);
5. `π₁^{rat/κ-sol}` acts trivially on `M^{∞κ}` (the action factors through `π₁^{κ-sol}`);
6. the localization poly-morphism `M^{∞κ} → M^{∞κ}_v` at every `v ∈ V^non` (all `F_mod`-embeddings
   `ι : F̄ ↪ \bar{(F_mod)_v}` and all `Φ` over `ι`) is stabilized by every `γ ∈ π₁^{rat}`;
7. every localization maps `M^{∞κ}` into `M^{∞κ}_v`.

The compatibility with the full poly-isomorphism of `F^{⊢×μ}`-prime-strips induced by the
horizontal arrows ("stabilized with respect to arbitrary automorphisms of the domain and codomain")
holds **by construction**: nothing here depends on an `F^{⊢×μ}`-prime-strip. Not included: the
labels `j`, `V^arc`, the Kummer classes in `lim→_H H¹(H, μ_Ẑ)`, the group-theoretic construction
from an abstract `π₁(†D^⊚)` (module docstring). -/
def Thm311iiidKappa (pr : GalMod D →* HodgeTheater.piCmod D) : Prop :=
  (∀ {A B : DCircCat D} (a : A ⟶ B) (eA : A.C ≌ dCircModel D) (eB : B.C ≌ dCircModel D),
      (kapPoly pr a eA eB).Nonempty) ∧
    (∀ {A B C : DCircCat D} (a : A ⟶ B) (b : B ⟶ C) (eA : A.C ≌ dCircModel D)
      (eB : B.C ≌ dCircModel D) (eC : C.C ≌ dCircModel D) (γ γ' : GalMod D),
      γ ∈ kapPoly pr a eA eB → γ' ∈ kapPoly pr b eB eC → γ' * γ ∈ kapPoly pr (a ≫ b) eA eC) ∧
    (∀ {A B : DCircCat D} (a : A ⟶ B) (eA : A.C ≌ dCircModel D) (eB : B.C ≌ dCircModel D)
      (γ : GalMod D), γ ∈ kapPoly pr a eA eB → ∀ k ∈ pr.ker, γ * k ∈ kapPoly pr a eA eB) ∧
    (∀ γ : GalMod D, Set.BijOn γ (MInfKappa D) (MInfKappa D) ∧
      Set.BijOn γ (MInfKappaTimes D) (MInfKappaTimes D) ∧
      ∀ (π : GalMod D) (f : LbarC D), γ (π f) = (γ * π * γ⁻¹) (γ f)) ∧
    (∀ π ∈ piKSolMod D, ∀ f ∈ MInfKappa D, π f = f) ∧
    (∀ (v : NumberField.FinitePlace (Fmod D)) (γ : GalMod D) (f : LbarC D),
      {y : OmV D v | ∃ (ι : LocEmb D v) (Φ : LocPhi ι), Φ.toRingHom (γ f) = y} =
        {y | ∃ (ι : LocEmb D v) (Φ : LocPhi ι), Φ.toRingHom f = y}) ∧
    ∀ (v : NumberField.FinitePlace (Fmod D)) (ι : LocEmb D v) (Φ : LocPhi ι),
      ∀ f ∈ MInfKappa D, Φ.toRingHom f ∈ MInfKappaV D v

lemma bijOn_of_iff (γ : GalMod D) {S : Set (LbarC D)} (h : ∀ f, γ f ∈ S ↔ f ∈ S) :
    Set.BijOn γ S S :=
  ⟨fun f hf => (h f).2 hf, fun _ _ _ _ e => γ.injective e,
    fun f hf => ⟨γ.symm f, (h _).1 (by rwa [AlgEquiv.apply_symm_apply]), γ.apply_symm_apply f⟩⟩

/-- **`Thm311iiidKappa`, proved** for every surjective `pr`, given that any two identifications of
a `D^⊚` with `B(π₁(C̲_K))⁰` are related by conjugation by `N(π₁(C̲_K))` (Phase I:
`Mmod.allRelated`, from `hEl`, `hDGC`, `hS`, `hj`). -/
theorem thm311iiidKappa (pr : GalMod D →* HodgeTheater.piCmod D)
    (hsurj : Function.Surjective pr)
    (hAll : ∀ B : DCircCat D, HShell.AllRelated (conjCK D) (continuous_conjCK D) B.C) :
    Thm311iiidKappa D pr :=
  ⟨fun a eA eB => kapPoly_nonempty pr hsurj (hAll _) a eA eB,
    fun _ _ _ _ _ _ _ hγ hγ' => kapPoly_comp pr hγ hγ',
    fun _ _ _ _ hγ _ hk => (kapPoly_mul_ker pr hγ hk).1,
    fun γ => ⟨bijOn_of_iff γ (apply_mem_MInfKappa_iff γ),
      bijOn_of_iff γ (apply_mem_MInfKappaTimes_iff γ), (pairIso D γ).2.2⟩,
    fun _ hπ _ hf => piKSol_apply_of_mem_MInfKappa hπ hf,
    fun _ γ f => loc_image_eq γ f,
    fun _ ι Φ _ hf => loc_mem_MInfKappaV ι Φ hf⟩

end Iut.Multiradial.Kappa.Genuine
