/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Global.KummerMMOD
import Iut.Multiradial.Main
import Iut.Multiradial.Theater.HT

/-!
# Global Kummer isomorphisms of `M^⊛_mod`, `M^⊛_MOD`, `kumMOD` (MR30 Phase I, WP-K)

IUT III, Proposition 3.10 (`references/iut3.txt`, l.8560–8660), (i): "for each `n, m ∈ ℤ`, we
obtain 'Kummer isomorphisms' of fields, monoids, Frobenioids, and `F⊩`-prime-strips […]
`(n,mM^⊛_MOD)_α ⥲ M^⊛_MOD(n,∘HT^{D-Θ±ellNF})_α`; […] `(n,mM^⊛_mod)_α ⥲
M^⊛_mod(n,∘HT^{D-Θ±ellNF})_α`", compatible with "the Kummer isomorphisms of labeled data […]
`(n,m′M^⊛_mod)_j ⥲ M^⊛_mod(n,∘D^⊚)_j` […] [cf. [IUTchII], Corollary 4.6, (iii); [IUTchII],
Corollary 4.8, (ii)]".

## What is constructed, and from which inputs

For a Hodge theater `A : HT D` (a vertex of the log-theta-lattice), `A.Dcirc` is the base
category `†D^⊚` of its `†F^⊚` (WP-H2).

* **The Frobenius-like `M^⊛_mod` of `A`** is `F_mod^×` of the model: the number field of the
  Frobenioid `†F^⊚` is not extracted from the abstract category (`NFGlobal` records an
  isomorphism with the model `F^⊚`, WP-H2), as for the local units (WP-L).
* **`kumModEt A`** `: M^⊛_mod(†D^⊚) → F_mod^×` (WP-C2's `kumFmod` at `A.Dcirc`): an étale-like
  Kummer class is read as an element of `F_mod^×`. **Surjective, unconditional**
  (`kumModEt_surjective`, from WP-C2's `kumFmod_surjective`, Kummer faithfulness of number
  fields).
* **`kumMOD A`** `: F_mod^× ≃ M^⊛_mod(†D^⊚)`: the Kummer isomorphism, Frobenius-like to
  étale-like (Prop. 3.10 (i) for `M^⊛_mod`; IUT II Cor. 4.8 (ii)), the inverse of WP-C2's
  `kumFmodEquiv`. **Conditional** on the Phase I named hypotheses `hEl` ([AbsTopI] Thm 1.7 (iii)),
  `hDGC` ([LocAn] Thm A), `hS` (derived from `hDGC`, curves-jacobian's `belyiCusp_spec`), and
  the `j`-condition `hj` of IUT I, Def. 3.1, which give injectivity (`Mmod.allRelated`: every
  automorphism of `π₁(C̲_K)` extends to an inner automorphism of `π₁(†D^⊛)`).
  **Dependency:** `A` enters only through `A.Dcirc` (the étale-like side); the Frobenius-like side
  is `F_mod^×` for every vertex.
* **`kumMOD_MOD`, `MMODk_vertex`** (Prop. 3.10 (i) for `M^⊛_MOD` against the raw output (c)):
  the étale-like `M^⊛_MOD(†D^⊚)` of every vertex, i.e. the localisations
  `(x_v)_{v ∈ V} ∈ ∏_{v ∈ V} K_v` of the Kummer classes, is **equal** to the datum (c) of
  WP-RAW's raw output (`Raw.modRun`, which is `M^⊛_MOD(∘D^⊚)` at the tautological `∘D^⊚`), and
  the Kummer isomorphism preserves the localisations. **Proved**, unconditionally for
  `MMODk_vertex` (both sides are the image of `F_mod^×`, `MMODk_eq`); `kumMOD_loc` (the
  localisation of `kumMOD A x` is that of `x`) holds by construction (`kumMOD` is the inverse of
  the reading `kumFmod`).

## Not done

* The per-label copies `α ∈ A ⊆ J` and the embedding of `M^⊛_MOD` into the packets
  `I^ℚ(S^±_{j+1}; n,∘D⊢_{V_ℚ})` (WP-RAW "missing"); the Frobenioids `F^⊛_mod`, `F^⊛_MOD`, the
  `F⊩`-prime-strips of Prop. 3.10 (i); the non-compatibility of `M_mod` with the log-links
  (Theorem 3.11 (ii)(c), second half; WP-ii).
-/

noncomputable section

namespace Iut.Multiradial.Kummer

open CategoryTheory NumberField Iut.HodgeTheater Iut.Multiradial.Theater Iut.Multiradial.Global
  Iut.Frobenioid Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.Thm19 Belyi.Anabelian

variable {D : InitialThetaData.{0}}

/-- **The étale-like reading of `M^⊛_mod` at a vertex** (WP-C2's `kumFmod` at `†D^⊚ = A.Dcirc`): a
Kummer class of `M^⊛_mod(†D^⊚)` read as an element of `F_mod^×`. -/
def kumModEt (A : HT D) : MmodKum D A.Dcirc → (Fmod D)ˣ := kumFmod A.Dcirc

/-- Every element of `F_mod^×` has a Kummer class at every vertex (unconditional; WP-C2's
`kumFmod_surjective`). -/
theorem kumModEt_surjective (A : HT D) : Function.Surjective (kumModEt A) :=
  kumFmod_surjective A.Dcirc

/-- **`M^⊛_MOD` of every vertex is the datum (c) of the raw output** (IUT III, Prop. 3.10 (i) for
`M^⊛_MOD`, against Theorem 3.11 (i)(c)): the localisations at all `v ∈ V` of the étale-like Kummer
classes of `†D^⊚ = A.Dcirc` form exactly `Raw.modRun D P` (for every input `P`). Proved,
unconditionally: both are the image of `F_mod^×` (`MMODk_eq`). -/
theorem MMODk_vertex (A : HT D) (P : Input D) : MMODk A.Dcirc = Raw.modRun D P := by
  change MMODk A.Dcirc = MMODk (DCircCat.ofThetaData D)
  rw [MMODk_eq, MMODk_eq]

/-- **The Frobenius-like `M^⊛_MOD` of a vertex, localised, is the datum (c) of the raw output**:
the image of `F_mod^×` in `∏_{v ∈ V} K_v`. Unconditional (`MMODk_eq`). -/
theorem frobMOD_eq_modRun (P : Input D) :
    Set.range (fun x : (Fmod D)ˣ => locMod D (x : Fmod D)) = Raw.modRun D P :=
  (MMODk_eq (DCircCat.ofThetaData D)).symm

section Phase1

variable (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
  (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
  (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
  (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))

/-- **`kumMOD A`: the Kummer isomorphism `M^⊛_mod(Frobenius-like) ⥲ M^⊛_mod(†D^⊚)` at the vertex
`A`** (IUT III, Prop. 3.10 (i); IUT II, Cor. 4.8 (ii)): `F_mod^×` to the étale-like Kummer classes
of `A.Dcirc`, the inverse of WP-C2's `kumFmodEquiv`. Conditional on the Phase I hypotheses of
`kumFmodEquiv`. -/
def kumMOD (A : HT D) : (Fmod D)ˣ ≃ MmodKum D A.Dcirc :=
  (kumFmodEquiv hEl hS hDGC hj A.Dcirc).symm

/-- `kumMOD` is inverse to the étale-like reading. Holds by construction. -/
theorem kumModEt_kumMOD (A : HT D) (x : (Fmod D)ˣ) :
    kumModEt A (kumMOD hEl hS hDGC hj A x) = x :=
  (kumFmodEquiv hEl hS hDGC hj A.Dcirc).apply_symm_apply x

/-- **The Kummer isomorphism preserves the localisations**: `kumMOD A x` has the local components
of `x` at every `v ∈ V`. Holds by construction (`kumModEt_kumMOD`). -/
theorem kumMOD_loc (A : HT D) (x : (Fmod D)ˣ) :
    locMod D (kumModEt A (kumMOD hEl hS hDGC hj A x) : Fmod D) = locMod D (x : Fmod D) := by
  rw [kumModEt_kumMOD]

/-- **IUT III, Prop. 3.10 (i), `M^⊛_MOD`, compatibility with the raw output (c)**: the Kummer
isomorphism at any vertex `A` carries the Frobenius-like `F_mod^×` into the datum (c)
(`Raw.modRun`), and every element of the datum is reached. From `frobMOD_eq_modRun` and `kumMOD_loc`
(by construction), not from `MMODk_vertex`. -/
theorem kumMOD_MOD (A : HT D) (P : Input D) :
    Set.range (fun x : (Fmod D)ˣ => locMod D (kumModEt A (kumMOD hEl hS hDGC hj A x) : Fmod D)) =
      Raw.modRun D P := by
  rw [← frobMOD_eq_modRun P]
  exact congrArg Set.range (funext fun x => kumMOD_loc hEl hS hDGC hj A x)

end Phase1

end Iut.Multiradial.Kummer

end
