/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.Mod
import Iut.Multiradial.Kummer.Region
import Iut.Multiradial.Kummer.Split
import Iut.Multiradial.Lattice.Lattice

/-!
# The Kummer isomorphisms of the log-theta-lattice built from `D` (MR30 Phase I, WP-K)

The constructions of `Kummer/Region.lean`, `Kummer/Split.lean`, `Kummer/Mod.lean` are made for an
arbitrary vertex `A : HT D` (resp. column `H : ℤ → HT D`). This file instantiates them at the
vertices `ht D a` of WP-Λ's Gaussian log-theta-lattice (`Lattice/Lattice.lean`) and collects the
parts of IUT III, Theorem 3.11 (ii) that are proved for them (`thm311_ii_partial`).

* `kumRegion D (n, m)`: the region of the vertex `(n, m)` in the coordinates of `Prc(n,∘D⊢_T)`,
  for the column `m ↦ ht D (n, m)` (`Kummer.kumRegion`).
* `kumSplit D a v`: the Kummer isomorphism of the semi-simplified monoids modulo `μ` at
  `v ∈ V^non` (`Kummer.kumSplit v`). **It does not depend on the vertex `a`**: the Frobenius-like
  units are the model's (see `Kummer/Split.lean`); the argument `a` is kept to match the
  intended statement (`Plans/MR30Phase1.md` §1) and is unused.
* `kumMOD D a`: `F_mod^× ≃ M^⊛_mod((ht D a).Dcirc)` (`Kummer.kumMOD`), conditional on the
  Phase I hypotheses `hEl`, `hDGC` (`hS` derived, `hj` a condition on `D`).

**`thm311_ii_partial`** is **not** IUT III, Theorem 3.11 (ii). It is the conjunction of
* (a) `kumRegion_upperSemiCompatible` (holds by construction: the possible images of the output
  region are the whole log-shells) and `kummer_image_kumRegionV` (proved: the Kummer isomorphism
  maps the étale-like region of each factor onto the Frobenius-like units and log-iterates of
  the column; IUT III, Prop. 3.5 (ii)(a) for one factor, `j = 0`, `V^non`);
* (b) `kumSplit_gen` with `gaussRun_coric` (holds by construction) and `kumUnits_smul` (proved,
  `G_v`-equivariance);
* (c) `kumMOD_MOD` (`M^⊛_MOD` of every vertex, through the Kummer isomorphism, is the datum (c)
  of the raw output; from the unconditional `MMODk_vertex`).

Missing for Theorem 3.11 (ii): the log-volume clause of (a) (Prop. 3.9), the tensor packets and
`V^arc`, the splitting monoids `Ψ^⊥_{F_LGP}` of (b), and the non-compatibility of `M_mod` in (c)
(work package WP-ii, and the open WP-B0b/B0c, WP-B2a for (b)).
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory NumberField Iut.HodgeTheater Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.Multiradial.LogShell Iut.Multiradial.MonoTheta
  Iut.Multiradial.Global Iut.Frobenioid Iut.Anabelian Iut.Reconstruction
  Iut.Reconstruction.Thm19 Belyi.Anabelian

variable (D : InitialThetaData.{0})

/-- **The region of the vertex `a = (n, m)` of the log-theta-lattice** (IUT III, Prop. 3.5,
Thm. 3.11 (ii)(a)), in the coordinates of the coric procession `Prc(n,∘D⊢_T)`, for the `n`-th
column `m ↦ ht D (n, m)` (`Kummer.kumRegion`). -/
def kumRegion (a : ℤ × ℤ) : Set ((capsuleShells D).obj (coricProc D a.1)) :=
  Kummer.kumRegion (fun m => ht D (a.1, m)) a.1 a.2

/-- **The Kummer isomorphism of the semi-simplified monoids modulo `μ`** at the vertex `a`,
`v ∈ V^non` (IUT II, Cor. 4.6 (ii), unit portions). Does not depend on `a` (see the module
docstring). -/
def kumSplit (_a : ℤ × ℤ) (v : Vnon D) : Kummer.FrobSSMu v ≃* Kummer.EnvSSMu (Gv D v) :=
  Kummer.kumSplit v

section Phase1

variable {D}
variable (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
  (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
  (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
  (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))

/-- **The Kummer isomorphism of `M^⊛_mod` at the vertex `a`** (IUT III, Prop. 3.10 (i)):
`F_mod^× ≃ M^⊛_mod((ht D a).Dcirc)`, conditional on the Phase I hypotheses. -/
def kumMOD (a : ℤ × ℤ) : (Fmod D)ˣ ≃ MmodKum D (ht D a).Dcirc :=
  Kummer.kumMOD hEl hS hDGC hj (ht D a)

/-- **The parts of IUT III, Theorem 3.11 (ii) proved for the lattice built from `D`**, for the
column `n`. **Not** Theorem 3.11 (ii) itself; which conjuncts are proofs and which hold by
construction is listed in the module docstring.

(a) the regions `kumRegion D (n, m)` are upper semi-compatible with the possible images of the
region of `alg D (coricProc D n)` (by construction), and at every factor the Kummer isomorphism
maps the étale-like region onto the Frobenius-like region of the column (proved);
(b) `kumSplit` is `G_v`-equivariant (proved) and sends the Frobenius-like generator to the
generator whose formal evaluation is the datum (b) of the raw output (by construction);
(c) the localisations of `kumMOD`, over all of `F_mod^×`, form the datum (c) of the raw output. -/
theorem thm311_ii_partial (n : ℤ) :
    UpperSemiCompatible (fun m => kumRegion D (n, m))
        (MRRep.possibleRegion (reg D (coricProc D n)) (alg D (coricProc D n))) ∧
      (∀ (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D),
        kummerTaut' v '' Kummer.kumRegionV (fun m' => ht D (n, m')) m t v =
          Kummer.frobRegion (fun m' => ht D (n, m')) m t v) ∧
      (∀ (m : ℤ) (v : Vnon D) (σ : Gv D v) (x : Kummer.FrobSSMu v),
        kumSplit D (n, m) v (σ • x.1, x.2) =
          (oxMuMap (conjCont σ) (kumSplit D (n, m) v x).1, (kumSplit D (n, m) v x).2)) ∧
      (∀ (m : ℤ) (v : Vnon D) (j : Fin (lstar D + 1)) (t : Fin (j + 1)),
        kumSplit D (n, m) v (1, Multiplicative.ofAdd 1) =
            Kummer.envSSMu (Gv D v) (1, Multiplicative.ofAdd 1) ∧
          Raw.gaussRun D (coricProc D n) j t v =
            Shell.mk CategoryTheory.Equivalence.refl
              (formalEval (Gv D v) (Fin (lstar D)) (gaussWt D) (1, Multiplicative.ofAdd 1))) ∧
      ∀ m : ℤ, Set.range (fun x : (Fmod D)ˣ =>
        locMod D (Kummer.kumModEt (ht D (n, m)) (kumMOD hEl hS hDGC hj (n, m) x) : Fmod D)) =
          Raw.modRun D (coricProc D n) :=
  ⟨Kummer.kumRegion_upperSemiCompatible _ n,
    fun m t v => Kummer.kummer_image_kumRegionV _ m t v,
    fun _ v σ x => Kummer.kumSplit_smul v σ x,
    fun _ v j t => ⟨Kummer.kumSplit_gen v, Kummer.gaussRun_coric v n j t⟩,
    fun m => Kummer.kumMOD_MOD hEl hS hDGC hj (ht D (n, m)) (coricProc D n)⟩

end Phase1

end Iut.Multiradial

end
