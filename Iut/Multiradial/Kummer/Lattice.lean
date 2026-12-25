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
parts of IUT III, Theorem 3.11 (ii) that are proved for them (`thm311_ii_*`).

* `kumRegion D (n, m)`: the region of the vertex `(n, m)` in the coordinates of `Prc(n,∘D⊢_T)`,
  for the column `m ↦ ht D (n, m)` (`Kummer.kumRegion`). The region is the same for every `m`.
* `kumSplit D a v`: the Kummer isomorphism of the semi-simplified monoids modulo `μ` at
  `v ∈ V^non` (`Kummer.kumSplit v`). **It does not depend on the vertex `a`**: the Frobenius-like
  units are the model's (see `Kummer/Split.lean`); the argument `a` is kept to match the
  intended statement (`Plans/MR30Phase1.md` §1) and is unused.
* `kumMOD D a`: `F_mod^× ≃ M^⊛_mod((ht D a).Dcirc)` (`Kummer.kumMOD`), conditional on the
  Phase I hypotheses `hEl`, `hDGC` (`hS` derived, `hj` a condition on `D`).

**`thm311_ii_a_upperSemi`, `thm311_ii_a_kummer`, `thm311_ii_b_equivariant`, `thm311_ii_b_gen`,
`thm311_ii_c_MOD`** are **not** IUT III, Theorem 3.11 (ii). They are
* (a) `kumRegion_upperSemiCompatible` (holds by construction: the possible images of the output
  region are the whole log-shells) and `kummer_image_kumRegionV` (proved: the Kummer isomorphism
  maps the étale-like region of each factor onto the Frobenius-like units and log-iterates of
  the column; IUT III, Prop. 3.5 (ii)(a) for one factor, `j = 0`, `V^non`);
* (b) `kumSplit_gen` with `gaussRun_coric` (holds by construction) and `kumUnits_smul` (proved,
  `G_v`-equivariance);
* (c) `kumMOD_MOD` (`M^⊛_MOD` of every vertex, through the Kummer isomorphism, is the datum (c)
  of the raw output; from `frobMOD_eq_modRun` and `kumMOD_loc`, by construction).

Missing for Theorem 3.11 (ii): the log-volume clause of (a) (Prop. 3.9), the tensor packets and
`V^arc`, the splitting monoids `Ψ^⊥_{F_LGP}` of (b), and the non-compatibility of `M_mod` in (c)
(work package WP-ii; for (b) also the Gaussian monoids on the HTs and the evaluation sections at
the genuine `Π_v`, WP-H2 and WP-B2a; `thetaClassV` of WP-B0c exists but is not used here).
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

/-- (a) of the partial Theorem 3.11 (ii), upper semi-compatibility. Holds by construction. -/
theorem thm311_ii_a_upperSemi (n : ℤ) :
    UpperSemiCompatible (fun m => kumRegion D (n, m))
      (MRRep.possibleRegion (reg D (coricProc D n)) (alg D (coricProc D n))) :=
  Kummer.kumRegion_upperSemiCompatible (fun m => ht D (n, m)) n

/-- (a) of the partial Theorem 3.11 (ii), the Kummer image of each factor (proved). -/
theorem thm311_ii_a_kummer (n m : ℤ) (t : ZMod D.ℓ) (v : Vnon D) :
    kummerTaut' v '' Kummer.kumRegionV (fun m' => ht D (n, m')) m t v =
      Kummer.frobRegion (fun m' => ht D (n, m')) m t v :=
  Kummer.kummer_image_kumRegionV (fun m' => ht D (n, m')) m t v

/-- (b) of the partial Theorem 3.11 (ii), `G_v`-equivariance of `kumSplit` (proved). -/
theorem thm311_ii_b_equivariant (a : ℤ × ℤ) (v : Vnon D) (σ : Gv D v) (x : Kummer.FrobSSMu v) :
    kumSplit D a v (σ • x.1, x.2) =
      (oxMuMap (conjCont σ) (kumSplit D a v x).1, (kumSplit D a v x).2) :=
  Kummer.kumSplit_smul v σ x

/-- (b) of the partial Theorem 3.11 (ii), generator and raw datum (b). Holds by construction. -/
theorem thm311_ii_b_gen (a : ℤ × ℤ) (v : Vnon D) (j : Fin (lstar D + 1)) (t : Fin (j + 1)) :
    kumSplit D a v (1, Multiplicative.ofAdd 1) =
        Kummer.envSSMu (Gv D v) (1, Multiplicative.ofAdd 1) ∧
      Raw.gaussRun D (coricProc D a.1) j t v =
        Shell.mk CategoryTheory.Equivalence.refl
          (formalEval (Gv D v) (Fin (lstar D)) (gaussWt D) (1, Multiplicative.ofAdd 1)) :=
  ⟨Kummer.kumSplit_gen v, Kummer.gaussRun_coric v a.1 j t⟩

/-- (c) of the partial Theorem 3.11 (ii): the localisations of `kumMOD` at the vertex `a`, over
all of `F_mod^×`, form the datum (c) of the raw output (`frobMOD_eq_modRun`, `kumMOD_loc`). -/
theorem thm311_ii_c_MOD (a : ℤ × ℤ) (P : Input D) :
    Set.range (fun x : (Fmod D)ˣ =>
      locMod D (Kummer.kumModEt (ht D a) (kumMOD hEl hS hDGC hj a x) : Fmod D)) =
        Raw.modRun D P :=
  Kummer.kumMOD_MOD hEl hS hDGC hj (ht D a) P

end Phase1

end Iut.Multiradial

end
