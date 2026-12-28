/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.RawSplit
import Iut.Wall.Rss

/-!
# The theta values of `thm311` and of `thetaPilotOn` (MR30 WP-30b; ROADMAP shell #40)

`InitialThetaData.thetaPilotOn` (`Concrete/ThetaRegion.lean`) is the hand-built theta-pilot region
of the Corollary 3.12 track: at a prime `p`, capsule `i` (the label `j = i + 1`) and a tuple
`c = (v_l)_l` of places of `V` over `p`, it is the union over the (Ind2)-automorphisms `indAut` of
the images of `⋃_{l ∈ S i} q_{v_l}^{j²} · ⊗_l 𝓘_{v_l}`, the theta value `q_{v_l}^{j²}` sitting in
the tensor factor `l` (`scaleEltAt`). In `thm311` the theta values enter through the splitting
monoids `Ψ⊥ = μ_{2l} · (q_v^{j²})_j^ℕ` of (ii)(b) (`PsiLGP.perpUnits`, `PsiLGP.psiLGP`) and their
positions (b') in the packets of the raw output of (i) (`Raw.splitPosRun`, through
`Raw.modelSplitEmb`). There is no theta-pilot *region* in `thm311` and no statement about the
possible images of a Θ-pilot object under `alg`, so the comparison asked for by shell #40 ("the
possible images of the constructed Θ-pilot lie in `thetaPilotOn`") cannot be stated yet. What
can be said, and is proved here, is that both sides use **the same elements**:

* `PsiLGP.coe_gaussUnit_eq_qroot`: the generator of `Ψ⊥` at the index `i` is `q_v^{(i+1)²}`, with
  `q_v = D.qroot (D.V.sectFin v)` (by definition);
* `scaleEltAt_eq_incl_gaussUnit`: the theta value that `thetaPilotOn` places in the factor `l`
  of the capsule `i` is the inclusion `1 ⊗ ⋯ ⊗ γ_i ⊗ ⋯ ⊗ 1` of the generator `γ_i` of `Ψ⊥` at the
  place `v_l ∈ V^non` (by definition: both are `D.qroot` at `D.V.sectFin v_l`, and
  `placeSect = D.V.sectFin`); `thetaFiniteOn_eq_gaussUnit` rewrites the finite components of
  `thetaPilotOn` with it;
* `packetProj_modelSplitEmb_self`, `packetProj_modelSplitEmb_of_ne`: the position (b') of an
  element `y ∈ K_w` in the factor `t` of a packet of the raw output, projected to the summand
  `⊗_u K_{c u}` of a tuple `c`, is `1 ⊗ ⋯ ⊗ y ⊗ ⋯ ⊗ 1` (factor `t`) if `c t = w`, and `0`
  otherwise; `packetProj_splitPos_gauss`: for the generator of `Ψ⊥(w)` at the capsule `j ≥ 1`
  this is the theta value `q_w^{j²}` in the factor `t`, the element by which `thetaPilotOn`
  scales `⊗_u 𝓘_{c u}` (for the tuple indexed by the labels of `S_{j+1}`).

**What is not identified.** The summands of `thetaPilotOn` are indexed by tuples of the labels of
the capsules of the standard procession (`InitialThetaData.Lab`), those of the raw output by
`Fin (j + 1)`; the comparison above is stated at the level of the tensor factors, not of the
regions. The region of `thetaPilotOn` also contains the (Ind1)/(Ind2) saturation (all
`ℤ_p`-linear automorphisms of the log-shells, a deliberate enlargement of `Ism`) and the log-shells
themselves (Ind3); in `thm311` (ii)(a) the region of the output is the whole log-shell
(`thm311_ii_a_upperSemi`, upper semi-compatibility by construction), and the positions (b') carry
no (Ind2)-saturation and no multiplicative action. The values `q_v^{j²}` on both sides come from
`D.qroot` (the field side): neither is computed from the theta class of `Π_v`
(`Multiradial/PsiLGP.lean`).
-/

noncomputable section

namespace Iut.Multiradial

open Iut.Multiradial.Theater Iut.Multiradial.PrimeStrip Iut.Multiradial.LogShell
open scoped Pointwise

variable {D : InitialThetaData.{0}}

/-- **The generator of `Ψ⊥` at the index `i` is `q_v^{(i+1)²}`** (by definition,
`ThetaLink.gaussGen`, `EtaleTheta.lgpValue`). -/
theorem PsiLGP.coe_gaussUnit_eq_qroot (v : Vnon D) (i : Fin (Iut.Wall.nC D)) :
    ((PsiLGP.gaussUnit v i : (Kv D v)ˣ) : Kv D v) = D.qroot (D.V.sectFin v) ^ (i.1 + 1) ^ 2 :=
  rfl

/-- **The theta value of `thetaPilotOn` is the generator of `Ψ⊥`** (by definition): the
scaling element that `thetaPilotOn` places in the tensor factor `l` of the summand `c` of the
capsule `i` (`InitialThetaData.scaleEltAt`) is the inclusion `1 ⊗ ⋯ ⊗ γ_i ⊗ ⋯ ⊗ 1` (factor `l`)
of the generator `γ_i = q_v^{(i+1)²}` of the splitting monoid `Ψ⊥` of `thm311` (ii)(b)
(`PsiLGP.gaussUnit`) at the place `v = v_l ∈ V^non` of `F_mod` underlying `c l`. -/
theorem scaleEltAt_eq_incl_gaussUnit (i : Fin (Iut.Wall.nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (Iut.Wall.nC D) i →
      LocalTheory.Fiber (InitialThetaData.Fmod D) (.finite p))
    (l : InitialThetaData.Lab (Iut.Wall.nC D) i) :
    D.scaleEltAt (Iut.Wall.nC D) i p c l =
      LocalTheory.incl D.Kt p (LocalTheory.tuple D.placeSect _ c) l
        (D.V.sectFin (LocalTheory.fiberPlace _ (c l)))
        (LocalTheory.tuple_finite D.placeSect c l)
        ((PsiLGP.gaussUnit (LocalTheory.fiberPlace _ (c l)) i : (Kv D _)ˣ) : Kv D _) :=
  rfl

/-- **The finite components of `thetaPilotOn`, written with the generators of `Ψ⊥`**: at a prime
`p`, the component of the capsule `i` at the tuple `c` is the union over `indAut` of the images of
`⋃_{l ∈ S} (1 ⊗ ⋯ ⊗ γ_i(v_l) ⊗ ⋯ ⊗ 1) · ⊗_l 𝓘_{v_l}`, `γ_i(v) = PsiLGP.gaussUnit v i`. -/
theorem thetaFiniteOn_eq_gaussUnit (i : Fin (Iut.Wall.nC D))
    (S : Set (InitialThetaData.Lab (Iut.Wall.nC D) i)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (Iut.Wall.nC D) i →
      LocalTheory.Fiber (InitialThetaData.Fmod D) (.finite p)) :
    D.thetaFiniteOn (Iut.Wall.nC D) i S p c =
      ⋃ φ ∈ LocalTheory.indAut D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c),
        φ '' (⋃ l ∈ S, LocalTheory.incl D.Kt p (LocalTheory.tuple D.placeSect _ c) l
            (D.V.sectFin (LocalTheory.fiberPlace _ (c l)))
            (LocalTheory.tuple_finite D.placeSect c l)
            ((PsiLGP.gaussUnit (LocalTheory.fiberPlace _ (c l)) i : (Kv D _)ˣ) : Kv D _) •
          LocalTheory.shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) :=
  rfl

namespace Raw

/-- **The position (b') projected to its own summand**: for a tuple `c` of places over `p` and a
factor `t`, the projection to the summand `⊗_u K_{c u}` of `1 ⊗ ⋯ ⊗ (y at c t) ⊗ ⋯ ⊗ 1` is
`1 ⊗ ⋯ ⊗ y ⊗ ⋯ ⊗ 1` (factor `t`). -/
theorem packetProj_modelSplitEmb_self (j : ℕ) (p : Nat.Primes) (c : Fin (j + 1) → Vp D p)
    (t : Fin (j + 1)) (y : Kv D (c t).1) :
    LinAutFamily.packetProj ℚ_[p] c (modelSplitEmb j p t (c t) y) =
      LocalConstruct.incl p (fun u => placeOf (c u).1) t (D.V.sectFin (c t).1) rfl y := by
  simp only [modelSplitEmb, LinAutFamily.packetProj, PiTensorProduct.map_tprod,
    LocalConstruct.incl, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    LocalConstruct.inclFactor, PiTensorProduct.singleAlgHom_apply]
  congr 1
  funext u
  by_cases hu : u = t
  · subst hu
    simp only [if_true, LinearMap.coe_proj, Function.eval, Pi.single_eq_same,
      MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    rfl
  · simp only [hu, if_false, LinearMap.coe_proj, Function.eval, MonoidHom.mulSingle_apply,
      Pi.mulSingle, Function.update, dite_false, Pi.one_apply]

/-- **The position (b') projected to another summand vanishes**: if `c t ≠ w`, the projection to
the summand `⊗_u K_{c u}` of `1 ⊗ ⋯ ⊗ (y at w) ⊗ ⋯ ⊗ 1` (factor `t`) is `0`. -/
theorem packetProj_modelSplitEmb_of_ne (j : ℕ) (p : Nat.Primes) (c : Fin (j + 1) → Vp D p)
    (t : Fin (j + 1)) (w : Vp D p) (hw : c t ≠ w) (y : Kv D w.1) :
    LinAutFamily.packetProj ℚ_[p] c (modelSplitEmb j p t w y) = 0 := by
  simp only [modelSplitEmb, LinAutFamily.packetProj, PiTensorProduct.map_tprod]
  refine MultilinearMap.map_coord_zero _ t ?_
  simp only [if_true, LinearMap.coe_proj, Function.eval]
  classical
  convert Pi.single_eq_of_ne hw _

/-- **The Gaussian generator of `Ψ⊥` in the packets is the theta value of `thetaPilotOn`**: for a
capsule `j ≥ 1` of the raw output, a factor `t` and a tuple `c` of places over `p`, the position
(b') of the generator `γ_{j} = q_w^{j²}` of `Ψ⊥(w)`, `w = c t` (`ζ = 1`, `N = 1` in
`Raw.splitPosRun`), projected to the summand `⊗_u K_{c u}`, is `1 ⊗ ⋯ ⊗ q_w^{j²} ⊗ ⋯ ⊗ 1`
(factor `t`): the element by which `thetaPilotOn` scales `⊗_u 𝓘_{c u}` at the label `t`
(`scaleEltAt_eq_incl_gaussUnit`, for the capsule `j - 1` of the concrete container). -/
theorem packetProj_splitPos_gauss (j : PosCapsule D) (p : Nat.Primes)
    (c : Fin (j.1 + 1) → Vp D p) (t : Fin (j.1 + 1)) :
    LinAutFamily.packetProj ℚ_[p] c
        (modelSplitEmb j.1 p t (c t)
          ((PsiLGP.gaussUnit (c t).1 (splitIdx j) : (Kv D (c t).1)ˣ) : Kv D (c t).1)) =
      LocalConstruct.incl p (fun u => placeOf (c u).1) t (D.V.sectFin (c t).1) rfl
        (D.qroot (D.V.sectFin (c t).1) ^ (j.1 : ℕ) ^ 2) := by
  rw [packetProj_modelSplitEmb_self, PsiLGP.coe_gaussUnit_eq_qroot]
  have h : (splitIdx j).1 + 1 = (j.1 : ℕ) := by
    have := j.2
    simp only [splitIdx]
    omega
  rw [h]

end Raw

end Iut.Multiradial

end
