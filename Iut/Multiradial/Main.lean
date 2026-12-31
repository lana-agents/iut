/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Input
import Iut.Multiradial.Lattice.BiCoric
import Iut.Multiradial.Lattice.BiCoricArcVert
import Iut.Multiradial.LogLink.Prop12
import Iut.Multiradial.PrimeStrip.ArcRigid
import Iut.Multiradial.PrimeStrip.Kummer
import Iut.Multiradial.PrimeStrip.PiToGGood
import Iut.Multiradial.PrimeStrip.PivBadH3
import Iut.Multiradial.PrimeStrip.RlfClass
import Iut.Multiradial.PrimeStrip.VdashGroupoid
import Iut.Multiradial.Raw
import Iut.Multiradial.RawSplit
import Iut.Multiradial.Spec

/-!
# IUT III, Theorem 3.11 over the genuine objects (MR30 Phase I)

The target file of the multiradial roadmap (`ROADMAP.md` §1.2, `Plans/MultiradialTarget.md` §2,
`Plans/MR30Phase1.md`). It states as much of IUT III, Theorem 3.11 as the genuine definitions in
the library support today, with only `D : InitialThetaData.{0}` as free variable. Since WP-RAW,
Theorem 3.11 (i) is stated for a raw output computed from `D` (no `Pending` structure, no input
data). Theorem 3.11 (ii) and (iii) are not stated yet as single theorems (their partial results
are conjoined, with (i), in `thm311`, `Multiradial/Thm311.lean`). Part by part:

* **The input, computed from `D`** (`Multiradial/Input.lean`): the groupoid of `D⊢`-prime-strips
  (IUT I, Definition 4.1 (iii), (iv), isomorphisms of IUT I, §0), the processions `Input D`,
  `Prc(n,∘D⊢_T)` (`coricProc`), the étale-picture symmetries (`etalePicture`).
  **Caveat H5 (WP-ARC):** the input only sees `TM^⊢`-objects at `V^arc`; the archimedean `D_v`
  of `D`- and `F`-strips is now `E_{Λ_v}` (`PrimeStrip.lamV`, the lattice of `E_v` under
  `LatticeUniformization`), not one fixed `E_{Λ₀}`; its comparison with the orbispace of `E_v`
  is not formalised.
* **The raw output, computed from `D`** (`raw`, components in `Multiradial/Raw.lean`), with the
  (Ind2)-group `LogShell.Ind2At P` of each input (the copies of `Ism` are built from the input;
  `RawOutput` takes an input-dependent group since WP-RAW, because a fixed group cannot act
  naturally, `LogShell/Packet.lean`). What is genuine and what is missing, precisely:
  * (a) the log-shells `𝓘(P_{j,t,v})` at all places, with the genuine (Ind2)-action; the
    log-volumes of the tensor packets at `V^non`, natural by WP-A3's proved `packetVol_map`; since
    WP-RAW2 the integral structures `I(P_j)_p ⊆ I^ℚ(P_j)_p` of the tensor packets (IUT III,
    Prop. 3.2 (ii); proved to span the packet over `ℚ` and to be natural) and the packet- and
    procession-normalised log-volumes (Prop. 3.9 (i), (ii), with the weights of Rem. 3.1.1 (ii));
    since WP-RAW3 the copies of `Ism` act on the packets (`LogShell/IsmPacket.lean`) and fix
    `I(P_j)_p` and all log-volumes (`raw_ind2_fixed`; the (Ind2)-invariance implicit in
    Thm 3.11 (i)(a) and Prop. 3.9 (ii)); at `V^arc` (WP-ARC, WP-ARC2, WP-RAW4) the genuine
    archimedean packets `LogShell.ArcPacket P j` (the model packet read through all
    identifications `C(P_{j,t,v}) ≃ O^▷_ℂ`), their integral structures and log-volumes, with the
    `ℤ/2`-copies acting as complex conjugation on the summands; `raw_ind2_fixed` also covers them;
  * (b) WP-B2b's semi-simplified Gaussian monoids `Ψ^ss_gau` at `V^non` with their generator
    `(1, (j² log p_v)_j)`; **this is not** the splitting monoid `Ψ^⊥_LGP` of IUT III,
    Prop. 3.5 (ii)(c) (no theta values, no log-link, not inside the packets); the étale-like
    Gaussian monoids at `V^bad` need the theta class and the evaluation sections of `Π_v`, which
    are not constructed at the genuine `Π_v` (WP-B0b, WP-B2a), and are not used; WP-B0c (PR #73,
    merged) gives `thetaClassV` only under the hypothesis `ThetaYddCompatV`, unused here;
    since WP-RAW3 also (b') `Raw.splitPosF` (`Multiradial/RawSplit.lean`): the positions in the
    packets `I^ℚ(P_j)_p` (summand `w`, every label `t`, tensored with `1`'s; IUT III,
    Prop. 3.1 (ii)) of the splitting monoids at the bad places `w` (IUT III, Prop. 3.5 (ii)(c)),
    read through all identifications. Since WP-PSI the datum is the étale-like
    `Ψ⊥_LGP = PsiLGP.psiLGP w ⊆ ∏_j H¹(G_w, Ẑ(1))` (Kummer classes, `Multiradial/PsiLGP.lean`)
    read through the inverse of the (injective, proved) Kummer map; as a set it equals the
    positions of the field-side `Ψ⊥_FLGP = μ_{2l}·(q_w^{j²})_j^ℕ` (`Raw.splitPosRun_eq_perpAt`,
    proved). **Gap:** the Gaussian element of `Ψ⊥_LGP` is **defined** as the Kummer class of
    `q_w^{j²}` (from `D.qroot`), not computed from the theta class of `Π_w` along evaluation
    sections (base points, sections, the `l`-th root: `PsiLGP.lean`); the multiplicative
    action on `∏_j I^ℚ(S_{j+1,j})` is not constructed;
  * (c) `M^⊛_MOD(∘D^⊚) ⊆ ∏_{v ∈ V} K_v` (WP-C2), **independent of the input**, and since WP-RAW2
    its positions in the factor `t` of the packets `I^ℚ(P_j)_p` at `V^non` (IUT III,
    Prop. 3.10 (ii)), read through all identifications `P_{j,t,v} ≌ B(G_v)⁰`, and since WP-RAW4
    at `V^arc` (positions in the archimedean packets, read through all identifications and
    embeddings `K_v → ℂ`); the Frobenioids `F^⊛_MOD ≅ F^⊛_mod` are not part of `raw D` (WP-MOD);
  * the (Ind2)-group acts on the log-shells, (WP-RAW3) on the packet components at `V^non`
    (integral structures, log-volumes, positions of (c) and of `Ψ⊥`) and (WP-RAW4) on the
    archimedean packet components (`ℤ/2`-copies). It acts trivially on (b) `gaussF` and (c)
    `modF`, which are not subsets of the packets; the paper's (b), (c) are acted on as subsets of
    the packets, i.e. as (b'), (c'), (c'_∞) here (`Multiradial/Raw.lean`).
* **Theorem 3.11 (i)** for this raw output. The functoriality and étale-picture part
  (`thm311_i_functorial`) is formal given `run` ("follow immediately from the definitions",
  proof of Theorem 3.11); the content is the naturality of `run`. `thm311_i` adds the **last
  clause** (WP-Λ2): compatibility with the bi-coricity poly-isomorphisms `n,∘D⊢_0 ⥲ n',∘D⊢_0` of
  Theorem 1.5 (iii) (`Lattice/BiCoric.lean`), for the `V^non`-parts of the `D⊢`-prime-strips,
  under the Phase I hypotheses. Its content is that a horizontal arrow of the log-theta-lattice
  induces the full poly-isomorphism of `D⊢_△` (IUT II, Cor. 4.10 (iv)), proved by lifting
  automorphisms of `G_v` to `O^{×μ}` (`liftFmu`).
* **Proved pieces of Theorem 3.11 (ii)** about genuine objects:
  * the field-level ingredient of IUT III, Proposition 3.5 (ii)(a) at one place `v ∈ V^non`:
    the iterated `log` of the units stays in `ι(𝓘_{K_v}) ⊆ \bar{ℚ}_p`
    (`thm311_ii_a_upperSemi_non`, unconditional). This is `LogLink.logIterSet_subset_logShell`
    at the tautological `F`-strip. Since WP-L the log-links are built from the strip (over its
    bases `†D_v`), but their field `k∼` is read through the Kummer identifications, so this
    statement does not depend on the strip; the (Ind3) clause of
    Theorem 3.11 (ii)(a), about the output region through the Kummer isomorphisms, is not
    stated yet;
  * the Kummer theory between the Frobenius-like `F`-prime-strips and the étale-like
    `D`-prime-strips (IUT I, Corollary 5.3 (ii) over all of `V`), conditional on the named
    hypothesis `Phase1StripHyp` (`kummer_isoClassToD_bijective`).
* **Theorem 3.11 (iii), in part** (WP-iii, `Kummer/ThetaLink.lean`, downstream of this file):
  (a) at the `V^non`-level of the `F^{⊢×μ}`-prime-strips (`kumConj_image`; both sides are full
  poly-isomorphisms), the `F^{⊢×μ}`-level of Theorem 1.5 (iii) (`fmuInduced_not_full`,
  `fmuInduced_subset_kumConj`), and the `F_mod`-insulation used in (d) (`fmod_unit_insulated`).
  The κ-coric part of (d) at `V^non` (WP-IIID, `Kappa/Thm311iiid.lean`: poly-isomorphisms of
  the genuine pair `π₁^{rat} ↷ M^{∞κ}` induced by isomorphisms of `D^⊚`s, read through
  identifications, for the surjection `π₁^{rat} ↠ π₁(C_{F_mod})` constructed and proved in
  `Kappa/RatSurjMod.lean` (WP-SGA); unlabelled, no Kummer classes).
  (b), (c) and the rest of (d) are not stated in `thm311`:
  they need Theorem 2.2 for the genuine theta monoids.
* **Not stated yet:** Theorem 3.11 (ii) in full (it needs the log-theta-lattice and its Kummer
  isomorphisms, MR27) and Theorem 3.11 (iii) (b), (c). Their intended Lean form is in
  `Plans/MR30Phase1.md` §1. The parts of (ii) that are proved for the
  lattice built from `D` (WP-K, WP-ii) are downstream of this file, in `Kummer/Lattice.lean` and
  `Kummer/Thm311ii.lean`. They cover: (a) tensor packets inside the integral structures, (Ind3)
  `⊆` at `V^non`, and log-volumes (Prop. 3.9 (ii)); (b) only the log-links on torsion units; (c)
  non-interference (Prop. 3.10 (ii)). The splitting monoids of (b) and the Frobenioids of (c) are
  not constructed.

## Named hypotheses (Phase I)

`Phase1StripHyp D` (defined in `Multiradial/Input.lean` since WP-Λ2, so that `Lattice/` can be
imported here) bundles classical inputs that are already named debts of `scripts/debts.txt`:
`DeltaCharacteristic` ([AbsAnab] Lemma 1.3.8), the four WP-PLC statements on finite étale covers
and regular models of `X̲_v` (`PivLevelCofinal` and `PivCountable` are proved from them) and,
since WP-MFT, the two named statements `SteinGaloisFibreTrans` (Stein factorisation, Zariski's
connectedness theorem and transitivity on primes over invariants, for proper maps onto normal
schemes) and `SemistableNormal` (semistable models are normal), both not verbatim published
statements, from which `PivModelFibreTrans` (WP-GFSOI) is proved
(`pivModelFibreTrans_of_classical`); since WP-SSN `SemistableNormal` is **proved**
(`semistableNormal`) and no longer a conjunct (`pivModelFibreTrans_of_stein`); since WP-SGF
`SteinGaloisFibreTrans` is **proved** from the named published statement
`SteinFactorisationAffine` ([Stacks, Tag 03H0] over an affine base), which replaces it as the
conjunct (`SteinGaloisProof.steinGaloisFibreTrans_of_stein`); and from it the
former conjunct `PivGalSurj` (tempered Galois theory for `galOI`, WP-GALOI,
`pivGalSurj_of_pivModelFibreTrans`). It has a line of its own in `scripts/debts.txt`. The
former form `PivGalSurjO` (tfg's class `galO`) is false as formalised unless one of two named
inputs fails (WP-GFS2, `PrimeStrip/PivGalSurjFalse.lean`, `not_pivGalSurjO`); its counterexample
is not in `galOI` (`PrimeStrip/GalOICounter.lean`), and no refutation of the current
`Phase1StripHyp D` is known. (The former conjunct `PivRatPoint`, a place over a rational point of
`X̲_v`, is proved: `PrimeStrip.pivRatPoint`, see `Plans/MR30Phase1.md` §3.2.)
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory NumberField

open PrimeStrip

variable (D : InitialThetaData.{0})

/-! ### The raw output, the algorithm and the multiradial representation (WP-RAW) -/

/-- **The raw output of IUT III, Theorem 3.11 (i)**, computed from `D` (WP-RAW): the functor
`P ↦ (a) × (a') × (b) × (c) × (a'') × (a''') × (c') × (a_∞) × (b')` on the input groupoid, with the
(Ind2)-group `LogShell.Ind2At P` of each input (independent copies of `Ism(P_{j,t,v})`,
`v ∈ V^non`, and `ℤ/2`, `v ∈ V^arc`, one for each factor `P_{j,t}`, built from the input;
`LogShell/Packet.lean`). The components
(`Multiradial/Raw.lean`, which says what each depends on):

* (a) `Raw.shellsF`: regions of the log-shells `∏_{j,t,v} 𝓘(P_{j,t,v})` (WP-A1, WP-A2);
* (a') `Raw.volF`: log-volume functions on the tensor packets of WP-A3 (`V^non`);
* (b) `Raw.gaussF`: WP-B2b's semi-simplified Gaussian monoids `Ψ^ss_gau(P_{j,t,v})` (`V^non`);
  **not** the splitting monoids `Ψ^⊥_LGP` of IUT III Prop. 3.5 (ii)(c);
* (c) `Raw.modF`: subsets of `∏_{v ∈ V} K_v`; independent of `P` (its datum is `M^⊛_MOD(∘D^⊚)`);
* (a'') `Raw.integralF` (WP-RAW2): regions of the tensor packets `I^ℚ(P_j)_p`; datum the integral
  structures `I(P_j)_p` (IUT III Prop. 3.2 (ii));
* (a''') `Raw.nvolF` (WP-RAW2): procession-normalised log-volume functions (IUT III
  Prop. 3.9 (i), (ii));
* (c') `Raw.modPosF` (WP-RAW2): label-indexed regions of the packets; datum the positions of
  `M^⊛_MOD(∘D^⊚)` in the factor `t` (IUT III Prop. 3.10 (ii)), read through all identifications;
* (a_∞) `Raw.arcIntegralF` (WP-ARC, WP-RAW4): regions of the genuine archimedean tensor packets
  `LogShell.ArcPacket P j`; datum the integral structures `I(S_j; P_∞)` (IUT III Prop. 3.2 (ii) at
  `∞`);
* (a'''_∞) `Raw.arcNvolF` (WP-ARC2, WP-RAW4): procession-normalised log-volume functions on the
  genuine archimedean packets (IUT III Prop. 3.9 (i), (ii) at `∞`), normalised by the
  mono-analytic integral structures;
* (b') `Raw.splitPosF` (WP-RAW3, `Multiradial/RawSplit.lean`): families of packet elements; datum
  (since WP-PSI) the positions of the vertically coric splitting monoids `Ψ⊥_LGP` at `w ∈ V^bad`
  (IUT III Prop. 3.5 (ii)(c), Thm 3.11 (i)(b); `PsiLGP.psiLGP`, Kummer classes in
  `∏_j H¹(G_w, Ẑ(1))`), read through the inverse Kummer isomorphism and all identifications;
  equal as a set to the positions of the field-side `Ψ⊥ = μ_{2l}·(q_w^{j²})_j^ℕ`
  (`Raw.splitPosRun_eq_perpAt`). The Gaussian element is defined from `D.qroot`, not computed
  from the theta class of `Π_w` (`PsiLGP.lean`); no multiplicative action;
* (c'_∞) `Raw.arcModPosF` (WP-RAW4): label-indexed regions of the archimedean packets; datum the
  positions of `M^⊛_MOD(∘D^⊚)` in the factor `t` at `v_ℚ = ∞`, read through all identifications
  and all continuous embeddings `K_v → ℂ`.

The (Ind2)-group acts on (a) by images (WP-A3's `capsuleShells_map_smul`), since WP-RAW3 on
(a'), (a''), (a'''), (c'), (b') through the action of the copies of `Ism(P_{j,t,v})` on the tensor
packets (`LogShell.ismPacket`; naturality `Raw.*_map_smul`, from `TensorPacket.map_ismPacket`),
and since WP-RAW4 on (a_∞), (a'''_∞), (c'_∞) through the `ℤ/2`-copies at `V^arc` (complex
conjugation on the summands of the genuine archimedean packets `LogShell.ArcPacket`; naturality
from `LogShell.ArcPacket.map_smul`). It acts **trivially on (b) `gaussF` and (c) `modF`**: these
are not subsets of the packets (the paper's (b), (c) are acted on only as subsets of the packets,
which are (b'), (c'), (c'_∞) here); see `Multiradial/Raw.lean`, "Why (Ind2) acts trivially on (b)
and (c)". -/
def raw : RawOutput.{1, 0, 0, 0} (Input D) (LogShell.Ind2At (D := D)) where
  F := Raw.pairF (Raw.shellsF D) (Raw.pairF (Raw.volF D) (Raw.pairF (Raw.gaussF D)
    (Raw.pairF (Raw.modF D) (Raw.pairF (Raw.integralF D)
      (Raw.pairF (Raw.nvolF D) (Raw.pairF (Raw.modPosF D)
        (Raw.pairF (Raw.arcIntegralF D) (Raw.pairF (Raw.arcNvolF D)
          (Raw.pairF (Raw.splitPosF D) (Raw.arcModPosF D))))))))))
  act _ :=
    { smul := fun β x => (β • x.1, β • x.2.1, x.2.2.1, x.2.2.2.1, β • x.2.2.2.2.1,
        β • x.2.2.2.2.2.1, β • x.2.2.2.2.2.2.1, β • x.2.2.2.2.2.2.2.1, β • x.2.2.2.2.2.2.2.2.1,
        β • x.2.2.2.2.2.2.2.2.2.1, β • x.2.2.2.2.2.2.2.2.2.2)
      one_smul := fun x => Prod.ext (one_smul _ x.1) (Prod.ext (one_smul _ x.2.1)
        (Prod.ext rfl (Prod.ext rfl (Prod.ext (one_smul _ x.2.2.2.2.1)
          (Prod.ext (one_smul _ x.2.2.2.2.2.1) (Prod.ext (one_smul _ x.2.2.2.2.2.2.1)
            (Prod.ext (one_smul _ x.2.2.2.2.2.2.2.1) (Prod.ext (one_smul _ x.2.2.2.2.2.2.2.2.1)
              (Prod.ext (one_smul _ x.2.2.2.2.2.2.2.2.2.1)
                (one_smul _ x.2.2.2.2.2.2.2.2.2.2))))))))))
      mul_smul := fun β γ x => Prod.ext (mul_smul β γ x.1) (Prod.ext (mul_smul β γ x.2.1)
        (Prod.ext rfl (Prod.ext rfl (Prod.ext (mul_smul β γ x.2.2.2.2.1)
          (Prod.ext (mul_smul β γ x.2.2.2.2.2.1) (Prod.ext (mul_smul β γ x.2.2.2.2.2.2.1)
            (Prod.ext (mul_smul β γ x.2.2.2.2.2.2.2.1) (Prod.ext (mul_smul β γ x.2.2.2.2.2.2.2.2.1)
              (Prod.ext (mul_smul β γ x.2.2.2.2.2.2.2.2.2.1)
                (mul_smul β γ x.2.2.2.2.2.2.2.2.2.2)))))))))) }
  amap _ _ f := LogShell.Ind2At.map f
  natural _ _ f β x := Prod.ext (Raw.shellsF_map_smul D f β x.1)
    (Prod.ext (Raw.volF_map_smul D f β x.2.1) (Prod.ext rfl (Prod.ext rfl
      (Prod.ext (Raw.integralF_map_smul D f β x.2.2.2.2.1)
        (Prod.ext (Raw.nvolF_map_smul D f β x.2.2.2.2.2.1)
          (Prod.ext (Raw.modPosF_map_smul D f β x.2.2.2.2.2.2.1)
            (Prod.ext (Raw.arcIntegralF_map_smul D f β x.2.2.2.2.2.2.2.1)
              (Prod.ext (Raw.arcNvolF_map_smul D f β x.2.2.2.2.2.2.2.2.1)
                (Prod.ext (Raw.splitPosF_map_smul D f β x.2.2.2.2.2.2.2.2.2.1)
                  (Raw.arcModPosF_map_smul D f β x.2.2.2.2.2.2.2.2.2.2))))))))))

/-- **The (Ind2)-indeterminacy fixes the integral structures and the log-volumes** of the raw
output. IUT III, Theorem 3.11 (i), regards the data (a), "equipped with the procession-normalized
mono-analytic log-volumes of Proposition 3.9, (ii)", up to (Ind2); this invariance is not a separate
assertion of the paper. Here: for every `β ∈ Ind2At P`, `β` fixes the integral
structures `I(P_j)_p` (`Raw.smul_integralRun`), the packet log-volumes (`Raw.smul_volRun`) and the
procession-normalised log-volumes (`Raw.smul_nvolRun`) at `V^non` (proved for the action of `Ism`
on the genuine packets, `LogShell/IsmPacket.lean`), and (WP-RAW4) the archimedean integral
structures `I(S_j; P_∞)` (`Raw.smul_arcIntegralRun`) and procession-normalised log-volumes
(`Raw.smul_arcNvolRun`) (proved for the action of the `ℤ/2`-copies on the genuine archimedean
packets, `LogShell/ArcIsmPacket.lean`, from WP-ARC2's `ArcReading.arcPacketVol_act`). None of
these holds by construction. -/
theorem raw_ind2_fixed (P : Input D) (β : LogShell.Ind2At P) :
    β • Raw.integralRun D P = Raw.integralRun D P ∧ β • Raw.volRun D P = Raw.volRun D P ∧
      β • Raw.nvolRun D P = Raw.nvolRun D P ∧
      β • Raw.arcIntegralRun D P = Raw.arcIntegralRun D P ∧
      β • Raw.arcNvolRun D P = Raw.arcNvolRun D P :=
  ⟨Raw.smul_integralRun D β, Raw.smul_volRun D β, Raw.smul_nvolRun D β,
    Raw.smul_arcIntegralRun D β, Raw.smul_arcNvolRun D β⟩

/-- **The algorithm** (IUT III, Theorem 3.11 (i)): the data (a)–(c) constructed from the input
procession `P` (`Raw.shellsRun`, `Raw.volRun`, `Raw.gaussRun`, `Raw.modRun`, and since WP-RAW2
`Raw.integralRun`, `Raw.nvolRun`, `Raw.modPosRun`), natural in `P`.
Naturality of the components: (a) the images of the whole log-shells under bijections; (a')
WP-A3's `packetVol_map` (a proved invariance of the log-volume); (b) the generator is fixed by
`Aut(G_v)` and reads the same through every identification (`[Mzk2]` Prop. 3.2, proved); (c)
**holds by construction** (the same datum for every input). (a) is also by construction: its
datum is the whole log-shell, so naturality only uses that bijections preserve `Set.univ`.
(a'') `TensorPacket.map_image_packetIntegral` (proved: `⊗_t ⊕_v 𝓘_v` is stable under relabelling;
independence of the identifications by construction, the datum being the union over all of them;
`Aut(G_v)`-stability gives that each reading is exactly the lattice,
`reading_packetIntegral`); (a''') `Raw.procNormVol_map` and `packetVol_map` (proved); (c')
`Raw.modPosF_map_run` (relabelling proved; independence of the identifications by construction,
the datum being the union over all of them); (a_∞), (a'''_∞) (WP-RAW4) proved
(`LogShell.map_image_arcIntegralAt`, `LogShell.arcProcVolAt_map`: relabellings and changes of
identification are isometries, WP-ARC2's `ArcReading.arcPacketVol_act`); (c'_∞)
`Raw.arcModPosF_map_run` (by construction, as (c'): `ℤ/2`-invariance and independence of the
identifications hold because the datum is the union over all identifications and all `σ_v`
(`Raw.arcModModel_stable`); only the relabelling part is a proof). -/
def run : (raw D).F.sections :=
  ⟨fun P => (Raw.shellsRun D P, Raw.volRun D P, Raw.gaussRun D P, Raw.modRun D P,
      Raw.integralRun D P, Raw.nvolRun D P, Raw.modPosRun D P, Raw.arcIntegralRun D P,
      Raw.arcNvolRun D P, Raw.splitPosRun D P, Raw.arcModPosRun D P),
    fun {_ _} f =>
    Prod.ext (Raw.shellsF_map_run D f) (Prod.ext (Raw.volF_map_run D f)
      (Prod.ext (Raw.gaussF_map_run D f) (Prod.ext (Raw.modF_map_run D f)
        (Prod.ext (Raw.integralF_map_run D f) (Prod.ext (Raw.nvolF_map_run D f)
          (Prod.ext (Raw.modPosF_map_run D f) (Prod.ext (Raw.arcIntegralF_map_run D f)
            (Prod.ext (Raw.arcNvolF_map_run D f) (Prod.ext (Raw.splitPosF_map_run D f)
              (Raw.arcModPosF_map_run D f))))))))))⟩

/-- **The multiradial representation** `n,∘R^LGP = alg (Prc(n,∘D⊢_T))` of IUT III,
Theorem 3.11 (i): the output of `run`, up to the indeterminacies (Ind1), (Ind2). -/
def alg (P : Input D) : MRRep (raw D) P :=
  MRRep.mk ((run D).val P)

/-- **The region of (a)** of a raw output: its log-shell component, a region of
`∏_{j,t,v} 𝓘(P_{j,t,v})`, in the coordinates of the input `P` itself. The comparison with the
Frobenius-like regions through the Kummer isomorphisms of the coric data (Theorem 3.11 (ii)) is
WP-K's `kumRegion` (`Kummer/Region.lean`, `Kummer/Lattice.lean`, downstream of this file). -/
def reg (P : Input D) : (raw D).F.obj P → Set ((LogShell.capsuleShells D).obj P) :=
  fun x => x.1

/-- **The possible images of the region of (a)** are the whole log-shells. **Holds by
construction**: the datum of (a) is `Set.univ` (the whole log-shell), and both indeterminacies
act on it by bijections, so the possible images are `Set.univ` again. -/
theorem possibleRegion_alg (P : Input D) :
    MRRep.possibleRegion (reg D P) (alg D P) = Set.univ :=
  Set.eq_univ_of_univ_subset
    (MRRep.reg_subset_possibleRegion (R := raw D) (reg D P) ((run D).val P))

variable {D}

/-- **IUT III, Theorem 3.11 (i)**, functoriality and étale-picture part, for the raw output
`raw D` computed from `D`: the algorithm `alg` is functorial in isomorphisms of processions, and
the étale-picture poly-isomorphisms `Prc(n,∘D⊢_T) ⥲ Prc(n',∘D⊢_T)` carry `alg (Prc(n,∘D⊢_T))` to
`alg (Prc(n',∘D⊢_T))`. **Formal given `run`** (the paper: "follow immediately from the
definitions"): this is `thm311iShape_of_isFunctorial` applied to the naturality of `run`. The
content is in the construction and naturality of `run`; what the raw output does and does not
contain is listed in `raw` and `Multiradial/Raw.lean`. Unconditional; the full statement with
the last clause is `thm311_i`. -/
theorem thm311_i_functorial : Thm311iShape (raw D) (alg D) (coricProc D) (etalePicture D) :=
  thm311iShape_of_isFunctorial (IsFunctorialAlg.of_section (run D)) _ _

/-- **IUT III, Theorem 3.11 (i)**, with its last clause (WP-Λ2). The first conjunct is
`thm311_i_functorial`. The last clause of the paper: the induced poly-isomorphisms
`Prc(n,∘D⊢_T) ⥲ Prc(n',∘D⊢_T)` and `n,∘R^LGP ⥲ n',∘R^LGP` "are, moreover, compatible with the
bi-coricity poly-isomorphisms `n,∘D⊢_0 ⥲ n',∘D⊢_0` of Theorem 1.5, (iii) [cf. also [IUTchII],
Corollaries 4.10, (iv); 4.11, (i)]" (`references/iut3.txt`, l.9040–9053). Here (second conjunct),
for all `n, n'`:

* the isomorphisms `n,∘D⊢_0 ⥲ n',∘D⊢_0` induced by the étale-picture poly-isomorphism (the
  component at the label `0` of the capsule `S^±_1 = {0}`, `restrict0`) are **exactly** the
  bi-coricity poly-isomorphism `biCoric h (n, 0) (n', 0)` (`Lattice/BiCoric.lean`: composites
  along paths of the log-theta-lattice of the isomorphisms of `D⊢_△` induced by the vertical and
  horizontal arrows);
* every member of the bi-coricity poly-isomorphism is induced by a member `f` of the étale-picture
  poly-isomorphism that carries `n,∘R^LGP` to `n',∘R^LGP`.

* (WP-ARC, WP-ARC3) **the whole strip, with its `V^arc`-part**: the pairs (`V^non`-part,
  `V^arc`-part) induced by the étale-picture poly-isomorphism (`restrictAll`) are exactly the
  bi-coricity poly-isomorphism `biCoricAll h (n, 0) (n', 0)` of the whole `D⊢`-prime-strips
  (composites along paths of the lattice of the pairs induced by the **vertical and horizontal**
  arrows; a vertical step uses one log-link `L` for both parts), and every such pair is induced by a
  member `f` of the étale-picture poly-isomorphism carrying `n,∘R^LGP` to `n',∘R^LGP`
  (`restrictAll_etalePicture`, `Lattice/BiCoricArcVert.lean`).

**Scope.** At `V^non`, bi-coricity uses the vertical and the horizontal arrows (WP-Λ2). At `V^arc`
(WP-ARC3) a vertical arrow induces the mono-analyticisation (`vertArcVdash`, the automorphism
`id` or `conj` of `D⊢_w = (O^▷_ℂ, (0, 1])` induced on `A_{D_w}`) of the `V^arc`-component of the
isomorphism of `D`-prime-strips the log-link lies over. The archimedean portion of a horizontal
arrow is read with the `D⊢_w`-data of IUT II, Def. 4.9 (v) (`horizArc`, the full
poly-isomorphism of the constituents `blackArcOf D⊢_w`; a modelling choice, not derived from
WP-T's `horiz D a`, whose archimedean constituents do not record `D⊢_w`); its fullness on `D⊢_w`
holds **by construction**. Both sides of the third conjunct are full, so its content is the
fullness of the horizontal arrows (`horizVdash_surjective` at `V^non`, proved; by construction at
`V^arc`) and the existence of paths (`vert_nonempty`, under `h`). Proved from
`restrict0_etalePicture`, `restrictAll_etalePicture` and `thm311_i_functorial`. Under the Phase I
hypotheses `h` (used for the mono-analyticisation in the vertical arrows at `V^non` and for the
existence of vertical arrows). -/
theorem thm311_i (h : Phase1StripHyp D) :
    Thm311iShape (raw D) (alg D) (coricProc D) (etalePicture D) ∧
      (∀ n n' : ℤ, restrict0 '' etalePicture D n n' = biCoric h (n, 0) (n', 0) ∧
        ∀ c ∈ biCoric h (n, 0) (n', 0), ∃ f ∈ etalePicture D n n', restrict0 f = c ∧
          MRRep.transport f (alg D (coricProc D n)) = alg D (coricProc D n')) ∧
      ∀ n n' : ℤ, restrictAll '' etalePicture D n n' = biCoricAll h (n, 0) (n', 0) ∧
        ∀ c ∈ biCoricAll h (n, 0) (n', 0), ∃ f ∈ etalePicture D n n', restrictAll f = c ∧
          MRRep.transport f (alg D (coricProc D n)) = alg D (coricProc D n') := by
  refine ⟨thm311_i_functorial, fun n n' => ⟨restrict0_etalePicture h n n', fun c hc => ?_⟩,
    fun n n' => ⟨restrictAll_etalePicture h n n', fun c hc => ?_⟩⟩
  · rw [← restrict0_etalePicture h n n'] at hc
    obtain ⟨f, hf, rfl⟩ := hc
    exact ⟨f, hf, rfl, thm311_i_functorial.2 n n' f hf⟩
  · rw [← restrictAll_etalePicture h n n'] at hc
    obtain ⟨f, hf, rfl⟩ := hc
    exact ⟨f, hf, rfl, thm311_i_functorial.2 n n' f hf⟩

/-! ### Proved pieces of Theorem 3.11 (ii) -/

/-- **The field-level ingredient of IUT III, Proposition 3.5 (ii)(a), at one place `v ∈ V^non`**:
the units `O^×_{K_v}` and all their images under the iterated `log` lie in the log-shell
`ι(𝓘_{K_v})`, i.e. are upper semi-compatible with it; sets in `\bar{ℚ}_p`. Unconditional.

This is `LogLink.logIterSet_subset_logShell` at the tautological `F`-prime-strip, restated. It
is **not** the (Ind3) clause of Theorem 3.11 (ii)(a): that clause is about the output region,
through the Kummer isomorphisms (WP-K, `Kummer/Lattice.lean`, which has only its shape, by
construction, and a single-factor form of Prop. 3.5 (ii)(a)). The log-links are
built from the strip (WP-L), but the field `k∼` of each level is the model's, read through the
Kummer identifications, so the statement does not depend on the strip. -/
theorem thm311_ii_a_upperSemi_non (v : Vnon D) (m : ℕ) :
    UpperSemi (LogLink.iotaV v '' Iut.logShell (Kv D v) (pv D v))
      (LogLink.logIterSet (FStrip.ofThetaData D) v m) :=
  LogLink.logIterSet_subset_logShell _ v m

/-- **Kummer theory of prime-strips** (IUT I, Corollary 5.3 (ii) over all of `V`; used in IUT III,
Theorem 3.11 (ii) to relate the Frobenius-like data to the étale-like data): for genuine
`F`-prime-strips, `Isom(F, F') → Isom(D, D')` is bijective. Conditional on `Phase1StripHyp`. -/
theorem kummer_isoClassToD_bijective (h : Phase1StripHyp D) (P Q : FStrip D) :
    Function.Bijective (FStrip.isoClassToD : P.IsoClass Q → P.toD.IsoClass Q.toD) :=
  FStrip.isoClassToD_bijective h.1 h.piToGQuotient h.pivCountable P Q

end Iut.Multiradial

end
