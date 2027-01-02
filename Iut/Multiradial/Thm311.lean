/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.Thm311iiid
import Iut.Multiradial.Kummer.ArcUpperSemi
import Iut.Multiradial.Kummer.FrobThetaV
import Iut.Multiradial.Kummer.PacketLogLink
import Iut.Multiradial.Kummer.PacketLogLinkBorel
import Iut.Multiradial.Kummer.PacketLogLinkMulti
import Iut.Multiradial.Kummer.PsiLGPAction
import Iut.Multiradial.Kummer.PsiLGPKummer
import Iut.Multiradial.Kummer.Thm311ii
import Iut.Multiradial.Kummer.Thm311iiic
import Iut.Multiradial.Kummer.Thm311iiicCns
import Iut.Multiradial.Kummer.Thm311iiicCyc
import Iut.Multiradial.Kummer.Thm311iiicDv2
import Iut.Multiradial.Kummer.Thm311iiicLim
import Iut.Multiradial.Kummer.Thm311iiicTors
import Iut.Multiradial.Kummer.Thm311iiicXmuLim
import Iut.Multiradial.Kummer.ThetaLink
import Iut.Multiradial.ModFrob.LgpVol
import Iut.Multiradial.MonoTheta.PsiGaussPiV

/-!
# IUT III, Theorem 3.11 as currently formalised, under the Phase I hypotheses (MR30 WP-30)

This file collects what the library states and proves about IUT III, Theorem 3.11
(`references/iut3.txt`, l.8925–9322; proof l.9323) into one statement `thm311`. The only free
variable is `D : InitialThetaData.{0}`, and the only hypothesis is `h : Phase1Hyp D`. Nothing
here is new mathematics. `thm311` is the conjunction of results proved in `Main.lean` (WP-RAW,
WP-Λ2), `Kummer/Lattice.lean` (WP-K), `Kummer/Thm311ii.lean` (WP-ii) and
`Kummer/ThetaLink.lean` (WP-iii), with WP-IIID's κ-coric part of (iii)(d) and WP-IIIC's part of
(iii)(c) at `V^bad` (`Kummer/Thm311iiic.lean`), and WP-GAP2's torsion and `×μ` part of (iii)(c), the
partial (bv) at `J = Π_v` (`Kummer/Thm311iiicTors.lean`), and WP-CYCR's cyclotomic rigidity at the
theta class as an implication from three inputs not in `Phase1Hyp` (`Kummer/Thm311iiicCyc.lean`).
A full account, with every deviation from the paper, is `Plans/Phase1Status.md`. There is no
single theorem `thm311_ii` or `thm311_iii` in the library:
WP-ii proves separate lemmas (`thm311_ii_a_packet`, `thm311_ii_a_vol`, `thm311_ii_b_log`,
`thm311_ii_c_nonInterference`, `thm311_ii_c_logKummer`, next to WP-K's `thm311_ii_a_upperSemi`,
`thm311_ii_a_kummer`, `thm311_ii_b_equivariant`, `thm311_ii_c_MOD`), and WP-iii is partial
(`Kummer.thm311_iii_a` and `Kummer.fmod_unit_insulated`, at `V^non` only; WP-IIID adds the
κ-coric part of (d), `Kappa.Genuine.thm311iiidKappa`). `Thm311ii`,
`Thm311iii` below are the conjunctions of exactly these statements.

**`thm311` is not IUT III, Theorem 3.11.** It is much weaker. The main gaps:

* (i): the datum (b) is WP-B2b's semi-simplified Gaussian monoid with formal values `j² log p_v`;
  the splitting monoids enter as (b'), the positions at `V^bad` in the packets of the étale-like
  `Ψ⊥_LGP = PsiLGP.psiLGP` (WP-PSI; Kummer classes in `∏_j H¹(G_v, Ẑ(1))`, read through the
  inverse Kummer isomorphism). Its Gaussian element is **defined** as the Kummer class of the
  field-side values `q_v^{j²}`, not computed from the theta class of `Π_v` (gaps in
  `Multiradial/PsiLGP.lean`; WP-GAP's fourth conjunct of `Thm311i` only compares it with the theta
  class of `Π_v`: `gaussEt^ℓ` up to sign, on open subgroups, `MonoTheta/PsiGaussPiV.lean`), so
  as a set (b') is the same as the positions of the field-side
  `Ψ⊥` (`Raw.splitPosRun_eq_perpAt`). Since WP-RAW3 the copies of `Ism` act on the
  non-archimedean packets, and since WP-RAW4 the `ℤ/2`-copies act on the genuine archimedean
  packets (`LogShell/ArcIsmPacket.lean`); both fix the integral structures and the log-volumes
  (`raw_ind2_fixed`). The (Ind2)-action on (b) `gaussF` and (c) `modF` is the identity: they are
  not subsets of the packets, and the paper's (b), (c) are acted on only as subsets of the packets
  ((b'), (c'), (c'_∞) here, which are acted on). The multiplicative action of `Ψ⊥_LGP` on the
  packets is not constructed. The
  functoriality part is formal given `run`, as in the paper. The last clause is stated for the
  `V^non`-parts and (WP-ARC) for the whole `D⊢`-prime-strips; at `V^arc` it uses only the
  horizontal arrows, whose archimedean portion is full **by construction**.
* (ii): only pieces are stated. (b) is stated for WP-PSI's `Ψ⊥_LGP`, which is the Kummer image
  of the field-side `Ψ⊥_FLGP`, so the isomorphism compares a monoid with its own Kummer image
  (the content is the injectivity of the Kummer map and the units/roots-of-unity clauses); the
  Frobenioids of (c) are not part of the statement; there is nothing at `V^arc`;
  Prop. 3.9 (iv)(b) is stated for one-label packets (WP-P39, `thm311_ii_a_packetLogLink`) and for
  product regions of packets with any number of labels
  (WP-P39b, `thm311_ii_a_packetLogLinkMulti`); both hold for every strip alike; the
  non-compatibility of `M_mod` is not stated. The Frobenius-like sides are the model's (the same
  for every vertex, **by construction**).
* (iii): only (a) at the `V^non`-level of the `F^{⊢×μ}`-prime-strips, the non-fullness of
  Thm. 1.5 (iii), the `F_mod`-insulation used in (d), and the κ-coric part of (d) at `V^non` for
  the genuine pair `π₁^{rat} ↷ M^{∞κ}` read through identifications (WP-IIID; not reconstructed
  from an abstract `π₁(†D^⊚)`, unlabelled), and (WP-IIIC) a part of (c) at `V^bad` for WP-iii3's
  `lim_N` theta monoids, **with `ThetaYddCompatV`** (an explicit hypothesis inside the
  conjunct, not part of `Phase1Hyp`; proved by `MonoTheta.thetaYddCompatV`, so the conjunct is
  not vacuous): (av), nondegeneracy (`∞Ψ^× = M^×_TM`, `∞Ψ⊥ ∩ ∞Ψ^× = ∞Ψ^μ`), a
  surjective `×μ`-Kummer map from `O^×_{K_v}` (kernel `μ(K_v)` at `J = Π_v`, WP-GAP2's
  `Thm311iiicTorsV`; an injective Kummer map to `O^{×μ}(G_v)` with image the lattice of `G_v`,
  WP-GAP3's `Thm311iiicCnsV`; the Kummer poly-isomorphism is not constructed), (cv), and the
  compatibility with arbitrary automorphisms of `F⊢×μ_△(D⊢_△)_v` (formal); and (WP-FROB, WP-KUMINJ,
  `Kummer.FrobRowV`, same hypotheses) a Frobenius-like row at `V^bad`: the monoid
  `Ψ_F = O^×_{K_v} · Θ_F^ℕ` built from MR14's theta level units (not from a theta function of the
  Hodge theater's tempered Frobenioid) and its Kummer map onto `∞Ψ_env`, an **isomorphism**
  `Ψ_F ≅ ∞Ψ_env` (proved; `κ(Θ_F) = ∞θ_env` holds **by definition**), and (WP-GAP3,
  `Kummer.Thm311iiicCnsV`) an injective Kummer map `∞Ψ^{×μ}_env → O^{×μ}(G_v)` with image exactly
  the lattice of `G_v` (level `J = Π_v`, through `K_v`; not the poly-isomorphism of Thm. 2.2 (ii)
  onto `Ψ^ss_cns(†D⊢_△)^{×μ}_v`), and (WP-CYCR, `Kummer.Thm311iiicCycV`) the cyclotomic rigidity
  at the theta class, [EtTh] Cor. 2.19 (i) (`EtThCor219Cyc hv N (thetaClassV hv N hY)`, every `N`),
  as an **implication** from `NikolovSegalLCSClosed`, `TempSlimPiX` at `X̲_v` and `DeltaXTwoGenEtV`
  (the last not verbatim published; vacuous if one fails; see `Phase1HypCyc`). The
  Frobenioid-theoretic `Θ_v`, the reconstruction of `Π_μ` and `(l·Δ_Θ) ⥲ Π_μ` from an abstract
  projective system (cyclotomic rigidity beyond one `N` at a time), (bv) (its level `J = Π_v`
  shadow,
  `Thm311iiicTorsV`, and WP-GAPJ's direct limit over the levels `J_L = aug⁻¹(G_L)` on torsion,
  `Thm311iiicLimV`: `lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)`, all roots of unity, not `Πμ ⊗ Q/Z`; and
  WP-GAP4's `Thm311iiicXmuLimV`: `lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}(G_v)` extending WP-GAP3's map,
  through the fields and a chosen `τ : k̄ ≅ \bar{ℚ}_p`, not group-theoretic), (dv) beyond finite
  level (WP-DV's `Thm311iiicDvV`: at each level `j + 1`, a homomorphic zero-labelled evaluation
  section `Fix(T) → Π_Ÿ̲ ⊆ Π_v` over a point of a finite extension of `K_v`, along which the
  normalised theta `∞θ_env·kumV(Θ̈(i))^{−1}` restricts to `1`, so that the unique decomposition
  `x = kumV(a)·θ°^k` of `⟨θ°⟩·∞Ψ^μ_env` is read off by restriction; WP-DV2's `Thm311iiicDv2V`:
  `Θ̈(i)` is a unit so `θ° ∈ ∞Ψ_env`, one section for every finite set of levels, invariance under
  conjugation by `ker(augV) ∩ Π_Ÿ̲`; no limit over `N`, no `Δ^±_v`-independence of the choices),
  (b) and the rest of (d) are not done. Nothing at `V^arc`.
* **Non-vacuous only modulo unproved inputs**: `InitialThetaData` is nonempty
  (`Iut.NonVacuity.exists_initialThetaData`; non-vacuity as formalised: IUT I Def. 3.1 (a)–(c)
  literal, (d)–(f) in the record model), and `∃ D, Phase1Hyp D` is proved **conditionally** on
  twelve `D`-independent statements, none proved, one of them (`ModelTempProfCompletion`,
  [AbsTopI] §4, with a model caveat) in place of the former `ModelTempAutExtends`
  (`Iut.NonVacuity.exists_phase1Hyp'`, `Iut/NonVacuity/ModelTempProfCompletion.lean`; WP-NVW;
  `exists_phase1Hyp`, `Iut/NonVacuity/Phase1Hyp.lean`, WP-NV).
  The `D`-dependent conjuncts are obtained there by instantiation, not proved.

## The hypothesis `Phase1Hyp D`

The conjunction of exactly the named inputs that `thm311` uses (each has a line in
`scripts/debts.txt`, named in brackets; status from `Plans/MR30Phase1.md` §3.1,
`Plans/Phase1Status.md` §3). None of them is proved in the library.

* `Phase1StripHyp D` (`Multiradial/Input.lean`; debts.txt `Phase1StripHyp`), used by the last
  clause of (i). It bundles `DeltaCharacteristic` (debts.txt `DeltaCharacteristic`; [AbsAnab]
  Lemma 1.3.8; published), and at `V^bad` the WP-PLC statements `PivRegularModel`,
  `PivResolveIndet` (debts.txt; assembled from published theorems, not verbatim), in place of
  the WP-PLC statement `PivEtaleCountable` (not published in this form; **proved** from them,
  WP-ETC, `Phase1StripHyp.pivEtaleCountable`), since WP-PMC the inputs `PivAbsGaloisTFG`
  (Jannsen–Wingberg 1982, Diekert 1984; published) and `SmoothCurvePi1TFG` ([SGA1] Exp. XIII
  Cor. 2.12; not verbatim), and in place of the WP-PLC statement `PivModelsCountable` (not
  published in this form; removed, WP-PMC2) the published statements `ElimIndetBlowUp`
  ([Stacks, Tag 0C5H], verbatim) and `PointBlowUpModel` (assembled from Stacks lemmas, not
  verbatim) (`PivLevelCofinal` is proved from these, WP-PLC, WP-PMC2, and `PivCountable` from
  `PivLevelCofinal`, WP-CTBL)
  and, since WP-MFT, the two named
  classical statements `SteinGaloisFibreTrans` (Stein factorisation and Zariski's connectedness
  theorem [EGA III₁] (4.3.1), (4.3.3) with transitivity on primes over invariants, for proper
  maps onto normal schemes) and `SemistableNormal` (semistable models are normal), both **not
  verbatim published statements** (`PrimeStrip/ModelFibreStein.lean`); since WP-SSN
  `SemistableNormal` is **proved** (`semistableNormal`, `PrimeStrip/SemistableNormalProof.lean`)
  and only `SteinGaloisFibreTrans` remained a conjunct; since WP-SGF it is **proved**
  (`SteinGaloisProof.steinGaloisFibreTrans_of_stein`, `PrimeStrip/SteinGaloisProof.lean`) from
  the named **published** statement `SteinFactorisationAffine` ([Stacks, Tag 03H0] over an
  affine base, `PrimeStrip/SteinGalois.lean`; debts.txt), which is now the conjunct, with
  Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq` for [Bourbaki AC] V §2 no. 2 Thm. 2.
  They replace the former conjunct `PivModelFibreTrans` (WP-GFSOI), now **proved** from them
  (`pivModelFibreTrans_of_classical`, `pivModelFibreTrans_of_stein`), which in turn
  replaced `PivGalSurj` (an instance of `GalFibreSurjOI`, tempered Galois theory for `galOI`;
  WP-GALOI), **proved** from it (`pivGalSurj_of_pivModelFibreTrans`, by
  `galFibreSurjOI_of_modelFibreTransOI`, `PrimeStrip/GalFibreOIInd.lean`). The `galO` form
  `PivGalSurjO` is **false as formalised** unless one of two named inputs at `X̲_v` fails
  (WP-GFS2, `PrimeStrip/PivGalSurjFalse.lean`, `not_pivGalSurjO`, proved); that counterexample
  is not in `galOI` (`not_galOI_coverTateObj`, proved).
* `hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar)` (debts.txt `hEl`; [AbsTopI] Thm. 1.7
  (iii); published), used by `kumMOD` in (ii)(c).
* `hDGC` (debts.txt `hDGC`), the existence half of the relative isomorphism version of the
  Grothendieck conjecture over number fields ([LocAn] Thm. A; published), used by `kumMOD`, and
  through `Phase1Hyp.belyiCuspSpec` for the Belyi cuspidalisation `hS` ([AbsTopII] Cor. 3.7,
  proved from `hDGC` in curves-jacobian).
* `Iut.Anabelian.CanLift27ArithNonCMAlgClosed` (debts.txt `CanLift27ArithNonCMAlgClosed`;
  WP-HJ): over an **algebraically closed** field `k` of characteristic `0`, `E ∖ {0}` is
  `k`-arithmetic when `j(E)` is one of the two non-CM exceptional values `excJNonCM`. This is the
  non-CM part of the third assertion of [CanLift] Prop. 2.7 (`references/canlift.txt`
  l.572–577: "Let `k` be an algebraically closed field of characteristic `0` [...] there exist
  precisely 4 isomorphism classes of `k`-arithmetic `X`, which are described explicitly in
  [Take2], Theorem 4.1, (i)"), with the four classes identified by their `j`-invariants
  (Sijsling, arXiv:1707.01158, Table 4; not in [CanLift]: **(verify)**). Not proved. It is used
  only to derive the `j`-condition `hj : j(E_F) ∉ excJ` of IUT I Def. 3.1
  (`HodgeTheater.j_notMem_excJ`), which `kumMOD` needs: the core condition Def. 3.1 (d) of `D`
  over `K` is carried to `K̄` by the **proved** ascent `CoreAscent.isCoreOf_hemi_baseChange`
  ([CanLift] Prop. 2.3 (i) for `E_K ∖ 0` and the core `(E_K ∖ 0)/±1`). It replaces pi1's
  `AffOrbicurve.CanLift27ArithNonCM.{0}` (the same statement over **every** field of
  characteristic `0`, which implies it, `canLift27ArithNonCMAlgClosed_of_canLift27ArithNonCM`).
The surjection `π₁^{rat}(C_{F_mod}) = Gal(\bar{L}_C/F_mod(x)) ↠ π₁(C_{F_mod})` used by the
κ-coric part of (iii)(d) was a fifth conjunct (`Kappa.Genuine.AbsTopIIIThm19Rat D`, WP-IIID). It
is now **proved** (WP-SGA, `Kappa.Genuine.absTopIIIThm19Rat`). The surjection is
`Kappa.Genuine.prRat D`: the quotient map of curves-jacobian's Galois-theoretic `π₁(C_{F_mod})`,
composed with conjugation by a chosen field isomorphism `\bar{L}_C ≃ K(Ē_mod)^alg` over `F̄(x)`.

The bundle itself has the debts.txt line `Phase1Hyp`.

**Not in `Phase1Hyp`** (WP-CYCR): `NikolovSegalLCSClosed` (published, Nikolov–Segal 2007),
`TempSlimPiX` at `X̲_v` (published, [SemiAnbd] Ex. 3.10) and `DeltaXTwoGenEtV` ([SGA1] XIII 2.12
only modulo an identification that is not formalised: **not verbatim published**) are bundled
separately as `Phase1HypCyc D` (debts.txt `Phase1HypCyc`). In `thm311` they are only antecedents
inside the conjunct `Kummer.Thm311iiicCycV`; `thm311_cyc` is the form under `Phase1Hyp D ∧
Phase1HypCyc D`. Adding them to `Phase1Hyp` would make all of `thm311` conditional on a
non-verbatim input used by one conjunct only.

No IUT-internal claim and no flagged unpublished debt enters `Phase1Hyp` (the flagged debts
that are not used, e.g. IUT I Cor. 5.3 (iv) at `V^bad`, are listed in `Plans/Phase1Status.md`
§3.3). This is because the constructions that
need them (Hodge-theater isomorphisms at `V^bad`, the theta class, the theta monoids) are not
consumed by the statement: the short list reflects how little is stated, not that the rest has
been discharged.

## Axioms

`#print axioms thm311` (checked when this file was written; see `Plans/Phase1Status.md` §5):
`propext`, `Classical.choice`, `Quot.sound`. Nothing else (in particular no `sorryAx`). -/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory NumberField Iut.HodgeTheater Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.Multiradial.LogShell Iut.Multiradial.MonoTheta
  Iut.Multiradial.Global Iut.Frobenioid Iut.Anabelian Iut.Reconstruction
  Iut.Reconstruction.Thm19 Belyi.Anabelian Iut.Multiradial.ThetaLink Iut.LocalConstruct
  PadicLogVolume PadicField

open scoped TensorProduct Valued

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv

variable (D : InitialThetaData.{0})

/-! ### The Phase I hypotheses -/

/-- **The Phase I hypotheses of `thm311`** (MR30, `Plans/MR30Phase1.md` §3.1,
`Plans/Phase1Status.md` §3): exactly the named inputs used by IUT III, Theorem 3.11 as currently
formalised. All four are stated about genuine objects, are **not proved**, and have a line in
`scripts/debts.txt` (named in brackets; the bundle has the line `Phase1Hyp`).

1. `Phase1StripHyp D` [`Phase1StripHyp`]: `DeltaCharacteristic` [`DeltaCharacteristic`;
   [AbsAnab] Lemma 1.3.8; published], `PivAbsGaloisTFG`, `SmoothCurvePi1TFG` [each its own
   line; since WP-PMC, replacing `PivEtaleCountable`, which is proved from them, WP-ETC],
   `PivRegularModel`, `PivResolveIndet` [each its own line, WP-PLC], `ElimIndetBlowUp`,
   `PointBlowUpModel` [each its own line; [Stacks, Tag 0C5H] and assembled Stacks lemmas; since
   WP-PMC2, replacing `PivModelsCountable`, not published in this form], `SteinFactorisationAffine`
   [`SteinFactorisationAffine`; [Stacks, Tag 03H0]; WP-SGF]. (`PivGalSurj` is proved from these,
   WP-GFSOI, WP-MFT, WP-SGF.)
2. `Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar)` [`hEl`; [AbsTopI] Thm. 1.7 (iii)]. Published.
3. `∀ k, RelIsomDGC.Exists k` [`hDGC`; existence half of [LocAn] Thm. A over number fields].
   Published.
4. `Iut.Anabelian.CanLift27ArithNonCMAlgClosed` [`CanLift27ArithNonCMAlgClosed`] (the non-CM
   arithmetic case of [CanLift] Prop. 2.7 over **algebraically closed** fields of characteristic
   `0`, as in [CanLift]; the published statement counts the arithmetic classes via [Take2]
   Thm. 4.1 (i); their identification with `excJNonCM` is Sijsling's, **(verify)**). Used only to
   derive the `j`-condition of IUT I Def. 3.1, through the proved ascent
   `CoreAscent.isCoreOf_hemi_baseChange`. -/
def Phase1Hyp : Prop :=
  Phase1StripHyp D ∧ Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar) ∧
    (∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k) ∧
    Iut.Anabelian.CanLift27ArithNonCMAlgClosed

variable {D}

/-- `hEl` from `Phase1Hyp`. -/
theorem Phase1Hyp.hEl (h : Phase1Hyp D) : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar) :=
  h.2.1

/-- `hDGC` from `Phase1Hyp`. -/
theorem Phase1Hyp.hDGC (h : Phase1Hyp D) :
    ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k :=
  h.2.2.1

/-- **The `j`-condition of IUT I, Def. 3.1** (`j(E_F) ∉ excJ`), from `Phase1Hyp`: proved by
`HodgeTheater.j_notMem_excJ` from the conjunct `CanLift27ArithNonCMAlgClosed` and the core
condition IUT I Def. 3.1 (d) of `D` (the values `0`, `1728` are
excluded unconditionally by the multiplicative reduction at `V^bad`). -/
theorem Phase1Hyp.hj (h : Phase1Hyp D) : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F) :=
  j_notMem_excJ D h.2.2.2

/-- **The Belyi cuspidalisation `hS`** ([AbsTopII] Cor. 3.7, 3.8) for the once-punctured curve
`(E_F)_K ∖ {O}`, from `Phase1Hyp`: `belyiCuspSpec_oncePunctured` (curves-jacobian's
`belyiCusp_spec`), whose only input is `hDGC`, with `E_K[2]` rational by IUT I Def. 3.1 (b)
(`splits_Ψ₂Sq_of_sixTorsionRational`, as in `splits_Ψ₂Sq_XKu`). Not an assumption. -/
theorem Phase1Hyp.belyiCuspSpec (h : Phase1Hyp D) :
    BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out := by
  have hE : (EK D).Ψ₂Sq.Splits := by
    haveI : IsAlgClosed D.Fbar := IsAlgClosure.isAlgClosed D.F
    rw [WeierstrassCurve.map_Ψ₂Sq]
    exact (splits_Ψ₂Sq_of_sixTorsionRational D.global.six_torsion_rational).map _
  exact belyiCuspSpec_oncePunctured (AlgebraicClosure D.Kt) h.hDGC hE

variable (D)

/-! ### The three parts, as currently formalised -/

/-- **IUT III, Theorem 3.11 (i), as currently formalised** (the statement of `thm311_i`,
`Main.lean`): the functoriality and étale-picture part for the raw output `raw D` (**formal given
`run`**, as in the paper: "follow immediately from the definitions"), and the last clause, the
compatibility with the bi-coricity poly-isomorphisms of Thm. 1.5 (iii): (second conjunct) for the
`V^non`-parts of the `D⊢`-prime-strips (both sides are full poly-isomorphisms; the content is
`biCoric_eq_univ`), and (third conjunct, WP-ARC, WP-ARC3) for the whole strips, pairs (`V^non`-part,
`V^arc`-part, `restrictAll`), against `biCoricAll h.1 (n, 0) (n', 0)` (WP-ARC3,
`restrictAll_etalePicture`): the bi-coricity of the whole `D⊢`-prime-strips along paths of the
lattice, with the **vertical and horizontal** arrows at `V^non` and at `V^arc` (a vertical step uses
one log-link for both parts; at `V^arc` it induces the mono-analyticisation `vertArcVdash`, `id` or
`conj` on `D⊢_w`). Both sides are full (`biCoricAll_eq_univ`); the fullness of the archimedean
portion `horizArc` of a horizontal arrow on `D⊢_w` holds **by construction** (a modelling choice).
`LatticeUniformization` is not used. The raw output is not the paper's (the vertically coric
`Ψ^⊥_LGP` of (b') is the Kummer image of the field-side `Ψ⊥`, its Gaussian element not computed
from the theta class of `Π_v`, WP-PSI; the (Ind2)-action is trivial on (b) `gaussF` and (c)
`modF`, which are not subsets of the packets; `Main.lean`, `raw`).

Fourth conjunct (WP-GAP, datum (b); IUT III Thm. 3.11 (i)(b), Prop. 3.5 (i), (ii)(c)): at every
`v ∈ V^bad`, for every label `j` and level `m`, `MonoTheta.PsiGaussFromPiV hv j m` (proved by
`MonoTheta.psiGaussFromPiV` from `h.1.pivCountable`, `h.1.pivGalSurj`): on an
open subgroup `Fix(T) ∩ Fix(μ_{m+1})` of `G_{K_v}`, the ratio of the theta class `thetaClassV` of
the genuine `Π_v` at moved evaluation elements labelled `j + 1` and `0` is, for every
`K_v`-embedding `ψ : \bar{ℚ}_p → k̄`, the value of the mod-`(m+1)` Kummer class
`(κ(svSign)^{j+1}·gaussEt_j^ℓ)^{−1}`, where `gaussEt` is the Gaussian element of WP-PSI's
`Ψ⊥_LGP`. Here `svSign = s_v·q_v^{-ℓ}` is built from the theta side's `s_v` and `D.qroot`; by the
proved `kum_sv_zpow_neg_sq` the right-hand side is `κ(s_v^{-(j+1)²})` mod `m + 1`, and the link to
`gaussEt` is the proved identity `s_v² = q_v^{2ℓ}` (`qv_eq_qroot_pow`). So this compares the theta
class of `Π_v` with `gaussEt` only through that identity (the constructions are not fully
independent); it does **not** compute `Ψ⊥_LGP` from `Π_v`: `gaussEt` is still **defined** from
`D.qroot`, only its `ℓ`-th power up to the undetermined
sign `svSign` enters, and only on an open subgroup, modulo `m + 1` (which does not determine
`gaussEt`).

Fifth conjunct (WP-GAP7, datum (b), "equipped with a(n) [multiplicative] action on
`⊗_j I^ℚ(S±_{j+1,j}; n,◦D⊢_v)`"; IUT III Thm. 3.11 (i)(b), Prop. 3.4): for every prime `p`, index
`j` (label `j + 1 ∈ F*_l`) and choice `c` of places over `p` for the labels of the capsule
`S±_{j+2}`, `Kummer.PsiLGPActV j c` (proved by `Kummer.psiLGPActV`, **no input from `h`**). The
action `Kummer.psiLGPAct j c` of `Ψ⊥_LGP(v)`, `v = c (j + 1)`, on the summand `⊗_t K_{c t}` is
**by construction** (the `j`-th component read back in `K_v` through the inverse Kummer
isomorphism, in the factor labelled `j + 1`). **Proved** at `v ∈ V^bad`: it is faithful;
`y = κ(ζ)·γ^N` changes the normalised log-volume of every region of positive finite measure by
`−N·(j+1)²·ord_p(q_v)·log p` (IUT IV Prop. 1.4 and the Haar modulus); `ord_p(q_v) > 0`; `y` is a
unit iff its action preserves the integral structure `(R_I)^∼` of the summand. **Not:** the
action on the mono-analytic packets of `D⊢`-prime-strips (the summand is the model, read through
WP-A3's identifications), the log-shell integral structure of Prop. 3.2 (ii), (Ind2)-equivariance,
`Ψ⊥_LGP` computed from `Π_v` (`γ` is still defined from `D.qroot`). -/
def Thm311i (h : Phase1Hyp D) : Prop :=
  Thm311iShape (raw D) (alg D) (coricProc D) (etalePicture D) ∧
    (∀ n n' : ℤ, restrict0 '' etalePicture D n n' = biCoric h.1 (n, 0) (n', 0) ∧
      ∀ c ∈ biCoric h.1 (n, 0) (n', 0), ∃ f ∈ etalePicture D n n', restrict0 f = c ∧
        MRRep.transport f (alg D (coricProc D n)) = alg D (coricProc D n')) ∧
    (∀ n n' : ℤ, restrictAll '' etalePicture D n n' = biCoricAll h.1 (n, 0) (n', 0) ∧
      ∀ c ∈ biCoricAll h.1 (n, 0) (n', 0), ∃ f ∈ etalePicture D n n', restrictAll f = c ∧
        MRRep.transport f (alg D (coricProc D n)) = alg D (coricProc D n')) ∧
    (∀ (v : Vnon D) (hv : v ∈ D.VBad) (j : Fin (Iut.Wall.nC D)) (m : ℕ),
      MonoTheta.PsiGaussFromPiV hv j m) ∧
    ∀ (p : Nat.Primes) (j : Fin (Iut.Wall.nC D)) (c : Fin (j.1 + 1 + 1) → LogShell.Vp D p),
      Kummer.PsiLGPActV j c

/-- **IUT III, Theorem 3.11 (ii), the pieces that are currently formalised**, for the `n`-th
column `m ↦ ht D (n, m)` of WP-Λ's log-theta-lattice and the raw output at `Prc(n,∘D⊢_T)`.
Conjuncts (with how each holds):

* (a) (Ind3) shape: the regions `kumRegion D (n, m)` are upper semi-compatible with the possible
  images of the region of the output. **Holds by construction**: the datum (a) is the whole
  log-shell (`thm311_ii_a_upperSemi`).
* (a) one factor of Prop. 3.5 (ii)(a): the Kummer isomorphism maps the étale-like region onto the
  Frobenius-like region (`thm311_ii_a_kummer`; proved, from WP-L's `logIterSet_subset_logShell`).
  The Frobenius-like region does not depend on the column (**by construction**, `frobRegion_eq`).
* (a) tensor packets, (Ind3) `⊆` at `V^non`: the Kummer image of the Frobenius-like packet lattice
  lies in the integral structure `I(Prc_j)_p` of the raw output (`thm311_ii_a_packet`; proved).
  `kumPacket` is the identity on each factor `K_v` **by construction**.
* (a) log-volumes, Prop. 3.9 (ii) for the Kummer isomorphism of packets (`thm311_ii_a_vol`;
  proved, from WP-A3's `packetVol_eq`).
* (a) log-volumes as `m` varies, Prop. 3.9 (iv)(b), **one-label packets only** (capsule `j` with
  `(j : ℕ) = 0`; WP-P39, `Kummer.thm311_ii_a_packetLogLink`; proved): the log-link of the strip
  with label `t` of `ht D (n, m)` maps a Borel set `A` of deep units of `K_v` to `ι(log A)`, and the
  packet log-volumes of the Kummer images of regions with summand projections `E(log A)` and `E(A)`
  agree. From WP-L's Prop. 1.2 (iii) (`logLink_prop12_iii_borel`) and the comparison
  `componentVol = logVol_v / [K_v : ℚ_p]` (`LogShell/PacketHaar.lean`). It holds for every
  `F`-prime-strip alike, so it does not distinguish the vertices of the column.
* (a) log-volumes as `m` varies, Prop. 3.9 (iv)(b), **packets of every capsule `j`** (any number of
  labels), in the form of IUT III Rem. 3.9.4 (v) (WP-P39b, `Kummer.thm311_ii_a_packetLogLinkMulti`;
  proved): for every `ℚ_p`-linear isomorphism `Φ : K_v^σ ≅ ⊗_t K_{c t}` (`v = c α` for a label
  `α`; e.g. coordinates over `K_v` acting through the factor `α`, `Kummer.exists_kvCoords`) and
  Borel sets `A_i` of deep units of `K_v`, the log-link of the strip with label `t` of
  `ht D (n, m)` maps `A_i` to `ι(log A_i)`, and the packet log-volumes of the Kummer images of
  regions with summand projections `Φ(∏ log A_i)` and `Φ(∏ A_i)` agree. From WP-L's Prop. 1.2 (iii)
  in each coordinate and the product form `μ_T(Φ(∏ A_i)) = κ_Φ ∏ μ_v(A_i)` of the packet's Haar
  measure (`LogShell/PacketProduct.lean`). Only product regions are covered (not `R^ss`); it holds
  for every `F`-prime-strip alike, so it does not distinguish the vertices of the column.
* (a) log-volumes as `m` varies, Prop. 3.9 (iv)(b), packets of every capsule `j`, **every Borel
  region in coordinates** (WP-GAP5, `Kummer.thm311_ii_a_packetLogLinkBorel`,
  `Kummer/PacketLogLinkBorel.lean`; stated as the **last** conjunct, (ii).17, so that the numbering
  of the others is unchanged; proved, no input from the hypothesis `h`): for every `Φ` as above and
  **every** Borel set `B ⊆ K_v^σ` of `σ`-tuples of deep units (not only products `∏ A_i`), the
  log-link maps every coordinate `x_i` of `x ∈ B` to `ι(log x_i)`, and the packet log-volumes of the
  Kummer images of regions with summand projections `Φ(Log B)` and `Φ(B)` agree (`Log` = `log` in
  every coordinate). So every Borel region of the packet inside `Φ(U^σ)` (`U` the deep units) is
  covered. Proved from WP-L's `map_restrict_eq_of_isometryOn` factor by factor, Mathlib's
  `Measure.pi_map_pi` and Lusin–Souslin (the product measure of a non-rectangular `B` is not a
  product of one-factor measures), and WP-P39b's `piMeasure_eq`. The previous conjunct is the case
  `B = ∏ A_i`. Still not covered: regions meeting the non-deep units (e.g. the whole log-shell),
  `R^ss`, `V^arc`; the log-link acts through the chosen coordinates `Φ`; it holds for every
  `F`-prime-strip alike (the log-link at `V^non` does not depend on the strip **by definition**).
* (Ind3) at `V^arc`, the surjections "↠" (Prop. 3.5 (ii)(b); WP-GAP6, `Kummer.ArcUpperSemiArc`,
  `Kummer/ArcUpperSemi.lean`; the **last** conjunct, (ii).18; proved by `Kummer.arcUpperSemiArc`,
  no input from the hypothesis `h`). The archimedean log-link (Def. 1.1 (ii): `exp` is the
  universal covering) is read in `ℂ` through the Kummer readings `LogLink.kummerRead`, and its
  `m′`-th iterate, as a correspondence that only concerns units, relates `z` with `exp^[m′] z` when
  all intermediate values are units (`LogLink.ArcChain`). Proved: the closed ball of radius `π`
  contains a subset that `exp^[m′]` maps **onto** the units on which the iterate is defined
  (`LogLink.arcIterDom m′`), for every `m′ ≥ 1`, in particular for the Kummer images of the units
  of the arc constituents of the column's `F`-prime-strips; `arcIterDom 1` is the unit circle,
  `arcIterDom 2 = {exp(±i)}`, `arcIterDom m′ = ∅` for `m′ ≥ 3` (so the clause is vacuous there);
  and, in the coordinates `z/π` of the genuine packets of `Prc(n,∘D⊢_T)`, elementary tensors of
  numbers of absolute value `≤ π` (one place per factor; units and the points of the `π`-balls)
  lie in the datum `Raw.arcIntegralRun` (a tensor-norm computation). **Not:** the Kummer
  isomorphism from the `F`-prime-strips to the packets at `V^arc` (not constructed; (1), (2) are
  stated for complex numbers, not for images of units under a map of strips); the iterate built
  from the vertical arrows (the universal covering of the units of `A_{†D_v}` is not constructed,
  so the vertices `(n, m)`, `(n, m − m′)` are not compared); everything holds for every
  `F`-prime-strip alike and is stable under the change of reading (complex conjugation).
* (a) log-volumes, Prop. 3.9 (iv)(a), only on the **ambient realified product**
  `∏_j F^{⊛ℝ}_mod,j` of Prop. 3.7 (v) (WP-P39b, `ModFrob/LgpVol.lean`; `C^⊩_LGP`, `C^⊩_lgp`
  themselves are not constructed): the procession-normalised log-volume `lgpVol` (a
  **definition**: average over `j` of the global degrees) is invariant under isomorphisms (proved,
  from the product formula), and on objects built from local fractional ideals it is the average
  of `Σ_{V^non} weight_v · logVol_v + Σ_{V^arc} weight_v · log r_v` (proved; content:
  Prop. 3.9 (iii), `deg_eq_logVol_weight`). The datum (c) does not depend on the input or the
  vertex (**by construction**), so the log-link plays no role and nothing distinguishes vertices.
* (b) the unit portions: `G_v`-equivariance of `kumSplit` (`thm311_ii_b_equivariant`;
  proved; `kumSplit` does not depend on the vertex, **by construction**), and the log-links kill
  exactly the torsion units (`thm311_ii_b_log`; proved). The splitting monoids (WP-PSI, last three
  conjuncts, `Kummer/PsiLGPKummer.lean`): the Kummer map is a bijection
  `Ψ⊥_FLGP = PsiLGP.perpUnits v ⥲ Ψ⊥_LGP = PsiLGP.psiLGP v` (`thm311_ii_b_psiLGP`; onto **by
  construction**, `psiLGP` being the Kummer image; injective: proved, `K_v` is Kummer-faithful);
  at `V^bad` the units of `Ψ⊥_LGP` are the Kummer classes of `μ_{2l}(K_v)`
  (`thm311_ii_b_psiLGP_units`; proved, from `‖q_v‖ < 1`); and the roots-of-unity clause: an element
  of `Ψ⊥_FLGP` with a component in `O^×_{K_v}` is the diagonal of a `2l`-th root of unity, killed
  by the log-links of every vertex (`thm311_ii_b_psiLGP_log`; proved). The Frobenius-like
  `Ψ⊥_FLGP` is the model's at every vertex (**by construction**), so nothing here distinguishes
  the vertices, and the paper's comparison of two independent constructions (the Gaussian values
  of the theta class of `Π_v`) is **not** proved.
* (c) the localisations of `kumMOD` form the datum (c) of the raw output (`thm311_ii_c_MOD`;
  **holds by construction**, from `frobMOD_eq_modRun` and `kumMOD_loc`), the non-interference
  Prop. 3.10 (ii) for the datum (c) (`thm311_ii_c_nonInterference`; proved) and the log-Kummer
  clause (`thm311_ii_c_logKummer`; proved). The Frobenioids `F^⊛_MOD`, `F^⊛_mod`
  and the non-compatibility of `M_mod` are not formalised.

Not included: `thm311_ii_b_gen` (holds by construction, about `Ψ^ss_gau`, not `Ψ^⊥`) and
`thm311_ii_a_logVol` (a restatement of WP-L's Prop. 1.2 (iii), valid for every strip). -/
def Thm311ii (h : Phase1Hyp D) : Prop :=
  ∀ n : ℤ,
    UpperSemiCompatible (fun m => kumRegion D (n, m))
        (MRRep.possibleRegion (reg D (coricProc D n)) (alg D (coricProc D n))) ∧
      (∀ (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D),
        kummerTaut' v '' Kummer.kumRegionV (fun m' => ht D (n, m')) m t v =
          Kummer.frobRegion (fun m' => ht D (n, m')) m t v) ∧
      (∀ (m : ℤ) (j : Fin (lstar D + 1)) (p : Nat.Primes),
        Kummer.kumPacket n j p '' (Kummer.frobLattice (fun m' => ht D (n, m')) m j p : Set _) ⊆
          Raw.integralRun D (coricProc D n) j p) ∧
      (∀ (j : Fin (lstar D + 1)) (p : Nat.Primes) (c : Fin (j + 1) → Vp D p)
        (S : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1))),
        packetVol (coricProc D n) j p c (Kummer.kumPacket n j p '' S) =
          componentVol (.finite p) (fun t => placeOf (c t).1)
            (LinAutFamily.packetProj ℚ_[p] c '' S)) ∧
      (∀ (m : ℤ) (t : ZMod D.ℓ) (j : Fin (lstar D + 1)) (hj : (j : ℕ) = 0) (p : Nat.Primes)
        (c : Fin (j + 1) → Vp D p) [MeasurableSpace (Kv D (c 0).1)] [BorelSpace (Kv D (c 0).1)]
        (A : Set (Kv D (c 0).1)), MeasurableSet A →
        A ⊆ Metric.closedBall 1 ‖2 * ((pv D (c 0).1 : ℕ) : Kv D (c 0).1)‖ →
        ∀ S S' : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)),
        LinAutFamily.packetProj ℚ_[p] c '' S = Kummer.capsuleEquiv hj c '' (padicLog '' A) →
        LinAutFamily.packetProj ℚ_[p] c '' S' = Kummer.capsuleEquiv hj c '' A →
        (∀ x ∈ A, ∃ hx : ‖x - 1‖ < 1,
            LogLink.logRingEquiv (pv D (c 0).1)
                (LogLink.logLinkUnits ((ht D (n, m)).FT (Kummer.labelAt (ht D (n, m)) t)) (c 0).1
                  (LogLink.unitOfKv (c 0).1 (principalToUnitGroup hball_auto hx))) =
              LogLink.iotaV (c 0).1 (padicLog x)) ∧
          packetVol (coricProc D n) j p c (Kummer.kumPacket n j p '' S) =
            packetVol (coricProc D n) j p c (Kummer.kumPacket n j p '' S')) ∧
      (∀ (m : ℤ) (t : ZMod D.ℓ) (j : Fin (lstar D + 1)) (p : Nat.Primes)
        (c : Fin (j + 1) → Vp D p) (α : Fin (j + 1)) (σ : Type) [Finite σ]
        [MeasurableSpace (Kv D (c α).1)] [BorelSpace (Kv D (c α).1)]
        (Φ : letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
          (σ → Kv D (c α).1) ≃ₗ[ℚ_[p]] Tensor D.Kt (.finite p) (fun t => placeOf (c t).1))
        (A : σ → Set (Kv D (c α).1)), (∀ i, MeasurableSet (A i)) →
        (∀ i, A i ⊆ Metric.closedBall 1 ‖2 * ((pv D (c α).1 : ℕ) : Kv D (c α).1)‖) →
        ∀ S S' : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)),
        LinAutFamily.packetProj ℚ_[p] c '' S = Φ '' Set.univ.pi (fun i => padicLog '' A i) →
        LinAutFamily.packetProj ℚ_[p] c '' S' = Φ '' Set.univ.pi A →
        (∀ i, ∀ x ∈ A i, ∃ hx : ‖x - 1‖ < 1,
            LogLink.logRingEquiv (pv D (c α).1)
                (LogLink.logLinkUnits ((ht D (n, m)).FT (Kummer.labelAt (ht D (n, m)) t)) (c α).1
                  (LogLink.unitOfKv (c α).1 (principalToUnitGroup hball_auto hx))) =
              LogLink.iotaV (c α).1 (padicLog x)) ∧
          packetVol (coricProc D n) j p c (Kummer.kumPacket n j p '' S) =
            packetVol (coricProc D n) j p c (Kummer.kumPacket n j p '' S')) ∧
      (∀ (P : Input D) (X Y : ModFrob.LgpAmb D P), (X ≅ Y) →
        ModFrob.lgpVol X = ModFrob.lgpVol Y) ∧
      (∀ (P : Input D) [∀ w : FinitePlace (Fmod D), MeasurableSpace (Kfin D w)]
        [∀ w : FinitePlace (Fmod D), BorelSpace (Kfin D w)]
        (J : Fin (lstar D) → ModFrob.IdFrob (ModFrob.MD D P)),
        ModFrob.lgpVol (ModFrob.ofIdeals J) =
          (∑ j, ((((J j).logRad.support.preimage Sum.inl Sum.inl_injective.injOn).sum
              fun w => ModFrob.weight D (.inl w) * ModFrob.logVol (Kfin D w) ((J j).J (.inl w))) +
            ∑ w : InfinitePlace (Fmod D), ModFrob.weight D (.inr w) *
              Real.log ((J j).rad (.inr w)))) /
            lstar D) ∧
      (∀ (m : ℤ) (v : Vnon D) (σ : Gv D v) (x : Kummer.FrobSSMu v),
        kumSplit D (n, m) v (σ • x.1, x.2) =
          (oxMuMap (conjCont σ) (kumSplit D (n, m) v x).1, (kumSplit D (n, m) v x).2)) ∧
      (∀ (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D) (u : unitGroup (pv D v) (Kv D v)),
        LogLink.logRingEquiv (pv D v)
            (LogLink.logLinkUnits ((ht D (n, m)).FT (Kummer.labelAt (ht D (n, m)) t)) v
              (LogLink.unitOfKv v u)) = 0 ↔
          ∃ k : ℕ, k ≠ 0 ∧ u ^ k = 1) ∧
      (∀ m : ℤ, Set.range (fun x : (Fmod D)ˣ =>
          locMod D (Kummer.kumModEt (ht D (n, m))
            (kumMOD h.hEl h.belyiCuspSpec h.hDGC h.hj (n, m) x) : Fmod D)) =
        Raw.modRun D (coricProc D n)) ∧
      Kummer.integralAll D ∩ Raw.modRun D (coricProc D n) =
        {y | ∃ x : (Fmod D)ˣ, (∃ k : ℕ, 0 < k ∧ (x : Fmod D) ^ k = 1) ∧
          y = Global.locMod D (x : Fmod D)} ∧
      (∀ (m : ℤ) (t : ZMod D.ℓ) {x : (Fmod D)ˣ},
        Global.locMod D (x : Fmod D) ∈ Kummer.integralAll D →
        ∀ (v : Vnon D) (u : unitGroup (pv D v) (Kv D v)),
          ((u : (Kv D v)ˣ) : Kv D v) = LogLink.embFin D v x →
          LogLink.logRingEquiv (pv D v)
              (LogLink.logLinkUnits ((ht D (n, m)).FT (Kummer.labelAt (ht D (n, m)) t)) v
                (LogLink.unitOfKv v u)) = 0) ∧
      (∀ v : Vnon D, Set.BijOn (PsiLGP.kumVec v)
        (PsiLGP.perpUnits v : Set (Fin (Iut.Wall.nC D) → (Kv D v)ˣ))
        (PsiLGP.psiLGP v : Set (Fin (Iut.Wall.nC D) → PsiLGP.HG v))) ∧
      (∀ (v : Vnon D), IsBadK D (D.V.sectFin v) → ∀ y : PsiLGP.psiLGP v,
        IsUnit y ↔ ∃ ζ : (Kv D v)ˣ, ζ ^ (2 * D.ℓ) = 1 ∧
          (y : Fin (Iut.Wall.nC D) → PsiLGP.HG v) = fun _ => PsiLGP.kum v ζ) ∧
      (∀ (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D), IsBadK D (D.V.sectFin v) →
        ∀ x ∈ PsiLGP.perpUnits v, ∀ (j : Fin (Iut.Wall.nC D)) (u : unitGroup (pv D v) (Kv D v)),
          (u : (Kv D v)ˣ) = x j →
          (∃ ζ : (Kv D v)ˣ, ζ ^ (2 * D.ℓ) = 1 ∧ x = fun _ => ζ) ∧
            LogLink.logRingEquiv (pv D v)
                (LogLink.logLinkUnits ((ht D (n, m)).FT (Kummer.labelAt (ht D (n, m)) t)) v
                  (LogLink.unitOfKv v u)) = 0) ∧
      (∀ (m : ℤ) (t : ZMod D.ℓ) (j : Fin (lstar D + 1)) (p : Nat.Primes)
        (c : Fin (j + 1) → Vp D p) (α : Fin (j + 1)) (σ : Type) [Finite σ]
        [MeasurableSpace (Kv D (c α).1)] [BorelSpace (Kv D (c α).1)]
        (Φ : letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
          (σ → Kv D (c α).1) ≃ₗ[ℚ_[p]] Tensor D.Kt (.finite p) (fun t => placeOf (c t).1))
        (B : Set (σ → Kv D (c α).1)), MeasurableSet B →
        B ⊆ Set.univ.pi (fun _ => Metric.closedBall 1 ‖2 * ((pv D (c α).1 : ℕ) : Kv D (c α).1)‖) →
        ∀ S S' : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)),
        LinAutFamily.packetProj ℚ_[p] c '' S = Φ '' ((fun x i => padicLog (x i)) '' B) →
        LinAutFamily.packetProj ℚ_[p] c '' S' = Φ '' B →
        (∀ x ∈ B, ∀ i, ∃ hx : ‖x i - 1‖ < 1,
            LogLink.logRingEquiv (pv D (c α).1)
                (LogLink.logLinkUnits ((ht D (n, m)).FT (Kummer.labelAt (ht D (n, m)) t)) (c α).1
                  (LogLink.unitOfKv (c α).1 (principalToUnitGroup hball_auto hx))) =
              LogLink.iotaV (c α).1 (padicLog (x i))) ∧
          packetVol (coricProc D n) j p c (Kummer.kumPacket n j p '' S) =
            packetVol (coricProc D n) j p c (Kummer.kumPacket n j p '' S')) ∧
      Kummer.ArcUpperSemiArc D n

/-- **IUT III, Theorem 3.11 (iii), the pieces that are currently formalised** (`V^non` only):

* (a) for every horizontal arrow `a → (a.1 + 1, a.2)` (`Kummer.thm311_iii_a`; proved): relative to
  the Kummer isomorphisms `kumTri`, the unit portions of its elements are exactly the full
  poly-isomorphism of `F⊢×μ_△(D⊢_△)` (**both sides full**: `horiz D a = thetaLink D 1` is
  `Set.univ` **by definition**, so the content is WP-T's `unitIso_surjective` and the
  equivariance of `kumTri`); every member of the poly-isomorphism induced by an
  isomorphism of `D⊢_△` is realised by an element lying over it; and these induced
  poly-isomorphisms are not full (Thm. 1.5 (iii)). The `F⊢×μ`-strips are applied to the group
  `G_v`, and the Frobenius-like side is WP-T's strip built from `D` (the same at every vertex,
  **by construction**).
* (d), insulation of `F_mod` from the unit portions (IUT III Rem. 2.3.2; `fmod_unit_insulated`;
  proved from Prop. 3.10 (ii)), for every `†D^⊚` and every homomorphism `F_mod^× → O^×`.
* (d), the κ-coric part at `V^non` (WP-IIID, `Kappa.Genuine.Thm311iiidKappa` for the surjection
  `Kappa.Genuine.prRat D`, WP-SGA; proved by `Kappa.Genuine.thm311iiidKappa` from
  `Mmod.allRelated`): every isomorphism of `D^⊚`s induces a nonempty, functorial poly-isomorphism
  `kapPoly` of the κ-coric pairs `π₁^{rat} ↷ M^{∞κ}` (read through identifications with
  `B(π₁(C̲_K))⁰`; the pair is the genuine one, **not** reconstructed from an abstract `π₁(†D^⊚)`),
  stable under `ker(pr)`; its elements are automorphisms of `M^{∞κ}`, `M^{∞κ×}`; the action
  factors through `π₁^{κ-sol}`; the localization poly-morphisms `M^{∞κ} → M^{∞κ}_v` (`v ∈ V^non`)
  are stabilized. The compatibility with the horizontal arrows holds **by construction** (nothing
  depends on an `F^{⊢×μ}`-prime-strip). No labels `j`, no `V^arc`, no Kummer classes in
  `lim→_H H¹(H, μ_Ẑ)`.

* (c) at `v ∈ V^bad`, the part that is stated (WP-IIIC, `Kummer.Thm311iiicV`, proved by
  `Kummer.thm311iiicV` from `PivCountable D v` (proved from the WP-PLC conjuncts at `v`)
  and the conjunct `PivGalSurj D v` of `Phase1StripHyp`): for every `v ∈ V^bad` **and every
  proof of `MonoTheta.ThetaYddCompatV hv`** (proved by `MonoTheta.thetaYddCompatV hv`, so `hY`
  can be discharged and the conjunct is not vacuous; it is a hypothesis of this conjunct, not of
  `Phase1Hyp`), for WP-iii3's `lim_N` theta monoids `∞Ψ_env = M^×_TM · ∞θ^ℕ`
  at the level `J = Π_v`: (av)
  (`∞θ ∈ ∞Ψ⊥ ⊆ ∞Ψ`, `∞Ψ^μ ⊆ ∞Ψ⊥`, partly **by definition**); `∞θ` is not a unit, `∞Ψ^× = M^×_TM`,
  `∞Ψ⊥ ∩ ∞Ψ^× = ∞Ψ^μ` (proved; the algebraic shape of the splitting, not the splitting by
  evaluation (dv)); the `×μ`-Kummer map `O^×_{K_v} → ∞Ψ^{×μ}` is surjective and kills torsion
  (proved; its kernel is `μ(K_v)` at `J = Π_v`, see `Kummer.Thm311iiicTorsV` below; the Kummer
  poly-isomorphism to `Ψ^ss_cns` is still **not** constructed); (cv) the transition
  isomorphisms of the projective system of environments (proved); and for every homomorphism
  `φ : ∞Ψ^{×μ} → O^{×μ}(G_v)` and **every** automorphism `α` of `fmuTri D v` (the domain/codomain
  of the horizontal arrows), `α ∘ φ ∘ (∞Ψ^μ → ∞Ψ^{×μ}) = φ ∘ (∞Ψ^μ → ∞Ψ^{×μ})` (**formal**, by
  definition of `×μ`). The Frobenius-like row (WP-FROB, `Kummer.FrobRowV`, proved by
  `Kummer.frobRowV` from the same inputs): the Frobenius-like theta monoid
  `Ψ_F = O^×_{K_v} · Θ_F^ℕ`, `Θ_F` = MR14's theta level units of the chosen system (**not** a theta
  function of the Hodge theater's tempered Frobenioid `tempFrobVF`, which has none), and its
  Kummer map `κ` to `∞Ψ_env`: `κ(Θ_F) = ∞θ_env` (**by definition**), `κ` on constants is the
  Kummer map of `K_v` through the augmentation (proved), `κ(Ψ_F) = ∞Ψ_env` (proved), `Θ_F` not a
  unit, `κ` respects `⊥`, units, torsion (proved), and (WP-KUMINJ) the Kummer map of `K_v` on `Π_Ÿ̲`
  is injective on `K_v^×`, hence `Ψ_F → ∞Ψ_env` is injective (proved; so `κ` is an isomorphism
  `Ψ_F ≃* ∞Ψ_env`, `Kummer.kumPsiVEquiv`; for this `Ψ_F`, not the Hodge theater's). The torsion
  and `×μ` parts (WP-GAP2, `Kummer.Thm311iiicTorsV`, proved by `Kummer.thm311iiicTorsV` from the
  same inputs, via WP-F2's `infPsiTors_eq'` and WP-KUMINJ's `kumV_injective`, and, for the
  surjectivity of `kumXmuV`, WP-IIIC's `kumXmuV_surjective`, which comes from WP-F2's
  `infPsiUnits_eq'`):
  `∞Ψ^μ_env = kumV(μ(K_v))` with the Kummer isomorphism `μ(K_v) ≃* ∞Ψ^μ_env` (the level-`J = Π_v`
  shadow of (bv), **not** (bv): the paper's torsion is `Πμ ⊗ Q/Z`, all roots of unity, over the
  direct limit over `J`, which is not formed), and `kumXmuV a = 1 ↔ a ∈ μ(K_v)`, so
  `O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env` via `kumXmuV` (the source is field-theoretic, not the
  Frobenius-like monoid of a Hodge theater). The comparison with `Ψ^ss_cns(†D⊢_△)^{×μ}_v`
  (WP-GAP3, `Kummer.Thm311iiicCnsV`, proved by `Kummer.thm311iiicCnsV` from the same inputs and
  WP-A1's local class field theory): a homomorphism `κ : ∞Ψ^{×μ}_env → O^{×μ}(G_v)` with
  `κ (kumXmuV a) = kumUnits v [ι a]` (**by definition**; it determines `κ`), **injective**
  (proved) and with image **exactly** `latticeG G_v ⊤`, the image of `O^×(G_v)` built from `G_v`
  alone (proved), hence fixed by the inner automorphisms of `G_v` (formal). This is the final upper
  horizontal arrow of the diagram of Thm. 2.2 (ii) at the level `J = Π_v` only (onto the lattice
  of `G_v`, not onto `O^{×μ}(G_v)`), built through the field `K_v` and `ι : K_v → \bar{ℚ}_p`, not
  by the group-theoretic algorithm of Prop. 2.1 (vi) (`G_{K_v}` of `Π_v` is not compared with
  `G_v`); one map, not the poly-isomorphism. The direct limit over `J` on torsion (WP-GAPJ,
  `Kummer.Thm311iiicLimV`, proved by `Kummer.thm311iiicLimV` from the same inputs): WP-iii3's
  construction at every level `J_L = aug⁻¹(G_L)` (`L/K_v` finite in `Ω`; `Π_Ÿ̲ ∩ J_L`, `J_L → G_L`,
  Kummer map `kum_L` of `L`, `∞θ` restricted), `∞Ψ^μ_env(J_L) = kum_L(μ(L))` with `kum_L` injective
  (proved), restrictions compatible with the Kummer classes (proved), and
  `lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)`, all roots of unity (proved; Mathlib `DirectLimit`). This is (bv)
  with `μ(Ω)` in place of `Πμ ⊗ Q/Z` (no cyclotomic rigidity), over the `J_L` only (not all open
  `J`), and on torsion only. The `×μ`-parts over the same levels (WP-GAP4,
  `Kummer.Thm311iiicXmuLimV`, proved by `Kummer.thm311iiicXmuLimV` from the same inputs and WP-A1's
  local class field theory): at every level `O^×_L → ∞Ψ^{×μ}_env(J_L)` is surjective with kernel
  `μ(L)` (proved), and for a chosen `τ : k̄ ≅ \bar{ℚ}_p` extending `ι` there is an isomorphism
  `Λ : lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}(G_v)` (proved bijective; `Λ [kumXmuL a] = [τ a]` by
  definition) extending `κ` above on the restrictions of `∞Ψ^{×μ}_env` (proved): `κ` extended onto
  `O^{×μ}(G_v)`, over the `J_L` only, through the fields (not Prop. 2.1 (vi)), one isomorphism (not
  the poly-isomorphism).
  The cyclotomic rigidity (WP-CYCR, `Kummer.Thm311iiicCycV`, proved by `Kummer.thm311iiicCycV`
  from the same inputs, a pass-through of WP-DOV's `MonoTheta.etThCor219Cyc_thetaClassV_of_pi`): the
  **implication** `NikolovSegalLCSClosed.{0} → TempSlimPiX (X̲_v) → DeltaXTwoGenEtV D v → ∀ N ≥ 1,
  EtThCor219Cyc hv N (thetaClassV hv N hY)` ([EtTh] Cor. 2.19 (i) for the genuine environment
  `envD` at the theta class and every environment isomorphic to it; substantive, not by
  definition). Vacuous if an antecedent fails; `DeltaXTwoGenEtV` is published only modulo an
  unformalised identification. Model caveat: at `η̈^Θ` itself (not its `ℓ`-th root) the pairing is
  `ℓ` times an isomorphism. The conclusion is **weaker** than [EtTh] Cor. 2.19 (i):
  `EtThCor219Cyc` identifies the algorithm's relation `IsCyc` with `s^alg(l) ↦ x(l)⁻¹`, but does
  not assert that it is an isomorphism of cyclotomes. At `x = η̈^Θ` this map is `ℓ` times an
  isomorphism, so for `ℓ ∣ N` it is not one, and for `ℓ ∤ N` bijectivity is not stated either.
  It is **not** used to upgrade the `μ(Ω)` of `Thm311iiicLimV` to
  `Πμ ⊗ Q/Z`.
  (dv) at finite level (WP-DV, `Kummer.Thm311iiicDvV`, proved by `Kummer.thm311iiicDvV` from the
  same inputs): for every level `j` there are `i ∈ K_v` (`i² = −1`) and a **homomorphic section**
  `s : Fix(T) →* Π_Ÿ̲ ⊆ Π_v` of `augV` over an open subgroup `Fix(T) ⊆ G_{K_v}`, all of whose values
  are moved evaluation elements (Galois elements of a base point over a place `A₀`, moved to the
  base point `Vv D v` of `Π_v` along an adapted change of base point) over a place over a point
  `u₀`, `u₀^{2(j+1)} = i`, of a finite extension of `K_v` (the evaluation point labelled `0`)
  (proved: WP-DV's `tempPlaceSection` of the place and `exists_evalSecPl`); along `s`, at level
  `j + 1`, the normalised theta `θ° = ∞θ_env · kumV(Θ̈(i))^{−1}` restricts to `1` (proved, from
  MR14's evaluation at the place moved to `Vv D v`, WP-PSI3/5), `kumV a` restricts to the Kummer
  cocycle of `a` (formal); every element of `⟨θ°⟩·∞Ψ^μ_env` is uniquely `kumV(a)·θ°^k` with
  `a ∈ μ(K_v)` (uniqueness proved from WP-F2's `thetaGeomNontriv` and WP-KUMINJ) and has the same
  restriction along `s` as `kumV(a)`: the splitting `⟨θ°⟩·∞Ψ^μ_env ↠ ∞Ψ^μ_env` is computed by
  restriction to the zero-labelled evaluation section, at one level `j + 1` at a time.
  (dv) beyond one level (WP-DV2, `Kummer.Thm311iiicDv2V`, proved by `Kummer.thm311iiicDv2V` from
  the same inputs): (D) `‖Θ̈(i)‖ = 1` (proved: `Θ̈(i) = i·θ(1)`, `θ(1) = 2 + R`, `‖R‖ < 1`,
  `‖2‖ = 1`), hence `θ° ∈ ∞Ψ_env` and `⟨θ°⟩·∞Ψ^μ_env ⊆ ∞Ψ_env`, and `θ°` is a compatible family
  in `N`; (A, finite sets of levels) for every finite set `F` of levels **one** section
  `s : Fix(T) →* Π_Ÿ̲` of `augV` along which `θ°` restricts to `1` at every level in `F` (WP-DV's
  section at level `∏ F` and the compatibility of the restrictions in `N`); (B, geometric
  conjugates) for `δ ∈ Π_Ÿ̲` with `augV δ = 1`, `δ·s·δ⁻¹` is again a section along which `θ°`
  restricts to `1` (cocycle identity for MR14's theta cocycles). **Not:** one section for all
  levels (the limit over `N`; the section depends on `F`), conjugacy by `Δ^±_v` (only
  `ker(augV) ∩ Π_Ÿ̲`) and the independence of the choices (place, base point, change of base
  point), all of `G_{K_v}` (points over `K'`).
  Not stated: the cyclotomic rigidity beyond one `N` at a time (reconstruction of `Π_μ`, discrete
  rigidity), the lifting of `Aut(Π_v)` to the environments, (bv) with `Πμ ⊗ Q/Z` and the limit
  of the whole `∞Ψ_env`, (dv) in the limit over `N`, the poly-isomorphisms
  `n,◦R ⥲ n+1,◦R` (the identity **by construction**: no vertex argument).

(iii)(b) now exists at the `F⊢×μ` level as `Kummer.envConj_image` (both sides full; (a)
conjugated by the by-construction `natEnv`), but it is **not** included in `Thm311iii` or
`thm311`; see `Kummer.thm311_iii_partial`.

Not formalised in `Thm311iii`: (b), the rest of (c) (see above), the rest of (d) (Theorem 2.2
for the genuine theta monoids; for the `∞κ`-coric structures: the labels, `V^arc`, the Kummer
classes and the group-theoretic reconstruction), and `V^arc`.

Since WP-SGA the statement no longer refers to `Phase1Hyp` (the surjection is `prRat D`, not chosen
from a conjunct); the argument `_h` is kept so that the signature of `thm311` is unchanged. The
proof of the (c) conjunct uses `Phase1StripHyp` (WP-PLC conjuncts, `PivGalSurj` at `V^bad`). -/
def Thm311iii (_h : Phase1Hyp D) : Prop :=
  (∀ a : ℤ × ℤ,
    Kummer.kumConj '' horiz D a = Set.univ ∧
      (∀ c : TriIso D, Kummer.fmuInduced c ⊆
        {φ | ∃ L ∈ horiz D a, horizVdash L = c ∧ Kummer.kumConj L = φ}) ∧
      ∃ φ : ∀ v, (Kummer.fmuTri D v).Iso (Kummer.fmuTri D v),
        ∀ c : TriIso D, φ ∉ Kummer.fmuInduced c) ∧
    (∀ (A : DCircCat D) (s : Global.MmodKum D A),
      ((∀ w : FinitePlace (HodgeTheater.Fmod D),
          ‖(Global.locMod D (Global.kumFmod A s : HodgeTheater.Fmod D)).1 w‖ ≤ 1) ∧
        ∀ w : InfinitePlace (HodgeTheater.Fmod D),
          ‖(Global.locMod D (Global.kumFmod A s : HodgeTheater.Fmod D)).2 w‖ ≤ 1) →
      ∀ (p : ℕ) [Fact p.Prime] (ι : (HodgeTheater.Fmod D)ˣ →* unitsOneBar p)
        (φ : OxMuBar p ≃* OxMuBar p),
        (QuotientGroup.mk (ι (Global.kumFmod A s)) : OxMuBar p) = 1 ∧
          φ (QuotientGroup.mk (ι (Global.kumFmod A s))) =
            QuotientGroup.mk (ι (Global.kumFmod A s))) ∧
    Kappa.Genuine.Thm311iiidKappa D (Kappa.Genuine.prRat D) ∧
    ∀ (v : Vnon D) (hv : v ∈ D.VBad) (hY : MonoTheta.ThetaYddCompatV hv),
      Kummer.Thm311iiicV hv hY ∧ Kummer.FrobRowV hv hY ∧ Kummer.Thm311iiicTorsV hv hY ∧
        Kummer.Thm311iiicCnsV hv hY ∧ Kummer.Thm311iiicLimV hv hY ∧
          Kummer.Thm311iiicXmuLimV hv hY ∧ Kummer.Thm311iiicCycV hv hY ∧
            Kummer.Thm311iiicDvV hv hY ∧ Kummer.Thm311iiicDv2V hv hY

/-! ### The theorem -/

variable {D}

/-- (i) of `thm311`: `thm311_i`. -/
theorem thm311_i_of_phase1Hyp (h : Phase1Hyp D) : Thm311i D h :=
  ⟨(thm311_i h.1).1, (thm311_i h.1).2.1, (thm311_i h.1).2.2, fun v hv j m =>
    MonoTheta.psiGaussFromPiV hv (h.1.pivCountable v hv) (h.1.pivGalSurj v hv) j m,
    fun _ j c => Kummer.psiLGPActV j c⟩

/-- (ii) of `thm311`: the WP-K and WP-ii lemmas at the `n`-th column, conjoined (there is no
single `thm311_ii`). -/
theorem thm311_ii_pieces (h : Phase1Hyp D) : Thm311ii D h := fun n =>
  ⟨thm311_ii_a_upperSemi n, fun m t v => thm311_ii_a_kummer n m t v,
    fun m j p => thm311_ii_a_packet D n m j p, fun j p c S => thm311_ii_a_vol D n j p c S,
    fun m t _ hj _ c _ _ _ hA hAS S S' hS hS' =>
      Kummer.thm311_ii_a_packetLogLink D n m t hj c hA hAS S S' hS hS',
    fun m t _ _ c α _ _ _ _ Φ _ hA hAS S S' hS hS' =>
      Kummer.thm311_ii_a_packetLogLinkMulti D n m t c α Φ hA hAS S S' hS hS',
    fun _ _ _ e => ModFrob.lgpVol_eq_of_iso e,
    fun P _ _ J => ModFrob.lgpVol_ofIdeals P J,
    fun m v σ x => thm311_ii_b_equivariant (n, m) v σ x,
    fun m t v u => thm311_ii_b_log D (n, m) t v u,
    fun m => thm311_ii_c_MOD h.hEl h.belyiCuspSpec h.hDGC h.hj (n, m) (coricProc D n),
    thm311_ii_c_nonInterference D n,
    fun m t _ hx v u hu => thm311_ii_c_logKummer D (n, m) t hx v u hu,
    thm311_ii_b_psiLGP, fun _ hv y => thm311_ii_b_psiLGP_units hv y,
    fun m t _ hv _ hx j u hu => thm311_ii_b_psiLGP_log (n, m) t hv hx j u hu,
    fun m t _ _ c α _ _ _ _ Φ _ hB hBS S S' hS hS' =>
      Kummer.thm311_ii_a_packetLogLinkBorel D n m t c α Φ hB hBS S S' hS hS',
    Kummer.arcUpperSemiArc D n⟩

/-- (iii) of `thm311`: the two WP-iii results, `Kummer.thm311_iii_a` and
`Kummer.fmod_unit_insulated`, WP-IIID's `Kappa.Genuine.thm311iiidKappa` (from the surjectivity
of `Kappa.Genuine.prRat D` and `Mmod.allRelated`), WP-IIIC's `Kummer.thm311iiicV` and WP-FROB's
`Kummer.frobRowV`, WP-GAP2's `Kummer.thm311iiicTorsV`, WP-GAP3's `Kummer.thm311iiicCnsV`,
WP-GAPJ's `Kummer.thm311iiicLimV`, WP-GAP4's `Kummer.thm311iiicXmuLimV`, WP-CYCR's
`Kummer.thm311iiicCycV`, WP-DV's `Kummer.thm311iiicDvV` and WP-DV2's `Kummer.thm311iiicDv2V`
(all nine from the WP-PLC conjuncts (via
`PivCountable`), `PivGalSurj` in `Phase1StripHyp`; WP-CYCR's an implication from three further
inputs, see `Phase1HypCyc`), conjoined. -/
theorem thm311_iii_pieces (h : Phase1Hyp D) : Thm311iii D h :=
  ⟨fun a => Kummer.thm311_iii_a a, fun A s hint _ _ ι φ => Kummer.fmod_unit_insulated A s hint ι φ,
    Kappa.Genuine.thm311iiidKappa (Kappa.Genuine.prRat D) (Kappa.Genuine.prRat_surjective D)
      (Mmod.allRelated h.hEl h.belyiCuspSpec h.hDGC h.hj),
    fun v hv hY => ⟨Kummer.thm311iiicV hv hY (h.1.pivCountable v hv) (h.1.pivGalSurj v hv),
      Kummer.frobRowV hv hY (h.1.pivCountable v hv) (h.1.pivGalSurj v hv),
      Kummer.thm311iiicTorsV hv hY (h.1.pivCountable v hv) (h.1.pivGalSurj v hv),
      Kummer.thm311iiicCnsV hv hY (h.1.pivCountable v hv) (h.1.pivGalSurj v hv),
      Kummer.thm311iiicLimV hv hY (h.1.pivCountable v hv) (h.1.pivGalSurj v hv),
      Kummer.thm311iiicXmuLimV hv hY (h.1.pivCountable v hv) (h.1.pivGalSurj v hv),
      Kummer.thm311iiicCycV hv hY (h.1.pivCountable v hv) (h.1.pivGalSurj v hv),
      Kummer.thm311iiicDvV hv hY (h.1.pivCountable v hv) (h.1.pivGalSurj v hv),
      Kummer.thm311iiicDv2V hv hY (h.1.pivCountable v hv) (h.1.pivGalSurj v hv)⟩⟩

/-- **IUT III, Theorem 3.11 (i), (ii), (iii), as currently formalised** (MR30 Phase I), for the
objects computed from `D : InitialThetaData.{0}`, conditional only on `Phase1Hyp D` (four named
published inputs, two of them with a **(verify)** mark on the exact form; see `Phase1Hyp`).

**This is not the full Theorem 3.11** (module docstring; `Plans/Phase1Status.md` lists every
deviation). In short: (i) is formal given `run` for a raw output whose `Ψ^⊥_LGP` is the Kummer
image of the field-side `Ψ⊥` (not computed from the theta class of `Π_v`), without the
`ℤ/2`-action on the archimedean packets, and at `V^arc` its last clause uses the vertical and
horizontal arrows, the archimedean portion of the
horizontal ones being full by construction (WP-GAP adds to (i) the comparison
`MonoTheta.PsiGaussFromPiV` of the Gaussian element of `Ψ^⊥_LGP` with the theta class of `Π_v`,
on open subgroups, for `gaussEt^ℓ` up to sign; WP-GAP7 adds the multiplicative action
`Kummer.PsiLGPActV` of `Ψ^⊥_LGP` on the model packet summands: faithful, with its log-volume change
`−N·(j+1)²·ord_p(q_v)·log p`, the action itself by construction); (ii) and (iii) are
conjunctions of partial results, several of which hold by construction or by definition
(labelled in `Thm311ii`, `Thm311iii`), with the Frobenius-like sides taken from the model;
(iii) is only (a), the `F_mod`-insulation of (d) and the κ-coric part of (d) for the genuine pair
(not reconstructed from an abstract `π₁(†D^⊚)`; no labels, no Kummer classes), at `V^non`, and a
part of (c) at `V^bad` that is stated with `ThetaYddCompatV` (inside the conjunct; proved by
`thetaYddCompatV`, not vacuous); its cyclotomic-rigidity part `Kummer.Thm311iiicCycV` is an
implication from three inputs not in `Phase1Hyp` (`Phase1HypCyc`, `thm311_cyc`).
`InitialThetaData` is nonempty
(`Iut.NonVacuity.exists_initialThetaData`; as formalised: Def. 3.1 (a)–(c) literal,
(d)–(f) record model), but no `D` is shown to satisfy the hypothesis, so `thm311` may be
vacuous. (The former conjunct `CanLift27ArithNonCM`, flagged possibly false as formalised over
non-closed fields, is replaced by `CanLift27ArithNonCMAlgClosed`, stated over algebraically closed
fields as in [CanLift], WP-HJ.) -/
theorem thm311 (h : Phase1Hyp D) : Thm311i D h ∧ Thm311ii D h ∧ Thm311iii D h :=
  ⟨thm311_i_of_phase1Hyp h, thm311_ii_pieces h, thm311_iii_pieces h⟩

/-! ### The extended hypothesis for cyclotomic rigidity (WP-CYCR) -/

variable (D) in
/-- **The three further inputs of the cyclotomic rigidity at the theta class** (WP-CYCR;
`Kummer/Thm311iiicCyc.lean`), **not** part of `Phase1Hyp` (debts.txt line `Phase1HypCyc`):

1. `NikolovSegalLCSClosed.{0}` [`NikolovSegalLCSClosed`; Nikolov–Segal, Ann. of Math. 165 (2007);
   checked against the arXiv abstract only]. Published.
2. at every `v ∈ V^bad`, `TempSlimPiX` at `X̲_v` [`TempSlimPiX`; [SemiAnbd] Ex. 3.10, last
   sentence; for tempered-fundamental-groups' `temperedPi1`, identified with André's `π₁^temp` by
   its proved Theorem A]. Published.
3. at every `v ∈ V^bad`, `DeltaXTwoGenEtV D v` [`DeltaXTwoGenEtV`; [SGA1] Exp. XIII Cor. 2.12,
   numbering unchecked]. **Not verbatim published**: it is about the étale `π₁` of `Spec R_{K̄_v}`
   (`R` the coordinate ring of the base change of `DGXv D v`); the identification with
   `π₁(E_v ⊗ K̄_v ∖ {O})`, to which SGA1 applies, is not formalised. Expected true.

Kept separate from `Phase1Hyp` because of 3.; `thm311` does not take it (its conjunct
`Kummer.Thm311iiicCycV` is an implication from these inputs at `v`). -/
def Phase1HypCyc : Prop :=
  EtaleTheta.Env.NikolovSegalLCSClosed.{0} ∧ ∀ v : Vnon D, v ∈ D.VBad →
    EtaleTheta.TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v)
        (Vv_comap D v) ∧
      DeltaXTwoGenEtV D v

/-- **[EtTh] Cor. 2.19 (i) (cyclotomic rigidity) at the theta class of the genuine `Π_v`, for
every `v ∈ V^bad` and `N ≥ 1`**, under `Phase1Hyp D` and `Phase1HypCyc D` (WP-CYCR): the
`Kummer.Thm311iiicCycV` conjunct of `thm311` with its inputs discharged by `Phase1HypCyc`. A
pass-through; the content is WP-DOV's `MonoTheta.etThCor219Cyc_thetaClassV_of_pi`. Not the
reconstruction of `Π_μ`, compatibility over `N` not stated (no discrete rigidity), and with the
model caveat of `EtThCor219Cyc` (the pairing is `ℓ` times an isomorphism). The conclusion is
weaker than [EtTh] Cor. 2.19 (i): `EtThCor219Cyc` identifies the algorithm's relation `IsCyc` with
`s^alg(l) ↦ x(l)⁻¹`, but does not assert that it is an isomorphism of cyclotomes. At `x = η̈^Θ`
this map is `ℓ` times an isomorphism, so for `ℓ ∣ N` it is not one, and for `ℓ ∤ N` bijectivity is
not stated either. -/
theorem thm311_cyc (h : Phase1Hyp D) (hc : Phase1HypCyc D) (v : Vnon D) (hv : v ∈ D.VBad)
    (hY : MonoTheta.ThetaYddCompatV hv) (N : ℕ) [NeZero N] :
    MonoTheta.EtThCor219Cyc hv N (MonoTheta.thetaClassV hv N hY) :=
  ((thm311 h).2.2.2.2.2 v hv hY).2.2.2.2.2.2.1 hc.1 (hc.2 v hv).1 (hc.2 v hv).2 N

end Iut.Multiradial

end
