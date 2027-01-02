# MR30 Phase I: a top-down plan for the real IUT III, Theorem 3.11

*2026-12-21. Branch `mr30-phase1-plan`; skeleton in `Iut/Multiradial/Main.lean` (compiles, CI green;
no `sorry`/`axiom`; one new debt alias `Phase1StripHyp`). Revised 2026-12-22 after the independent review
of PR #38 (`reviews/iut-pr38`).*

**Status of the work packages (orchestra, 2026-12-21).** WP-A1, WP-A2, WP-H1, WP-S and WP-H2 (§4) have been
started. WP-S is implemented in PR #42 (`PrimeStrip/Phase1Switch.lean`), with the deviation noted in §3.2/§4/§5
(`TauLift` at `V^bad` stays an IUT-internal input). WP-B0 is to continue PR #40 (MR15 Layer B), not to start fresh.
WP-B0 was split (2026-12-22): WP-B0a (genuine theta setting of `Π_v`, `envD` up to the theta class, debts #13) is done; WP-B0b (the
theta class of the genuine `Π_v`) is open, see §4 (2026-12-23: the input `l·Δ_Θ` is fixed and #13 consolidated in PR #55;
the class itself is still open). **WP-B0c (PR #73, 2026-12-25):** the class is constructed (`thetaClassV`,
`envDTheta`, `MonoTheta/ThetaClassV.lean`) by transporting MR14's class along generic tempered transports, conditional
on one compatibility `ThetaYddCompatV` (proved since by WP-YDD, `thetaYddCompatV`); `hx13`
is proved for it; see §4.
WP-B2 was split (2026-12-23): WP-B2a (evaluation points, Gaussian values, PR #65) is done for MR14's class of
the Tate curve; the transport to the genuine `Π_v` waits for WP-B0b; WP-B2b (Gaussian monoids, IUT II §3–4) is open.
**WP-B2c (PR #88, 2026-12-25):** tempered evaluation sections of rational points (moved to the base point of
`Π_v`), and the Gaussian values `s_v^{−a²}·Θ̈(i)` of the genuine theta class of `X̲_v` at base points over the
evaluation points, proved without new debt; open: the rational points over the evaluation points, the
base-point independence of the class, and instantiating WP-B2b/WP-H2e; see §4.
**WP-RIG (PR #110, 2026-12-27):** the chosen theta system of `thetaClassV` is unique: `exists_thetaSys` gained
the clause `ThetaSysExplicit` (from MR14), and every system satisfying it is the chosen one
(`eq_thetaSys_of_explicit`, proved from values at Tate points); this is not [EtTh] Thm 1.6 (§3.2).
**WP-RAW (2026-12-25, PR #78):** `Pending` is deleted. `raw D`, `run D`, `alg D`, `reg D` are computed from `D`,
and `thm311_i` is stated for them. The input-dependent (Ind2)-group is `LogShell.Ind2At`. Which components of
(a)–(c) are genuine is listed in §4 WP-RAW and in the §3.2 row "raw output".
**WP-RAW2 (2026-12-25, PR #84):** the raw output also contains the integral structures `I(P_j)_p ⊆ I^ℚ(P_j)_p`
of the tensor packets, the procession-normalised log-volumes and the positions of `M^⊛_MOD` in the packets
(`V^non`); `Ism` on the packets, `Ψ^⊥_LGP` and the archimedean packets are still missing (§4 WP-RAW2).
**WP-RAW3 (2026-12-26, PR #93):** the copies of `Ism(P_{j,t,v})` act on the tensor packets
(`LogShell/IsmPacket.lean`, through the comparison `unitsQ(G_v) → ℚ ⊗ O^{×μ}(G_v)` of `LogShell/IsmField.lean`);
proved for the genuine packets: `Ism` fixes `I(P_j)_p` and all packet and procession-normalised log-volumes
(`raw_ind2_fixed`; the (Ind2)-invariance implicit in IUT III Thm 3.11 (i)(a) / Prop. 3.9 (ii), not a separate
assertion of the paper). New component (b') `Raw.splitPosF`: positions of the **field-side**
splitting monoids `Ψ⊥ = μ_{2l}·(q_v^{j²})^ℕ` at `V^bad` in the packets (not the vertically coric `Ψ⊥_LGP`; §4 WP-RAW3).
**WP-RAW4 (2026-12-28, PR #114):** the `ℤ/2`-copies of (Ind2) at `V^arc` (only the angular inversion, i.e. complex conjugation: see the scope note below) act on the archimedean tensor
packets, which are now computed from the procession (`LogShell/ArcIsmPacket.lean`: `ArcPacket P j`, the model
packet read through all identifications `C(P_{j,t,v}) ≃ O^▷_ℂ`); proved: equivariance of the transport,
the action is the one induced on the log-shells, `ℤ/2` fixes `I(S_j; P_∞)` and the archimedean log-volumes
(`raw_ind2_fixed` extended). New component (c'_∞) `Raw.arcModPosF`: positions of `M^⊛_MOD` in the archimedean
packets (by construction, as (c'): independence of the identifications and `ℤ/2`-invariance, the datum being the union over all identifications and all `σ_v`; only the relabelling is a proof). Scope: Only the `ℤ/2` of automorphisms of `C(P_{j,t,v})` acts, i.e. the angular inversion, which is complex conjugation; the paper's poly-automorphism of IUT III Prop 1.2 (vii) is the orbit under independent `{±1}` on the radial and the angular factor, so the radial-sign and `−1` copies of (Ind2) are not made to act (as in WP-A2's deviation note). (Ind2) on (b) `gaussF`, (c) `modF` stays the identity, with the reason (not subsets of the packets);
§3.2 row "raw output", §4 WP-RAW4.
**WP-ARC (2026-12-25, PR #91):** caveat H5 lifted at the level of the model (the archimedean `D_v` is
`E_{Λ_v}`, `Λ_v` the lattice of `E_v`, under the new §3.1 debt `LatticeUniformization`); the archimedean
`F^{⊢▶×μ}`-constituents from `TM^⊢`, the horizontal bi-coricity at `V^arc` (third conjunct of `thm311_i`) and
the integral structures of the archimedean packets (`Raw.arcIntegralF`). `F^⊚|_v ≅ C_v` at `V^arc` is still not
stated (§4 WP-ARC says precisely why).
**WP-MOD (2026-12-26, PR #95):** the Frobenioids of datum (c): `F^⊛_mod ≌ F^⊛_MOD` of the datum
`Raw.modRun` (IUT III Ex 3.6, Prop 3.7 (i), (ii)) and their realifications, their global degrees (product formula; Haar
log-volumes at `V^non`, Prop 3.9 (iii)) and Prop 3.10 (ii) with the triviality of roots of unity
for Thm 3.11 (ii)(c) (the `m`-compatibility of the "MOD" Kummer isomorphisms holds by construction),
in `Multiradial/ModFrob/`; no debts (§3.2 row "Frobenioids of datum (c)").
**WP-ARC2 (2026-12-26, PR #98):** `F^⊚|_v ≅ F_v` at `V^arc` (`Theater/FCircLocArc.lean`; the space is the set of
affine points of `E_v` with the analytic structure of `ℂ²`, identified with `E_{Λ_v}` under the new §3.1 debt
`WeierstrassAnalyticIso`, row 22), `ψ^NF` at `V^arc` (`Theater/NFBridgePsiArc.lean`), log-volumes of the
archimedean packets with the packet- and procession-normalisations and the invariance under the readings
(`LogShell/ArcPacketVol.lean`, new raw component `Raw.arcNvolF`), and the archimedean Haar computation in the
degree formula of datum (c) (`ModFrob/HaarArc.lean`); §4 WP-ARC2.
**WP-KAPPA2 (2026-12-26, PR #100):** IUT I Rem 3.1.7 (ii) "every element of `L` (resp. `L^□`) is a value of a
κ-coric function" (`L = F_mod`, `(F_mod)_v`), (iii), (iv) (κ-solvable functions, `L_C(κ-sol)`, the exact sequence, `Aut^{κ-sol}`/`Out^{κ-sol}` and the
conjugation square; cartesian under a center-freeness hypothesis) and the field-side Kummer compatibility of the
localization (IUT II Cor 4.8 (iii)), in `Multiradial/Kappa/`; no debts (§3.2 row "κ-solvable functions").
**WP-IIID (2026-12-26, PR #104):** the κ-coric part of IUT III Thm 3.11 (iii)(d) at `V^non` (poly-isomorphisms
`kapPoly` of the genuine pairs `π₁^{rat} ↷ M^{∞κ}` induced by isomorphisms of `D^⊚`s, the kernel indeterminacy,
stability of the localizations) is a conjunct of `Thm311iii`, under one new published debt `AbsTopIIIThm19Rat`
(§3.1 row 23, a new conjunct of `Phase1Hyp`); partial (no labels, no Kummer classes, no reconstruction from an
abstract `π₁(†D^⊚)`); §3.2 row "poly-isomorphisms of the κ-coric pairs".
**WP-IIIC (2026-12-27, PR #108):** a part of IUT III Thm 3.11 (iii)(c) at `V^bad` is a conjunct of `Thm311iii`
(`Kummer/Thm311iiic.lean`, `Kummer.thm311iiicV`), for WP-iii3's `lim_N` theta monoids, **conditional on
`ThetaYddCompatV`** (proved, WP-YDD) (a hypothesis inside the conjunct, not in `Phase1Hyp`): (av), `∞Ψ⊥ ∩ ∞Ψ^× = ∞Ψ^μ`, a surjective
`×μ`-Kummer map from `O^×_{K_v}` (not shown injective) (since WP-GAP2, #160: kernel = `μ(K_v)` at `J = Π_v`, `Kummer.Thm311iiicTorsV`), (cv), and the formal compatibility with all automorphisms of
`F⊢×μ_△(D⊢_△)_v`. No new debt. Not faithful (no Frobenius-like theta side, no cyclotomic rigidity, no (bv), (dv); since WP-GAPJ, #164, `Kummer.Thm311iiicLimV`: the torsion over the direct limit over the levels `J_L = aug⁻¹(G_L)` is `μ(Ω)`, all roots of unity, not `Πμ ⊗ Q/Z`; since WP-GAP4, #165, `Kummer.Thm311iiicXmuLimV`: `lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}(G_v)` extending WP-GAP3's `κ`, through the fields and a chosen `τ : k̄ ≅ \bar{ℚ}_p`);
§3.2 row "Thm 3.11 (iii)(c) at `V^bad`".
**WP-SGA (2026-12-27, PR #107):** `AbsTopIIIThm19Rat` is **proved** (`Kappa.Genuine.absTopIIIThm19Rat`;
`Kappa/RatSurj.lean`, `Kappa/RatSurjMod.lean`) and removed from `Phase1Hyp` (now four conjuncts again); §3.1 row
23, §3.2 row "the natural surjection `π₁^{rat}(C_{F_mod}) ↠ π₁(C_{F_mod})`".
**WP-PSI (2026-12-27, PR #109):** the vertically coric splitting monoid `Ψ^⊥_LGP` at `V^bad` as Kummer classes
in `∏_j H¹(G_v, Ẑ(1))` (`Multiradial/PsiLGP.lean`), used as datum (b') of the raw output (through the inverse
Kummer map), and Thm 3.11 (ii)(b) (`Kummer/PsiLGPKummer.lean`, three conjuncts of `Thm311ii`); no debts. It is
the Kummer image of the field-side `Ψ⊥`: the Gaussian element is not computed from the theta class of `Π_v`
(§3.2 row WP-PSI lists the gaps).
**WP-PSI2 (2026-12-28, PR #112):** `s_v = ±q_v^ℓ` (gap (4) of WP-PSI closed, `Multiradial/PsiLGPTheta.lean`) and
the comparison of `gaussEt` with the theta class of `X̲_v` (`MonoTheta/GaussThetaV.lean`): on the decomposition
group of a base point over the evaluation point labelled `j + 1` (open subgroup fixing the levels, mod `n`), the
theta class is the pull-back of `(κ(±1)^{j+1}·gaussEt_j^ℓ)^{−1}·κ(Θ̈(i))`; no debts. Base points, rational points
at all levels, the `l`-th root and the coefficients remain (§3.2 row WP-PSI2).
**WP-PSI4 (2026-12-28, PR #121):** WP-PSI3's gaps (1) and (2) at `Π_v` are closed: adapted changes of base point
exist from the statement `PivTempDense` (density of `Π^tp` in `Π`, [SemiAnbd] §6; a named debt of WP-PSI4, **since WP-VLINE proved** from #29 `TempDenseV` and #7, `pivTempDense_of_tempDenseV`), and every `σ` in an open
subgroup of `G_{K_v}` is the image of moved evaluation elements at the labels `j + 1` and `0`
(`MonoTheta/ThetaEvalAdapted.lean`, `thetaGaussRecovered_holds`): the Kummer character of
`(svSign^{j+1}·(q_v^{(j+1)²})^ℓ)^{−1}` on that subgroup is computed from the theta class of `Π_v` (§3.2 row WP-PSI4). **Gap (3) is not closed:**
`thetaGaussRecovered_holds` needs `i ∈ K_v` with `i² = −1` and `u, u₀ ∈ K_v^×` with
`u^{2(m+1)} = s_v^{j+1}·i`, `u₀^{2(m+1)} = i`, hence `ζ₈ ∈ K_v` and a power condition on
`s_v^{j+1}·i`; nothing in `D` supplies them, so the theorem is still vacuous at every
`v ∈ V^bad` with `ζ₈ ∉ K_v`.
**WP-PSI5 (2026-12-29, PR #123):** the restriction `ζ₈ ∈ K_v` of WP-PSI4 is removed. Points of MR14's levels over a
finite extension `K'/K_v` replace the `K_v`-rational points: base change of the Tate curve and of MR14's level
function to `K'` (`EtaleTheta/TateBaseChange.lean`), places of `Ω_v` over `K'`-points carrying the class value
`s^{−a²}·Θ̈(i)` (`EtaleTheta/ThetaExtPoints*.lean`), WP-PSI3/4's chain over such places (`MonoTheta/ThetaEvalExt.lean`),
and at `Π_v` **`exists_thetaGaussRecoveredExt`** (`MonoTheta/ThetaEvalExtV.lean`): for every `v ∈ V^bad`, `j`, `m`
the Kummer character of `(svSign^{j+1}·(q_v^{(j+1)²})^ℓ)^{−1}` on an open subgroup of `G_{K_v}` is computed from the
theta class of `Π_v`, from `PivCountable`, `PivGalSurj`, `TempDenseV` and `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`) (§3.2 row WP-PSI5).

**Goal (Christian, 2026-12-21).** "We should be pushing as fast as possible to having a formulation of the real
3.11. It is fine if it still depends on some assumptions of big theorems."

**Target.** `Iut/Multiradial/Main.lean` must state IUT III, Thm 3.11 (i)–(iii). The statement must be about
objects computed from `D : InitialThetaData.{0}` alone, so no strips, Kummer isomorphisms, environments or
lattices are passed in (ROADMAP §1.3, (L2), (L3)). It must be proved from an explicit conjunction
`Phase1Hyp D` of named `Prop`s. Each of these states a *published classical theorem* about genuine objects and
has a line in `scripts/debts.txt` (ROADMAP §8.3, Phase I). The list of such theorems proposed in §3.1 is
longer than the one of ROADMAP §8.3 and needs Christian's sign-off (see the note at the start of §3).

**Sources used.** `ROADMAP.md` (§1, §3–§6), `Plans/MultiradialTarget.md`, `Spec.lean`, `scripts/debts.txt`, and
an inventory of `Multiradial/{PrimeStrip,Theater,MonoTheta,LogLink}`, `ThetaLink`, `LogLink`, `Frobenioid`,
`Concrete`, `Wall` made on 2026-12-21 at `c09a0bb`. The paper texts were **not** available in this session.
Statement numbers come from the ROADMAP, which checked them against the texts. Every point where the reading
of the paper matters is marked **(verify)**.

---

## 0. Summary

1. **What the skeleton gives today** (`Main.lean`, this PR):
   - the genuine input groupoid. These are the `ℓ^±`-processions of genuine `D⊢`-prime-strips, with
     isomorphisms in the sense of IUT I §0. For that, the PR adds a new `Groupoid` instance on `DVdashStrip D`.
   - the genuine `Prc(n,∘D⊢_T)`, the étale-picture symmetries, and the genuine (Ind2)-group (with
     `Ism(G_v)` at `V^non`);
   - Thm 3.11 (i) (formal) for any construction of the output;
   - two proved pieces of (ii): the field-level ingredient of Prop 3.5 (ii)(a) (iterated `log` of the units
     stays in `ι(𝓘_{K_v})`, at the tautological strip; unconditional), and Cor 5.3 (ii) Kummer theory of
     genuine strips (conditional on `Phase1StripHyp`). The log-links do not depend on the strip yet
     (`logIterLink P n := FStrip.Iso.refl _`, WP-L), and the (Ind3) clause of Thm 3.11 (ii)(a) (about the
     output region, through the Kummer isos) is not stated yet.
   - ~~**Missing:** the output data `raw` and the construction `run`, collected in the data-only structure
     `Pending`.~~ **Done in WP-RAW (PR #78):** `raw D`, `run D`, `alg D`, `reg D` are built from `D` and
     `Pending` is deleted. The scope of the components is in §4 WP-RAW. Thm 3.11 (ii) and (iii) are not stated
     yet; §1 gives their intended form.
2. **The bottleneck is no longer the classical theory.** It is the IUT-specific *constructions*:
   - (a)-data: mono-analytic log-shells and tensor packets as functors of a `D⊢`-strip;
   - (b)-data: theta/Gaussian monoids from genuine mono-theta environments;
   - (c)-data: `F_mod` via κ-coric structures;
   - the object-level Hodge theaters, the Θ×μ_LGP-links, and the lattice.

   Under Phase I, all classical inputs can be assumed: [LocAn], [AbsTopIII] Thm 1.9 / Cor 1.10, the [EtTh]
   results, [SemiAnbd], FrdI. So the remaining work is construction and IUT-internal proof.
3. **Recommendation on the FieldLift / MR9 chain (§5).** Stop reducing `FieldLiftEtAlg` → … → `LocalConstKummer`
   further for Phase I. That chain re-proves the local [AbsTopIII] Cor 1.10 (h) / Thm 1.9 (e), which is a
   published, pre-IUT theorem. Take **one** clean statement of it as the Phase I assumption `AbsTopIIICor110h`,
   and move the agents to the construction work packages of §4.
4. **Critical path (§4):** 9 sequential packages, A1/H1/B0 → H2/B1 → B2 → T → RAW → Λ → K → ii/iii → 30.
   The real 3.11 (i) is *stated* after WP-RAW (5 sequential packages), (ii) and (iii) after WP-K (7).
   5 packages can start immediately in parallel (WP-A1, A2, H1, B0, S; WP-B0 continues PR #40), probably
   also WP-C. Under Phase I, a *proved* real 3.11 needs 19 packages, about 25 agent slots with the splits,
   i.e. MR22–MR29 at object level with classical theorems assumed. **Realism:** this is about 25 × 1.5k ≈
   40k lines, against 70–130k lines estimated for MR23–MR30 in STATUS.md; even with more classical input
   assumed, the estimate is probably optimistic by a factor 2–3. WP-B0, WP-H2, WP-B2 and WP-iii are each
   multi-session.

---

## 1. (a) The intended Lean statement

Namespace `Iut.Multiradial`, `variable (D : InitialThetaData.{0})`. Types marked ✅ exist in `Main.lean` now;
⏳ are to be constructed (§2 says how).

```lean
-- ✅ input (genuine, Main.lean)
abbrev Input : Type 1 := Procession (DVdashStrip D) (lstar D + 1)    -- IUT I Def 4.10, Prop 6.9 (ii)
def coricProc (n : ℤ) : Input D                                       -- Prc(n,∘D⊢_T)
def etalePicture (n n' : ℤ) : Set (coricProc D n ⟶ coricProc D n')    -- full poly-iso
abbrev Ind2 : Type := Ind2Group (lstar D) (Vall D) (IsmAll D)        -- Ism(G_v), ℤ/2 at V^arc

-- ✅ output (WP-RAW, PR #78; components in `Multiradial/Raw.lean`, scope in §4 WP-RAW)
def raw : RawOutput (Input D) LogShell.Ind2At       -- data (a)–(c) from P; (Ind2)-group of the input
def run : (raw D).F.sections                       -- the algorithm (naturality: §4 WP-RAW)
def alg (P : Input D) : MRRep (raw D) P := MRRep.mk ((run D).val P)   -- n,∘R^LGP
def reg (P) : (raw D).F.obj P → Set ((LogShell.capsuleShells D).obj P)
                                                   -- the region of (a) in the coordinates of P;
                                                   -- ⏳ the region in the Frobenius-like container
                                                   -- through the Kummer isos (WP-K)

-- ✅ lattice (WP-Λ, PR #81); Kummer isomorphisms partly (WP-K, PR #83, `Kummer/Lattice.lean`; the
-- actual Lean types differ from the sketch below, see §4 WP-K)
def ht (a : ℤ × ℤ) : HT D                          -- genuine Θ^{±ell}NF-Hodge theater (bridges)
def vert (a) : LogLinkHom (ht D a).F (ht D (a.1, a.2+1)).F            -- log-link (genuine, MR26)
def horiz (a) : ThetaLGPLink (ht D a) (ht D (a.1+1, a.2))             -- Θ×μ_LGP-link (MR25/MR29)
def kumRegion (a : ℤ × ℤ) : Set (Region D)         -- Frobenius-like log-shell data of ht a,
                                                   -- pushed through the Kummer isos (Prop 3.5)
def kumSplit (a) : ModMu (splitMonoid (ht D a)) ≃* ModMu ((raw D).splitPart …)   -- (ii)(b)
def kumMOD (a) : M_MOD (ht D a) ≃* (raw D).MODPart …                               -- (ii)(c)

-- the theorem
theorem thm311_i_functorial : Thm311iShape (raw D) (alg D) (coricProc D) (etalePicture D)  -- ✅ (formal given run)
theorem thm311_i (h : Phase1StripHyp D) : Thm311iShape … ∧ ∀ n n', restrict0 '' etalePicture D n n' =
    biCoric h (n, 0) (n', 0) ∧ …   -- ✅ last clause (WP-Λ2; V^non-parts of D⊢-strips)
    ∧ ∀ n n', restrictAll '' etalePicture D n n' =
      biCoricAll h (n, 0) (n', 0) ∧ …   -- ✅ whole strips, V^arc with vertical and horizontal arrows (WP-ARC, WP-ARC3)
theorem thm311_ii (h : Phase1Hyp D) (n : ℤ) :
    -- (a) (Ind3): the Frobenius-like regions of the column n are upper semi-compatible with the
    --     possible images of the output, and the log-volumes agree (Prop 3.9 (iv))
    UpperSemiCompatible (fun m => kumRegion D (n, m)) (possibleRegion (reg D) (alg D (coricProc D n)))
    ∧ (∀ m, vol (kumRegion D (n, m)) ≤ vol (possibleRegion …)) ∧ …
    -- (b) splitting monoids: compatible with no indeterminacy, up to μ (`ModMu`, Rem 3.11.4 (i))
    ∧ (∀ m, (kumSplit D (n, m)) is the identity of the bi-coric splitting monoid)
    -- (c) M_MOD compatible, M_mod not compatible (Prop 3.10)
    ∧ (∀ m, kumMOD D (n, m) is compatible) ∧ ¬ (M_mod compatible)
-- ✅ partly (WP-iii, PR #86, `Kummer/ThetaLink.lean`, V^non): `thm311_iii_a` (= `kumConj_image`,
-- `fmuInduced_subset_kumConj`, `fmuInduced_not_full`), `fmod_unit_insulated` for (d); WP-iii2 (PR #90,
-- `Kummer/ThetaLink2.lean`): (b) at the F^{⊢×μ}-level (`envConj_image`, both sides full), theta classes /
-- theta monoids of `envDTheta` compatible in N (V^bad); collected in `thm311_iii_partial`; (c) open
-- WP-KAPPA (PR #94, `Kappa/*.lean`): the ∞κ-coric pseudo-monoids of D and the κ-Kummer rigidity
-- (IUT I Rem 3.1.7, Ex 5.1 (v)) for (d); (d) itself not stated
theorem thm311_iii (h : Phase1Hyp D) (a : ℤ × ℤ) :
    -- (a) horiz a induces the full poly-iso on the bi-coric D⊢-strips (Thm 1.5 (iii))
    -- (b) horiz a is compatible with the bi-coric F^{⊢×μ}-strips and their Kummer isos
    -- (c) multiradial mono-theta cyclotomic rigidity (IUT II Cor 1.10, III Thm 2.2) is compatible
    -- (d) κ-coric F_mod compatibility (IUT I Ex 5.1, III Prop 3.10)
    …
-- ✅ WP-30 (PR #89, `Thm311.lean`): `def Phase1Hyp`, `theorem thm311 (h : Phase1Hyp D) :
--   Thm311i D h ∧ Thm311ii D h ∧ Thm311iii D` (the parts above as currently formalised; NOT the full
--   statement; see `Plans/Phase1Status.md`)
```

The forms of (ii) and (iii) are deliberately written over the *constructed* objects. The `Prop` parts are
the claims of Thm 3.11 (ii), (iii) as listed in ROADMAP §1.2 and in the model (`LogLink/Thm311*.lean`:
`Thm311.upperSemi`, `Thm311LGP.splitCoric`, `globalCompat`, `modKernel`, `Thm311iii.a_full … d_fmod`). In the
final version, each `…` becomes the corresponding field of the model structure, rewritten for the genuine
objects. The model's conjuncts are a good checklist, because they were reviewed against the text in P20/MR0.

**Points of interpretation to verify against the text (verify).**
- (i)(c) uses the étale-like `∘D^⊚` (κ-coric `F_mod`) besides `Prc(n,∘D⊢_T)`. Is the input groupoid then
  pairs `(Prc(n,∘D⊢_T), n,∘D^⊚)`? If so, `Input` becomes `Procession … × DCircCat D` with the product
  groupoid (`DCircCat` is genuine, `Theater/Global.lean`), and the change is mechanical. **Owner: WP-C**,
  which must settle this question (and change `Input` in `Main.lean` if needed) before WP-RAW starts.

  **Settled by WP-C (2026-12-22, PR #47): `Input` stays `Prc(n,∘D⊢_T)`; no change to `Main.lean`.**
  - *The text* (IUT III pp. 153–155, read from the PDF): Thm 3.11 (i) says "`n,∘R^LGP` may be constructed
    via an algorithm in the procession of `D⊢`-prime-strips `Prc(n,∘D⊢_T)` that is functorial with
    respect to isomorphisms of processions". The data (c) are *written* as functions of the D-Hodge
    theater, `M̄^⊛_MOD(n,∘HT^{D-Θ±ellNF})_j ⊆ I^ℚ(S±_{j+1};n,∘D⊢_{V_ℚ})`, through Prop 3.10 (i).
  - *Why the procession is enough.*
    - The text: (c) is a datum of the algorithm on `Prc(n,∘D⊢_T)`, and Thm 3.11 (i) places the whole
      algorithm "in the procession of `D⊢`-prime-strips `Prc(n,∘D⊢_T)`". That text suffices; it
      does not ask for `n,∘D^⊚` as a separate input. (The compatibilities `Mmod.proj_map` and
      `MMOD_eq_MMOD` of `Global/Mod.lean`, `Global/NumberField.lean` hold *by construction*, since the
      datum is the model's invariant set with trivial `N`-action. They are not evidence for the
      coricity of `F_mod` and are not used in this argument.)
    - The only dependence on `P` is the position of the field inside `∏_v I^ℚ(P_v)`. Read through
      identifications `P_v ≌ B(G_v)⁰` (the contracted product of WP-A1), it is defined up to
      `Aut(G_v)`. That indeterminacy is absorbed by (Ind2) (`Ism`), which is the sense in which
      Mochizuki's algorithm runs "in `Prc`".
  - *If a reviewer still wants `n,∘D^⊚` in the input:* `DCircCat D` is now a groupoid
    (`Global/DCirc.lean`), so `Input := Procession … × DCircCat D` with Mathlib's `groupoidProd`, and
    `coricProc n := (⟨…⟩, DCircCat.ofThetaData D)`. This is a 5-line change to `Main.lean`.
- Is the coric region of (a) at `V^arc` the closed unit ball / disc of radius π (`Thm311LGP.arcUpperSemi`,
  `arcSurj`)?

---

## 2. (b) Every object in the statement: what exists, what must be built

| Object | Paper | Genuine def now? | Cheapest honest construction |
|---|---|---|---|
| `D⊢`-prime-strip, isos | IUT I Def 4.1, §0 | ✅ `PrimeStrip.DVdashStrip` (`Full.lean:58`), `IsoClass` (`RlfClass.lean:92`); groupoid ✅ `Main.lean` (new) | done. **Caveat H5 (partly lifted, WP-ARC):** the archimedean `D_v` of `D`-/`F`-strips is `E_{Λ_v}` (`lamV D v`, the lattice of `E_v` under `LatticeUniformization`), no longer one fixed `E_{Λ₀}`; its comparison with the orbispace of `E_v` is not formalised. `D⊢`-strips only see `TM^⊢`-objects |
| tautological `∘D⊢` | IUT I Ex 3.2–3.4 | ✅ `DVdashStrip.ofThetaData` | done |
| processions, groupoid | IUT I Def 4.10 | ✅ `Spec.lean` `Procession`, `Procession.groupoid` | done |
| `Prc(n,∘D⊢_T)` | IUT I Prop 6.9 (ii) | ✅ `Main.lean` `coricProc` (constant procession of `∘D⊢`) | done. WP-H2c part 2: `HT.vdashProc` (`Theater/HTProc.lean`) is isomorphic to it (`HT.nonempty_vdashProc_hom`, holds by construction: all `D⊢`-strips are isomorphic); the `|T|`-capsule (needs the `Θ^±`-bridge) and functoriality are open |
| étale-picture symmetries | IUT II Cor 4.11, III Thm 3.11 (i) | ✅ `Main.lean` `etalePicture` (full poly-iso) | done |
| `Ism(G_v)`, (Ind2) | III Prop 1.2 (vi), (vii) | ✅ `PrimeStrip.IsmV` (`Kummer.lean:122`), `Main.lean` `Ind2` | done |
| `O^{×μ}`, ×μ-Kummer structures | III Def 1.1, IUT I Def 5.2 | ✅ `Mu.lean` `OxMuBar`, `Kummer.lean` `KummerStr`, `FMuKStripNon` | done at `V^non`; `V^arc` `OxMuArc` exists |
| mono-analytic log-shell `I(D⊢_v)` as a functor of the `D⊢`-strip | III Prop 1.2 (ix), [AbsTopIII] Prop 5.8 | ❌. `Reconstruction/Local` computes `I` from a *group* `G ≅ G_{K_v}`; `logLink_prop12_ix` gives the volume `monoLogVol (Gv D v)` | **WP-A1**: `D⊢_v ≌ B(G_v)⁰` ↦ the outer-iso class of `G_v` (`Theater/OuterHom.lean`, `orbitEquivRecon_profinite`) ↦ `I(G_v)` with its `Ism(G_v)`-action, as a functor `DVdashStrip D ⥤ Type`. **WP-A2**: `V^arc`, from `TM^⊢` (the unit disc in `O^▷`) |
| tensor packets of log-shells, log-volumes | III Prop 3.2, 3.4, 3.9 | partly: `Concrete/LocalConstruct/{Packet,LogShell,Volume}` over *fields* (`componentVol`, `logShell`, `processionVol`) | **WP-A3**: packets over the capsules of a procession, from WP-A1 componentwise; the volume is transported from `Concrete` through the Kummer identification `I(G_v) ≅ 𝓘_{K_v}` (exists: `LogLink.logIterSet`, `iotaV`) |
| splitting monoids / theta values up to μ | III Prop 3.5 (ii)(c), II Cor 3.5–4.8 | partial: `ThetaLink/Gauss.lean` `gaussGen`, `splitMonoid` (concrete, in `K_v^n`) | **WP-B1**: the étale-like theta monoid from a genuine mono-theta environment of `Π_v` (needs WP-B0 env), **WP-B2**: Gaussian monoid functor of the procession, values `q^{j²}` *derived* (II Cor 3.5) |
| mono-theta environments `envD(Π_v)`, `envF` | II Prop 1.1–1.5, [EtTh] Cor 2.18 | ❌ computed from `D`: `MonoTheta/Env.lean` takes `T`, `Θ`, `η`, `aug` as parameters; PR #40 (open) adds `EtaleTheta/Env/Genuine.lean` `monoThetaEnvTemp`, transported from the model *by construction*, debt `TempThetaAutLift` | **WP-B0** (continues PR #40): `envD (Π_v)` from `Π^tp_Y[μ_N]` of the genuine `Piv D v` (`EtaleTheta/TemperedCovering.lean`, `ThetaTemperedClass.lean`); assume [EtTh] Cor 2.18 (i), 2.19 (i)–(iii) as Phase I names. **WP-B0c (PR #73):** `envDTheta hv h N = envD hv N (thetaClassV hv h N)`, the class computed from `D` (MR14's class, one chosen system, pulled back along `ι : Π_v → Π^tp_{E_q ∖ O}`), under `h : ThetaYddCompatV hv` (proved, WP-YDD); `hx13` proved. **WP-B0d (PR #92):** Cor 2.19 (iii) (class level, `ThetaAutLift`) at this class derived from `EtThThm16V` + `EtThProp24V` ([EtTh] Prop 2.4, published) + the `ThetaYCompatV` (proved, WP-YDD; `thetaAutLift_thetaClassV`); debt #13 shrunk to `EtThCor219Cyc` |
| `F_mod`, `M_MOD`, `M_mod`, global realified Frobenioids | III Ex 3.6, Prop 3.7, 3.10; IUT I Ex 5.1 | partial: `GlobalRealified`, `GlobalFrobenioid`, `Prime ≅ V` (`Frobenioid/Global*.lean`); κ-coric from [AbsTopIII] Thm 1.9: `Reconstruction/Thm19/RecFunctionField.lean`, `KappaCoric.lean` (with `hS`, `hDGC`) | **WP-C**: `M_MOD`/`M_mod` as functors of `n,∘D^⊚` (`DCircCat D`), via `recFunctionField` on `Π_{C_K}`; Prop 3.10 (ii) exists on fields (`LogLink/Global.lean` `nonInterference`) |
| Θ^{±ell}NF-Hodge theaters with bridges | IUT I §4–6 (Def 6.13) | partial: étale-like `D^⊚`, `φ^NF`, `φ^Θell`, `Aut_ε(C_K)`, labels from cusps (`Theater/*.lean`); `ThetaPmEllNFHT` has no bridges (shell #9) | **WP-H1** (D-HT): bundle `phiNFStarEps`, `phiEllCsp`, `labCuspCirc` into `DHT D` with D-strips; **WP-H2** (HT): F-strips plus Kummer (`FStrip.ofThetaData`, `kummerLift`) over WP-H1 |
| log-links of genuine F-strips | III Def 1.1, Prop 1.2 | ✅ at `V^non` (`Multiradial/LogLink/Local.lean` `logLink`, `LogLinkHom`), Prop 1.2 (ii)–(ix) proved at model level. `logLink P` is built over the `D`-strip of `P` plus chosen Kummer identifications, and `V^arc` is constructed (`logArcCompOf`, with `κ_log` from the chosen `T`); Prop 1.2 (ii)–(ix) remain model-level and independent of `P` | **WP-L**: make `logLink P` use the Kummer data of `P` (MR21 classes); `V^arc` with [AbsTopIII] Cor 2.7 assumed (`ArcLog` Phase I name) |
| F^{⊩▶×μ}-strips, Θ×μ_LGP-link | II Def 4.9, Cor 4.10; III Def 3.8 | ✅ (WP-T, PR #74) from `D`: `ThetaLink/PilotStrip.lean` (`thetaPilotData D C`, `qPilotData D`, scaled isos `FRlfBlackData.SIso`), `ThetaLink/Link.lean` `thetaLink D C := Set.univ` (data-free full poly-iso), pilots, Cor 4.10 (iv) at `V^non`. Strips depend on `D` only, not on an HT (passage `F^⊩ ↦ F^{⊩▶×μ}` not formalised); old shells (`Iut/ThetaLink/PrimeStrip.lean`, `Iut/ThetaLink/Link.lean`) deleted in WP-Λ (PR #81) | remaining: strips of an HT, `V^arc` (Prop 4.4), `Ψ_{F_LGP}` (III Prop 3.4) |
| log-theta-lattice `ht`, `vert`, `horiz` | III Def 1.4, Prop 1.3, Thm 1.5 | ✅ (WP-Λ, PR #81) `Multiradial/Lattice/`: `ht D a := HT.ofThetaData D` (copies), `vert D a :=` the full log-link (`fullLogLink`, all `HTLogLink`s, IUT III Prop 1.3 (i), built over WP-L's `logLink`), `horiz D a := thetaLink D 1` (WP-T; **from `D` by formula, not from the vertices**). Thm 1.5 (i) proved under `Phase1StripHyp` (from IUT I Cor 5.3 (ii)); (ii) restates WP-T; (iv) weak (functoriality of WP-A1's log-shells); non-commutativity field-level; (iii) vertical part, (v) not done. The model `LogLink/Lattice.lean` and shells #12/#13/#24 are deleted | **WP-Λ2 (PR #85)** `Lattice/BiCoric.lean`: Thm 1.5 (iii) at the level of the `V^non`-parts of `D⊢_△`. It has the vertical part (`vertVdash`, mono-analyticised `D_>`-classes), the horizontal part (`horizVdash`, **full**: `horizVdash_surjective`, from the proved lift `liftFmu` of `Aut(G_v)` to `O^{×μ}`), and the bi-coricity poly-isos `biCoric` (full, `biCoric_eq_univ`). The last clause of Thm 3.11 (i) is in `thm311_i`. Remaining: the `F^{⊢×μ}`-level of (iii) (`F⊢×μ_△(D⊢)`, Kummer isos, "strictly smaller"), `V^arc`, (iv) `F^{⊢×μ}` row, (v); strips of an HT for `horiz` (WP-T remainder) |
| Kummer isos lattice → output (`kumRegion`, `kumSplit`, `kumMOD`) | II Cor 4.6 (iii), 4.8; III Prop 3.5 (i), 3.10 (i) | partial: Cor 5.3 (ii) ✅ conditional (`kummer_isoClassToD_bijective`); `MvStr`, `kummerLift`. **WP-K (PR #83):** `Kummer/{Region,Split,Mod}.lean` for any vertex/column, scope in §4 WP-K | **WP-K**: compose `Ψ_cns(F) ≅ Ψ_cns(D)` (II Cor 4.6) from WP-B and the strip Kummer isos, with Kummer on log-shells from `LogLink/Prop12.lean` |
| raw output (a)–(c), `run`, `alg`, `reg` | III Thm 3.11 (i) | ✅ partly (WP-RAW, PR #78): `Main.lean` `raw`, `run`, `alg`, `reg`; components `Multiradial/Raw.lean` | (a) log-shells with the genuine (Ind2)-action and packet log-volumes at `V^non`; (b) WP-B2b's `Ψ^ss_gau`, **not** `Ψ^⊥_LGP`; (c) `M^⊛_MOD(∘D^⊚)`, independent of the input. Since WP-RAW2 (PR #84): integral structures `I(P_j)_p ⊆ I^ℚ(P_j)_p` of the packets, procession-normalised log-volumes, positions of (c) in the packets (all `V^non`). Since WP-RAW3 (PR #93): `Ism` acts on the packets and fixes `I(P_j)_p` and all log-volumes; (b') positions of the field-side `Ψ⊥ = μ_{2l}·(q_v^{j²})^ℕ` at `V^bad` in the packets. Missing: the vertically coric `Ψ^⊥_LGP` (Kummer theory of `Π_v`) and its multiplicative action (since WP-GAP7, #170, on the model summands, `Kummer.psiLGPAct`, not a component of `raw D`), arc log-volumes, `ℤ/2` on arc packets (§4 WP-RAW, WP-RAW2, WP-RAW3). The Frobenioids `F^⊛_MOD ≅ F^⊛_mod` of (c) and their degrees: WP-MOD (PR #95, `ModFrob/`), not part of `raw D` |
| `Region D`, volumes | IUT IV §1, III Prop 3.9 | ✅ `Wall/Rss.lean` `Region D`, `LocalTheory.vol`, `processionVol` | done (comparison with `thetaPilotOn`, shell #40, is MR30 proper) |

---

## 3. (c) Big theorems taken as named assumptions in Phase I

**Departure from ROADMAP §8.3; needs Christian's sign-off.** ROADMAP §8.3 proposes a *short, fixed* list of
Phase I assumptions (`RelIsomDGC`, possibly `WeilRH` and `GrothendieckExistence`), each with an exact
citation and a statement reviewed against the source text. The list of §3.1 below is considerably longer.
Christian's directive of 2026-12-21 ("fine if it still depends on some assumptions of big theorems")
arguably allows this, but the expansion must be signed off by Christian before work packages rely on it.
Rows marked **(verify)** do not yet meet the §8.3 rule (exact citation, statement checked against the
text); they must be checked against the source before the sign-off. The paper texts were not available
when this plan was written, so the (verify) marks are rows 3, 7, 8, 13, 14, 16, 17 (the citation number or
the exact statement is uncertain).

Criterion: the result is published, it is not one of the papers IUT I–IV, and it is stated about *genuine*
objects (Galois groups, tempered/étale π₁ of the genuine curves, genuine Frobenioids). The Lean shape gives
the existing `Prop` where there is one. "new" means the name is to be introduced, with a debts.txt line,
by the work package that first consumes it.

### 3.1 Classical / published (Phase I assumptions)

| # | Name (Lean) | Literature | Lean shape | Why classical |
|---|---|---|---|---|
| 1 | `hDGC`, `hDGCp` | [LocAn] = Mochizuki, *The local pro-p anabelian geometry of curves*, Invent. Math. 138 (1999), Thm A; isomorphism form [TopSurr] Thm 4.12 | `∀ k [NumberField k], RelIsomDGC.Exists k`; `LocAn.ForallMLF (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L` | the relative p-adic Grothendieck conjecture; proof via p-adic Hodge theory; pre-IUT |
| 2 | `hEl` | [AbsTopI] Thm 1.7 (iii) (J. Math. Sci. Univ. Tokyo 19, 2012) | `Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar)` | elasticity of `G_F` for number fields |
| 3 | `hAbs` (`CKStrictSemiAbs`, …) | [AbsTopIII] Cor 1.10 / [AbsTopI] semi-absoluteness **(verify)** | as in `Theater/*` | published anabelian |
| 4 | ~~`hS : BelyiCuspSpec …`~~ **not an assumption: derived from #1** | [AbsTopII] Cor 3.7 | `BelyiCuspSpec Ω (hypCurveE E) _`, *proved* in curves-jacobian (`belyiCusp_spec`) from `hDGC` | Belyi cuspidalisation; this is why it has no debts.txt line. Listed only because WP-H1 uses it |
| 5 | `DeltaCharacteristic`, `DeltaCharacteristicEt` | [AbsAnab] Lemma 1.3.8 (Mochizuki 2004) | `∀ α : Π_v ≃ₜ* Π_v, Δ_v.map α = Δ_v` | `Δ_X` characteristic in `Π_X` over p-adic fields |
| 6 | `IsQCyclotomic` | Weil RH for curves; [AbsTopI] Lemma 4.5 | weights | Weil 1948 |
| 7 | ~~`PivCountable`~~ (**WP-CTBL, PR #118: proved** from the new row `PivLevelCofinal`, `pivCountable_of_levelCofinal`; debts.txt line removed), ~~`PivLevelCofinal`~~ (**WP-PLC, PR #129: proved** from the four rows `PivEtaleCountable`, `PivRegularModel`, `PivResolveIndet`, `PivModelsCountable`, `pivLevelCofinal_of_classical`; debts.txt line removed; see §3.2 row WP-PLC), `PivEtaleCountable` (**not published in this form**; **WP-ETC, PR #132: proved** from the two new rows `PivAbsGaloisTFG` (Jannsen–Wingberg, Invent. Math. 70 (1982), `p ≠ 2`; Diekert, J. reine angew. Math. 350 (1984), `p = 2`; NSW Thm 7.5.14 **(verify)**) and `SmoothCurvePi1TFG` ([SGA1] XIII Cor 2.12 + smooth compactification + tameness in char 0; not verbatim), `pivEtaleCountable_of_published`; **WP-PMC: no longer a conjunct of `Phase1StripHyp`**, replaced there by `PivAbsGaloisTFG`, `SmoothCurvePi1TFG`; debts.txt line deleted; see §3.2 rows WP-ETC, WP-PMC), ~~`PivModelsCountable`~~ (**not published in this form**; **WP-PMC2: removed**, no longer used: `PivLevelCofinal` is proved without counting models, from the two new rows `ElimIndetBlowUp` ([Stacks, Tag 0C5H], Lemma 54.4.3, verbatim; "agree" read as equality on `b⁻¹(U)`, as in the proof via Tag 0C4V) and `PointBlowUpModel` (blow-ups of `ModelCode` schemes at closed points are `ModelCode` schemes; assembled from [Stacks, Tags 01OG, 0806, 0C4P, 087S, 01W8] and Lemma 31.33.13, not verbatim), both independent of `D`, `v`; debts.txt line deleted; see §3.2 row WP-PMC2), `PivRegularModel` (Lipman 1978; Liu Thm 8.3.44, Prop 10.1.8, Thm 8.3.16; Zariski connectedness; **since WP-PMC2 with `dim = 2`**, Liu Def 8.3.1), `PivResolveIndet` (Liu Cor 4.1.17, Thm 9.2.7, Thm 8.1.19) — Liu/Lang numbering **(verify)**, `PivGalSurj`, `GalFibreSurj`, `TempRecon` | André, *On a geometric description of Gal(Q̄_p/Q_p)…* (Duke 2003) §4; [SemiAnbd] Def 3.1 (i), Rem 3.1.1, Ex 3.10 (`references/semianbd.txt` l.1558–1581, l.2075–2185) for the countability of André's group (the former citation "[SemiAnbd] Prop 3.2" was wrong: that is the Grothendieck conjecture for temperoids) **(verify)** | as in `PrimeStrip/PivTemp.lean`, `PivBadH3.lean`, `PivLevelCofinal.lean` | tempered Galois theory basics. (`PivRatPoint` moved to §3.2 and proved there) **WP-GFS (PR #126): `GalFibreSurj`/`PivGalSurj` NOT proved. WP-GFS2 (PR #128): FALSE as formalised** (`GalFibreSurj` proved false given a topological double cover and `TateLevelGal`; `PivGalSurj D v`, hence `Phase1StripHyp D`, proved false given the two named inputs `TateLevelGalV`, `FourGonCoverV`; §3.2 row WP-GFS2). Previously: tfg's `galClassO` only asks `j` to be scheme-theoretically dominant, so `galO` can contain objects presenting disconnected tempered coverings (sketch: `j_H = [2] ∘ (U ⊆ E)` on a Tate curve; `PrimeStrip/GalFibreSurjEquiv.lean`, §3.2 row WP-GFS). André treats connected coverings only, so no verbatim published source. **WP-GALOI (PR #130): repaired.** `PivGalSurj D v` is now `GalFibreSurjOI` (new debts.txt row) for tfg's class `galOI` of orbifold Galois objects with an **open-immersion** model map (tfg PR #4, `Andre/OrbGaloisOI.lean`; (gal), (dom), (rig) proved unconditionally, `galoisLimitData_galOI`); the refuted `galO` form is kept as `PivGalSurjO` (no consumer); WP-GFS2's counterexample is not in `galOI` (`not_galOI_coverTateObj`, proved). `GalFibreSurjOI`/`PivGalSurj`: **not proved, no refutation known**, expected true ([André] Ch. III, connected coverings; not checked line by line; tfg's category not compared with André's; not a verbatim published statement). `LevelCofinal` (proved from the four WP-PLC rows) now only concerns `galOI`. §3.2 row WP-GALOI. **WP-GFSOI (PR #139): `GalFibreSurjOI`/`PivGalSurj` PROVED from the new row `ModelFibreTransOI`/`PivModelFibreTrans`** (transitivity of model automorphisms on the connected components of the fibres of special fibre maps; a statement about models only; expected true; not a verbatim published statement; Zariski connectedness EGA III₁ 4.3.1 / Hartshorne III 11.4 **(verify)**); `PivModelFibreTrans` replaces `PivGalSurj` in `Phase1StripHyp`; §3.2 row WP-GFSOI. **WP-MFT (PR #142): `PivModelFibreTrans` PROVED from the two new named statements `SteinGaloisFibreTrans` (Stein factorisation + Zariski connectedness [EGA III₁] (4.3.1), (4.3.3) + transitivity on primes over invariants, for proper maps onto normal schemes) and `SemistableNormal`, both not verbatim published; they replace it in `Phase1StripHyp`; §3.2 row WP-MFT**; **WP-SSN: `SemistableNormal` PROVED** (`semistableNormal`) and removed from `Phase1StripHyp`; §3.2 row WP-SSN; **WP-SGF (PR #148): `SteinGaloisFibreTrans` PROVED** (`steinGaloisFibreTrans_of_stein`) from the named **published** statement `SteinFactorisationAffine` ([Stacks, Tag 03H0] over an affine base) and Mathlib's Bourbaki transitivity; `SteinFactorisationAffine` replaces it in `Phase1StripHyp`; §3.2 row WP-SGF |
| 8 | `TempSlimPiX` (gives `TempSlim Π^tp_Y`, the hypothesis of the [EtTh] Prop 2.11 consumers; `PiYFIOpen`/`FISlim` deleted, §3.2), `TempAutExtends` | `TempSlimPiX`: [SemiAnbd] Example 3.10, last sentence ("both Δ and Π are temp-slim"), checked against `references/semianbd.txt`; it is the input of [EtTh] Prop 2.11 (stated for open subgroups of tempered groups; the proof cites [Mzk14] Ex. 3.10), checked against `references/etth.txt`. `TempAutExtends`: since WP-TAE (PR #172) proved from `TempFinIndexOpen` ([AbsTopI] §4, `references/abstop1.txt` l.3228–3241, "the profinite completion of `π₁^{tp}(X)` […] is naturally isomorphic to […] `π₁(X)`"; model caveat) + `PivCountable`, `PivGalSurj` (§3.2 row WP-TAE) | as in debts.txt | tempered anabelian geometry, pre-IUT. Since P-PiYFIOpen (2026-12-23) the consumers use the open-subgroup form of [EtTh] Prop 2.11 with isomorphisms of topological groups and take `TempSlim PY`; for `Π^tp_Y` this is `tempSlim_piY_of_tempSlimPiX` (`EtaleTheta/TempSlimPiX.lean`). The unpublished finite-index form `FISlim` and `PiYFIOpen` are deleted. (`LevelsDominated` moved to §3.2: no citation; now proved, `levelsDominated_tate`) |
| 9 | `PreservesBase`, `PreservesFrobeniusStructure` | [FrdI] Thm 3.4 (Mochizuki, Publ. RIMS 2008) | `Frobenioid/Theoreticity.lean` | category-theoreticity of Frobenioids |
| 10 | `hKummer` | [EtTh] Prop 5.2 (iii) | as in debts.txt | tempered Frobenioids of [EtTh]. (`CuspDecompFix`, `ActCompat` moved to §3.2: modelling inputs; `ActCompat` is discharged, `CuspDecompFix` reduced, see §3.2) |
| 11 | ~~`CanLift27ArithNonCM`~~ (pi1; over every field of char 0; no longer used, WP-HJ) → `CanLift27ArithNonCMAlgClosed` (`Iut/Anabelian/CanLiftArithClosed.lean`; over algebraically closed fields; identification of the [Take2] classes with `excJNonCM` from Sijsling Table 4 **(verify)**) | [CanLift] Prop 2.7 (Mochizuki 2003), `references/canlift.txt` l.572–577 | named statement | cores of elliptic orbicurves; the passage to the non-closed `K` is proved (WP-HJ, `CoreAscent.isCoreOf_hemi_baseChange`) |
| 12 | `AbsTopIIICor110h` (**new**, replaces the FieldLift family, §5) | [AbsTopIII] Thm 1.9 (e) + Cor 1.10 (h) (J. Math. Sci. Univ. Tokyo 22, 2015) | `FieldLiftEtAlg D v` (existing def, `PrimeStrip/FieldLiftNF.lean:234`), stated for each `v ∈ V^non` | mono-anabelian reconstruction of `\bar{ℚ}` from `π₁(X_v)`; pre-IUT |
| 13 | `EtThCor219Cyc` (**introduced** WP-B0a as part of `EtThCor219`, **consolidated** WP-B0b, **shrunk** WP-B0d: `EtThCor219` deleted, `MonoTheta/GenuineRigidity.lean`) | [EtTh] Cor 2.19 (i) (text checked 2026-12-22: [EtTh] pp. 54–60; Cor 2.19 (ii) needs the system of classes over `N`, not stated yet) | `EtThCor219Cyc hv N x`: cyclotomic rigidity of `envD hv N x` with the [EtTh] inputs `thetaLV` (`Π|_{(l·Δ_Θ)}`, the preimage of `l·Δ_Θ`; the earlier preimage of `Δ_Θ` made the debt false), `thetaKV` (computed through the once-punctured `X_v`, WP-B0b). Per class `x`, intended for the theta class mod `N`. **Since WP-B0d** the former second conjunct (class-level constant multiple rigidity `ThetaAutLift`, Cor 2.19 (iii), which contains Cor 2.18 (i) and `DeltaCharacteristic`) is **not a debt**: the generic consequences take it as a hypothesis `hA` on the class (`etThCor218i_of_thetaAutLift`, true by construction, a projection; `etThCor218_of_thetaAutLift(_of_tempSlimPiX)`; `exists_iso_envD`), and at the theta class it is **derived** from #14 `EtThThm16` (`thetaAutLift_thetaClassV`, `MonoTheta/ThetaClassVAutLift.lean`; see row 14). **WP-CYC (PR #102, `MonoTheta/GenuineCyc.lean`, `EtaleTheta/Env/ThetaCoverGen.lean`):** at the theta class `EtThCor219Cyc` is **reduced** (`etThCor219Cyc_thetaClassV_of`; not proved; this is the state of WP-CYC, see the WP-CYC3 status in §4 for the current hypotheses) to `ThetaYddCompatV` (§3.2, proved by WP-YDD), `TempSlimPiX` (#8), `TempAugSurjV` (#24), `TempChiGeomV` (#25) and `ThetaCommGenV` (§3.2, flagged, possibly false as formalised). Of the three remaining hypotheses of `etThCor219Cyc_thetaClassV`: `hG` (`G_{K_v}` center-free) is **proved** (`gkv_center_free`, from curves-jacobian's `isSlim_galoisGroup_padic`, [AbsTopI] Thm 1.7 (ii)); `hsurj` follows from #24 + #25 (`hsurj_of`, elementary); `hLgen` follows from `ThetaCommGenV` (`hLgen_of`; the generic `closure_comm_sup_eq_of_coverCommGen` is group theory only). Not found false. | group-theoretic theta environments, pre-IUT |
| 14 | `EtThThm16` (**introduced**, WP-B1, `EtaleTheta/Env/EtThThm16.lean`) | [EtTh] Thm 1.6 (i)–(iii), Publ. RIMS 45 (2009) pp. 22–23 (adapted **(verify)** form; text checked 2026-12-23; its proof uses [Mzk14] = [SemiAnbd] Thm 6.5 (iii), 6.8 (ii), 6.12, Cor 6.11 and [AbsAnab] Lemma 1.3.8) | `EtThThm16 η hC1 n`: MR14's class `thetaClassTemp η hC1 n` on `Π^tp_Ÿ ⊆ Π^tp_X` satisfies the class-level rigidity `ThetaAutLift` (weaker than Thm 1.6 (iii): constants `K^×` instead of `O^×_K̈`, which is `O^×` as `K̈ = K(q^{1/2}) = K` because `s² = q` in MR14, the `ℤ`-conjugate as an admissible shift, the cyclotome automorphism only asserted to exist). It also asserts two things beyond the statement: **`Π^tp_Y` is preserved** (beyond 1.6(i); from its proof or Cor 2.18(i)) and **`u` is compatible with the cyclotomic character** (from 1.6(ii) / [AbsAnab] Lemma 1.3.8). **(verify)** Thm 1.6 is for `K` finite over `ℚ_p`, so the debt is possibly false for MR14's more general `k`. It is expected false for an arbitrary system `η`. Consumer: `tempThetaAutLift_of_etThThm16` (`TempThetaAutLift` ⇐ `EtThThm16` + `TempSlim Π^tp_Y`; with the published `TempSlimPiX` in its place: `tempThetaAutLift_of_etThThm16_of_tempSlimPiX`). **No overlap with #13 any more (WP-B0d):** the class-level form of [EtTh] Cor 2.19 (iii) on `Π_v = Π^tp_X̲` for `thetaClassV` is derived from `EtThThm16` at the data of `v` (`EtThThm16V`, same statement; `K_v` finite over `ℚ_p`, inside the claimed scope; for the chosen theta system `thetaSysEta`) + the **published** [EtTh] Prop 2.4 for the cover `X̲_v → X_v` (new line `EtThProp24`/`EtThProp24V`: every automorphism of `Π^tp_X̲` extends to `Π^tp_X`; [EtTh]'s hypotheses not checked in Lean) + `ThetaYCompatV` (proved by WP-YDD, `thetaYCompatV`; no published source needed) (`ι⁻¹(Π^tp_Y) = Π^tp_Y̲`, `ι⁻¹(Π^tp_Ÿ) = Π^tp_Ÿ̲`; implies `ThetaYddCompatV`; §3.2): `thetaAutLift_thetaClassV`. The deduction is proved (`Env/ThetaAutLiftPull.lean`: pull-back of `ThetaAutLift` along `ι`; `EtaleTheta/ThetaClassPullAutLift.lean`: `G_{K_v}`, `μ_N`, Kummer cocycles along `omegaEquiv`). Prop 2.6 (dotted curves) is not needed | pre-IUT |
| 15 | `AbsTopIIICor27` (**new**, WP-A2/WP-L) | [AbsTopIII] Cor 2.7 (Aut-holomorphic linear structure) | on `EllSp` (`PrimeStrip/Arc.lean`), MR10 | pre-IUT |
| 16 | `AbsTopIIIProp58` (**new** only if WP-A1 does not prove it) | [AbsTopIII] Prop 5.8, Cor 5.10 **(verify)** | `I(G)` as a functor of `G` with `Ism(G)`-action | partly proved in `Reconstruction/Local` |
| 17 | `FrdIThm52iv` (**new** only if needed by WP-H2) | [FrdI] Thm 5.2 (iv) **(verify)** | isomorphisms of model Frobenioids from bases | pre-IUT |
| 18 | GEA / formal GAGA (**new** only if MR13 work is resumed) | EGA III 5.1.4 | in formal-schemes | classical; not needed for Phase I if 7, 8 are assumed |
| 19 | `CmodSemiAbsConj` (**new**, WP-H2c) | [AbsTopIII] §5 (`references/abstop3.txt` l.6320–6326: `Aut(X) ≅ Out(Π_X)` compatibly with `Out(G_F)`, by the functoriality of Thm 1.9; Rem 1.9.5 (i); [Mzk15] Thm 3.4) for `X = C_{F_mod}`, **plus an elementary step not stated verbatim in the papers**: the field of moduli of `C_F` is `F_mod = ℚ(j)` | `∀ α : π₁(C_{F_mod}) ≃ₜ* π₁(C_{F_mod})`, `Δ`-preserving, `∃ g ∈ Gal(F̄/F_mod)`, `p ∘ α = g p(−) g⁻¹` (`HodgeTheater/DStarCmodAut.lean`). Consumers since WP-H2c part 2: only `fStarFrob_autLift`, `cor53iLift_of_cmod`, `cor53i_of_cmod` (IUT I Cor 5.3 (i) for the model `F^⊛`); the bijectivity theorems for `NFGlobal` and `HT` no longer use it | absolute anabelian geometry over number fields, pre-IUT. The repository's proof of the `C_K` analogue (`ckSemiAbsConj`) needs `E_K[ℓ] ⊆ E(K)` and does not apply over `F_mod` (quadratic twists of `X_{F_mod}`) |
| 20 | `TempToEtInjV` (**introduced**, WP-H2d, `PrimeStrip/FaithfulTempFrob.lean`) | [SemiAnbd] = S. Mochizuki, *Semi-graphs of anabelioids*, Publ. RIMS 42 (2006), §6, `references/semianbd.txt` l.3436–3442: "It follows from the well-known residual finiteness of discrete free groups [cf., e.g., Corollary 1.7] that we have natural injections `Π^temp_{X_K} ↪ Π_{X_K}`, `Δ^temp_X ↪ Δ_X` [cf. the discussion of [André], §4.5]" | `Function.Injective (temperedToEtale …)` for `X̲_v`, `v ∈ V^bad` (tfg's comparison map `Π^tp → π₁^et`) | pre-IUT tempered Galois theory. **(verify)**: in [SemiAnbd] the target is the profinite completion of `Π^temp`; that it is `π₁^et` is André §4.5, not formalised. Consumer: `faithful_tempFrobVF` (faithfulness of the action of `Π_v` on the new tempered Frobenioid data) only |
| 21 | `LatticeUniformization` (**introduced**, WP-ARC, `PrimeStrip/ArcLattice.lean`) | J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Ch. VI, Thm 5.1 (Uniformization Theorem) (not in `references/`; statement number from the book, **(verify)** the edition) | `∀ a b : ℂ, a ^ 3 - 27 * b ^ 2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = a ∧ L.g₃ = b` (Mathlib's `g₂ = 60 G₄`, `g₃ = 140 G₆`) | classical complex analysis (surjectivity of `j`), pre-IUT; consumers: `lamV_g₂`, `lamV_g₃`, `lamV_equation` only (caveat H5) |
| 22 | `WeierstrassAnalyticIso` (**introduced**, WP-ARC2, `Theater/FCircLocArc.lean`) | J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Ch. VI, Prop 3.6 (b) (`ℂ/Λ → E(ℂ)`, `z ↦ [℘(z), ℘'(z), 1]`, is a complex analytic isomorphism) (not in `references/`; **(verify)** the statement number and edition) | for `W` with `Δ ≠ 0`, `g₂(Λ) = c₄/12`, `g₃(Λ) = c₆/216`: the Weierstrass map `weierT` (`℘` in the coordinates of `W`, Silverman III §1) is a homeomorphism `E_Λ ≃ AffPts W` and an isomorphism of Aut-holomorphic spaces from `Ell.ellStr Λ` to `ambStr` (local restrictions of holomorphic maps of `ℂ²`). The comparison of `ambStr` with the Riemann surface structure of a smooth plane curve (textbook) is folded in | classical complex analysis, pre-IUT; consumers: `fCircLocArc`, `fCircLocArcIso` (`F^⊚|_v ≅ F_v` at `V^arc`), `HT.psiNFArc` only; not used by `thm311`. That `weierT` lands on the curve is **proved** (`weierT_mem`) |
| 23 | ~~`AbsTopIIIThm19Rat`~~ (**introduced**, WP-IIID, `Kappa/Thm311iiid.lean`; **discharged by WP-SGA, PR #107**: proved as `Kappa.Genuine.absTopIIIThm19Rat`, no longer a conjunct of `Phase1Hyp`, debts.txt line removed; the text below is the WP-IIID description) | IUT I Ex 5.1 (i) (`references/iut1.txt` l.7445–7458: "an isomorph `π₁^{rat}(†D^⊛) (↠ π₁(†D^⊛))` of the absolute Galois group of the function field of `C_{F_mod}` [i.e., equipped with its natural surjection to `π₁(†D^⊛)` and well-defined up to inner automorphisms determined by elements of the kernel of this natural surjection]"), whose group-theoretic construction is attributed there to [AbsTopIII] Thm 1.9 (a), (d), (e) (`references/abstop3.txt` l.1965–2050); the surjection itself is classical (SGA 1, Exp. V, Prop. 8.2) | `∃ pr : GalMod D →* piCmod D, Continuous pr ∧ Surjective pr ∧ ∀ σ, piCmodPr D (pr σ) = coef σ` | pre-IUT, published. Only the existence of the surjection is assumed; the group-theoretic reconstruction from an abstract `π₁(†D^⊚)` is not (it is replaced by Phase I's `Mmod.allRelated`). The Prop does not single out the natural surjection; all consumers hold for every such `pr`. Expected provable inside the library from `GaloisPi1.pi1` (not done). Not flagged as possibly false |
| 24 | ~~`TempAugSurjV`~~ (**introduced**, WP-CYC; **discharged by WP-CYC2, PR #111**: proved from #7 `PivCountable` and `PivGalSurj` as `augTemp_surjective`, debts.txt line removed) | [SemiAnbd] §6, `references/semianbd.txt` l.3412–3425: `π₁^temp(X_K)` "fits into a natural exact sequence `1 → π₁^temp(X_{K̄}) → π₁^temp(X_K) → G_K → 1`" (citing [André] §4); also [EtTh] l.471–476 | `Function.Surjective (augTemp D v)`, now a theorem for tfg's model: at a base point `V'` over the rational point `pivRatPoint` the Galois elements of `V'` surject (tfg's `Kummer.piToGk_tempToPi_surjective`); the change of base point `Vv D v ≅ V'` (`nonempty_fibreIso_V`, from `PivCountable`, `PivGalSurj`) conjugates `augT`. That tfg's group is André's is not claimed | `hsurj` itself is now proved from `PivCountable`, `PivGalSurj` (`hsurj_of_piv`), without #25 |
| 25 | ~~`TempChiGeomV`~~ (**introduced**, WP-CYC, `MonoTheta/GenuineCyc.lean`; **no longer a debt since WP-CYC3, PR #116**: proved from #7 `PivCountable`, `PivGalSurj` and the narrower row 26 `TateLoopV` as `tempChiGeomV_of`, debts.txt line removed) | [EtTh] l.480–494 (the surjection `Π^tp_X ↠ ℤ` from the universal graph-covering of the dual graph of the split special fibre; special fibre of `Y` an infinite chain of `ℙ¹`'s). **Not a verbatim published statement**: the surjectivity on `Δ^tp` holds because the dual graph does not change over `K̄`; that surjection is for `Π_X`, not `Π_X̲`. **WP-ITR/WP-TRF: expected false** (`χ_v(Π_v) ⊆ ℓℤ` with `M` the graph line; premise `ThetaRootTempV` proved, remaining steps on paper) | `∃ δ, augTemp D v δ = 1 ∧ chiTemp hv δ = ofAdd 1` (tfg's `TateObject.character` of the Tate data of `v`) | WP-CYC3: the fibre automorphism moving the base point of the `ℤ`-torsor `X₀` is built by the change-of-base-point chain itself, started at a chosen point (`PrimeStrip.GaloisLimit.exists_fibreAut_app_eq`, proved, formal: transitivity of `Aut Φ` on the fibres of the Galois objects from (gal), (dom), (rig), surjective fibre maps and a dominating sequence; at `v` from tfg's `galoisLimitData_galOI` and the debts #7). Applied to a Galois object over `X₀` meeting `x₀` and `deck(1)·x₀` (row 26) it gives `α` with `χ_v(α) = 1` (`exists_chiTemp_eq_one`); `hsurj_of_piv` makes `α` geometric. **No consumer since WP-CYC3**: `hLgen` uses the normalised character `χ_v/n` instead (`thetaCommGenV_of_piv`, see the §4 status) |
| 26 | `TateLoopV` (**introduced**, WP-CYC3, `PrimeStrip/PivTateLoop.lean`) **WP-ITR/WP-TRF: expected false** (with `M` the graph line, `χ_v(Π_v) ⊆ ℓℤ`; premise `ThetaRootTempV` proved, rest on paper, see §3.2 row `CoverEtale`/`ThetaRootField`) | tempered Galois theory (`Π^tp` transitive on the fibres of connected objects; [André] Ch. III, not checked line by line) and [EtTh] l.480–494; **not a verbatim published statement** | some orbifold Galois object `G` (tfg's `galOI` since WP-GALOI; `galO` before) of `X̲_v` with `f : G ⟶ X₀` (tfg's Tate object of `tateDataV hv`) has, at the base point `Vv D v`, fibre points `g, g'` with `f(g) = x₀` (`TateObject.basePoint`) and `f(g') = deck(1)·x₀` | geometry of the Tate curve, pre-IUT. Given #7 **equivalent** to `∃ α, χ_v(α) = 1` (`exists_chiTemp_eq_one`; converse `tateLoopV_of_chiTemp_eq_one` from (dom) only), so not stronger than the surjectivity of `χ_v`. It is the case `d = 1` of the loop hypothesis of tfg's Theorem B (`TateObject.exists_character_eq_of_loopG`); tfg proves a loop only for **some** `d ≠ 1` (`exists_loop_of_harmonicTate`, `exists_character_ne_one`). Expected false (WP-ITR/WP-TRF, above: `ThetaRootTempV` is proved, the remaining steps are on paper). **No consumer**: at `v` tfg's Theorem B is proved (`exists_chiTemp_ne_one`, `χ_v ≠ 1`, no named hypothesis), which suffices for `hLgen` |
| 27 | `NikolovSegalLCSClosed` (**introduced**, WP-TCT, PR #120, `EtaleTheta/Env/ThetaCommTop.lean`) | N. Nikolov, D. Segal, *On finitely generated profinite groups, I*, Ann. of Math. (2) 165 (2007) 171–238, arXiv:math/0604399; abstract: "in every finitely generated profinite group, each term of the lower central series is closed" (checked against the arXiv abstract only; not in references/) | `∀ G` profinite (compact, T2, totally disconnected topological group) with a finite subset generating a dense subgroup, `∀ n, IsClosed (lowerCentralSeries G n)` | a published theorem about all f.g. profinite groups; used only for `γ_3(Δ_X) = [[Δ_X, Δ_X], Δ_X]` (`thetaKernel`), so that `Δ_X^Θ` is Hausdorff |
| 28 | ~~`DeltaXFinGenV`~~ (**introduced**, WP-TCT, `MonoTheta/ThetaCommTempV.lean`; **WP-DXF, PR #134: proved** from row `SmoothCurvePi1TFG` (WP-ETC), `deltaXFinGenV_of_published`, `MonoTheta/DeltaXFinGen.lean`; debts.txt line removed; see §3.2 row WP-DXF) | SGA 1, Exp. XIII, Cor. 2.12 (characteristic `0`: `Δ_X` of a once-punctured genus-1 curve is free profinite of rank 2); quoted from memory, not in references/ | `∃ s : Finset (deltaPi (DGXv D v)), Dense (closure s)` | classical; the former **model caveat** (continuous-kummer-theory's Galois model of `Δ_X` not compared with the étale `π₁`) is void since WP-DXF: the comparison used (pi1's `GaloisData.equivPi1Spec`, SGA 1 V.8.2 for `Spec R`) is proved, and the statement is proved for the model group itself |
| 29 | ~~`TempDenseV`~~ (**introduced**, WP-TCT, `MonoTheta/ThetaCommTempV.lean`; **WP-TDV, PR #135: no longer a debt**, proved from the new row 30 `TempEtaleDenseV` and #7 `PivCountable`, `PivGalSurj` (`tempDenseV_of_tempEtaleDenseV`, `MonoTheta/TempDenseKer.lean`), and also from `PivTempDense` and #7 (`tempDenseV_of_pivTempDense`); debts.txt line removed; see §3.2 row WP-TDV; the text below is the WP-TCT description) | [SemiAnbd] §6, `references/semianbd.txt` l.3440–3446 ("`Δ_X = (Δ^temp_X)^∧`", profinite completion; [André] §4) | `DenseRange (tempToDelta …)` at `X̲_v`, `Vv D v` | a group is dense in its profinite completion; **model caveat**: tfg's `temperedPi1`/`tempToPi` are not checked to be André's group and the completion map; **status**: expected true for tfg's model, not verified; possibly false as formalised; cf. `PivTempDense` (PR #121, merged; the arithmetic density at every base point, to be reconciled with this geometric version) **WP-VLINE (PR #124):** implies, with #7 `PivCountable`, `PivGalSurj`, the arithmetic density `PivTempDense` at every base point (WP-PSI4's named debt), which is therefore **no longer a debt** (`pivTempDense_of_tempDenseV`, `MonoTheta/TempDenseBasePoint.lean`: dense range on `Ker(aug)` plus `augTemp_surjective` gives dense range of `tempToPi` at `Vv`; conjugation by `transportPi η` moves it to any `V'` (`nonempty_fibreIso_V`); dense range is `TempDenseAt`). The converse is not proved (it needs a continuous section of `Π^tp ↠ G_{K_v}` near `1`) **WP-TDV (PR #135): the converse is proved** (`tempDenseV_of_pivTempDense`; no section needed: Galois elements of a base point over a rational point lift every element of an open subgroup `Fix(T)` of `G_{K_v}` with prescribed behaviour on a finite set) |
| 30 | ~~`TempEtaleDenseV`~~ (**introduced**, WP-TDV, PR #135, `MonoTheta/TempDenseKer.lean`; **WP-TED, PR #140: no longer a debt**, proved from transitivity of `Π_v` on the fibres of a dominating subclass of `galO` at `Vv D v` (`tempEtaleDenseV_of_trans`, no named debt), hence from #7 `PivCountable`, `PivGalSurj` (`tempEtaleDenseV_of_piv`, `MonoTheta/TempEtaleDense.lean`); debts.txt line removed; see §3.2 row WP-TED; the text below is the WP-TDV description) | [SemiAnbd] §6, `references/semianbd.txt` l.3436–3446 ("we shall write `Π_{X_K} = (Π^temp_{X_K})^∧`; `Δ_X = (Δ^temp_X)^∧`", `∧` the profinite completion; the natural injections into the étale groups are attributed to [André] §4.5); [André] §4 itself is not in `references/` (not checked) | `DenseRange (temperedToEtale O_v R A (Vv D v) _)` for the Galois data `DGv D v` of `X̲_v` (tfg's comparison map `Π^tp → π₁ᵉᵗ`) | pre-IUT tempered Galois theory (a group is dense in its profinite completion). **Model caveat**: tfg's `temperedPi1`/`temperedToEtale` are not checked to be André's group and the completion map. **Status**: expected true for tfg's model, not verified; **possibly false as formalised**. Given #7 **equivalent** to the former row 29 `TempDenseV` (`tempDenseV_of_tempEtaleDenseV`, `tempEtaleDenseV_of_tempDenseV`) and to `PivTempDense`; it is about the comparison map only (no kernels, no `G_k`). In tfg's model it amounts to transitivity of `Π^tp` on the fibres of the tempered coverings `etaleToTemp Y` of connected finite étale `Y`; tfg builds elements of `Π^tp` only as Galois elements of a base point (`galoisToTempered`: a decomposition group, not dense in `Δ`) and by compatible families over Galois objects (König with finite sets; iut's `exists_fibreAut_app_eq` with surjective fibre maps), and neither reaches `etaleToTemp Y` (no Galois object over it with surjective fibre map is available: the covering of the special fibre may have empty fibres as formalised) |
| 31 | `NFGaloisVeryElastic` (**introduced**, WP-NV, PR #171, `NonVacuity/Phase1Hyp.lean`) | [AbsTopI] Thm 1.7 (iii), `references/abstop1.txt` l.714: "If k is an NF, then Gk is very elastic and slim." (first half) | `∀ k Ω [NumberField k] [IsAlgClosure k Ω], IsVeryElastic (Ω ≃ₐ[k] Ω)` | the `D`-independent form of row 2 `hEl`, which is its instance at `F_mod`, `F̄` (by definition); hypothesis of `exists_phase1Hyp` only |
| 32 | `CompletionAbsGaloisTFG` (**introduced**, WP-NV) | Jannsen–Wingberg, Invent. Math. 70 (1982) (`p ≠ 2`); Diekert, J. reine angew. Math. 350 (1984) (`p = 2`) (numbering not checked) | `∀ K [NumberField K] (w : FinitePlace K), AbsGaloisTFG (completionAt K w)` | the `D`-independent form of `PivAbsGaloisTFG` (its instance, by definition); hypothesis of `exists_phase1Hyp` only |
| 33 | `ModelAbsAnab138` (**introduced**, WP-NV) | [AbsAnab] Lemma 1.3.8, `references/absanab.txt` l.942–943, with `X₁ = X₂` | for every model curve `X = (E, ℓ, M, false)` (`0 < ℓ`, `M ⊆ E[ℓ]`) over every `completionAt K w`, every automorphism of `π₁(X)` preserves `ker piConstX` | the `D`-independent form of `DeltaCharacteristicEt` (row 5); published modulo the identification of the genuine `π₁` with `π₁ᵉᵗ` (not formalised) |
| 34 | `ModelTempAutExtends` (**introduced**, WP-NV) | not verbatim: "it is immediate" in the proof of [SemiAnbd] Thm 6.6 (`references/semianbd.txt` l.3634–3636), given that `π₁` is the profinite completion of `π₁^{tp}` ([André] Ch. III) | `TempAutExtends X` for all `X` as in row 33 with split multiplicative reduction (`Nonempty (TateStructure X.E)`, so `j(E)` non-integral at `w`) | the `D`-independent form of row 8 `TempAutExtends` at `X̲_v` (`v ∈ V^bad`, Tate structure `D.localData.tateX`); **implied by `ModelTempProfCompletion` (WP-TAE; WP-NVW: that is now the input of `exists_phase1Hyp'`), a verbatim published statement ([AbsTopI] §4) believed true; possibly false as formalised only via the model caveat, not less likely than `ModelTempAutExtends` to be false**: tfg's tempered `π₁` is identified with André's (`Orbicurve.temperedEquivAndre`, `Anabelian/TemperedAndre.lean`), but it is not formalised that `tempToEtale` is the profinite-completion map, i.e. that `genuinePi1` is the profinite completion of the tempered group compatibly with `tempToEtale` |
| 35 | `ModelRegularModel`, `ModelResolveIndet` (**introduced**, WP-NV; restated WP-RMV) | as `PivRegularModel`, `PivResolveIndet` (row 7): Lipman, Lichtenbaum, Zariski; [Liu] Thm 9.2.7; since WP-RMV also [Stacks, Tags 0C2W, 0C5P, 02JU, 0C5H] (`Plans/NonVacuity.md` §7.3); assembled, **not verbatim** | since WP-RMV `RegularModelExistsH`, `ResolveIndeterminacyH` (H-projective `O`-schemes, no `ModelCode`) over `O_{K_w}` for the ring of `galoisData X.E X.level X.M false`, all `X` as in row 33 | the `D`-independent forms of `PivRegularModel`, `PivResolveIndet` (their instances composed with the **proved** equivalences `regularModelExists_iff`, `resolveIndeterminacy_iff`); `ModelCode` bridged (proved); the identification of good models with regular proper models of `C_B` is not formalised |

Each of these appears in Lean as a `def … : Prop` about genuine objects, and `Phase1Hyp D` is their
conjunction. `Phase1Hyp` is a debt alias, so it gets its own debts.txt line, as `Phase1StripHyp` does now.

### 3.2 IUT-specific claims (flagged; must be **proved**, not assumed)

These are statements of IUT I–III themselves, or definitional deviations from them. They may appear only
transiently.

| Name | Paper | Status / plan |
|---|---|---|
| `Cor53iv` | IUT I Cor 5.3 (iv) at `V^bad` | **WP-H2d (2026-12-24): the genuine slot `tempSlotV` now uses a faithful model `tempFrobVF`** (`PrimeStrip/FaithfulTempFrob.lean`). History: WP-H2a (PR #52) filled the slot with `tempFrobV = radDataL …` and reduced Cor 5.3 (iv) to `AutRigid`, `TempAutLift`. P-Cor53iv (PR #67) showed that this is FALSE for `tempFrobV`, given a trivial centre of `Π_v`: `Π_v` acts on the `K_v`-rational functions on `𝔾_m^an` and on `ℤ ⊕ Cusps` only through `Deck ⋊ Gal`, where translation by `s_v` is central. That refutation is kept for the old model as `not_cor53iv_tempSlotDeck(_of_center)` (`Theater/HT.lean`, slot `tempSlotDeck`). **New model** `tempFrobVF hv`: the field `M_v = Ω^{⟨⟨S⟩⟩}` of the Galois presentation of `X̲_v`, i.e. the function field of all finite étale coverings over their fields of constants. `Π_v` acts through `Π_v ≃ Π^tp → π₁^et ≅ H ⧸ ⟨⟨S⟩⟩` (tfg `temperedToEtale`, pi1 `equivPi1`). `B` = the fixed log-meromorphic units, `Φ` = `ℚ`-divisors on the cusp places, orders normalised by `ord(1/x) = 1` (generic: `Frobenioid/Tempered/{FieldFrob,PoleOrder,GaloisFieldPrimes}.lean`). It depends on `D` only through `X̲_v`, its Galois presentation `DGv`, `Vv` and `pivEquivTemp`. **Deviations from [EtTh] Def 3.3 (iii):** no special-fibre components among the primes; only algebraic functions of the finite coverings (no theta function on `Y`). **Proved:** (1) `faithful_tempFrobVF`: `Π_v` acts faithfully on `M_v`, given the new §3.1 input #20 `TempToEtInjV`; `Π_U ↪ Aut(M_v)` is proved by infinite Galois theory (`piAct_injective`). (2) The Kummer step of the injectivity, generic (`FieldPrimes.eq_self_of_kummer`, `Frobenioid/Tempered/FieldKummer.lean`): a natural, divisor-preserving automorphism of `B` is the identity, given `ons`, `roots`, `geom`, `nodiv`; with the formal bridge `modelFrob_autRigid_of_fixesDiv` (`PrimeStrip/ModelAutKummer.lean`) this gives `AutRigid` from the divisor part. The cyclotomic rigidity used there comes from geometric Kummer coverings, not from the theta function: IUT I does the steps in the other order. (3) `ons` (`ons_piv`) and `roots` (`kummerRootsV`, `GaloisKummerRoots.lean`: the Kummer coverings ramified only at the cusps lie in `M_v`) at `Π_v`. **Remaining inputs, not proved:** `CuspDivFixed` (the divisor part, IUT-internal, **possibly false** for this model), `KummerGeomV`, `ConstNoDivV` (classical, no published statement in this form; expected true; `ConstNoDivV` needs open images of open subgroups in `G_{K_v}`, cf. `PiToGQuotient`), and `TempAutLift`. Reduction: `autRigid_tempFrobVF`, `cor53iv_tempSlotV_of_kummer`. Consequence: `HT.isoToD_bijective(_phase1)`, `HT.nonempty_iso` are no longer known to be vacuous for `tempSlotV`; they remain conditional on Cor 5.3 (iv). Not a §3.1 row: a statement of IUT I |
| `CuspDivFixed`, `KummerGeomV`, `ConstNoDivV` (WP-H2d) | `CuspDivFixed`: the divisor part of IUT I Cor 5.3 (iv) for `tempFrobVF` (IUT-internal). The other two are classical Kummer theory | `PrimeStrip/FaithfulTempFrob.lean`, inputs of `autRigid_tempFrobVF` / `cor53iv_tempSlotV_of_kummer` / `HT.isoToD_bijective_phase1`. **Not proved.** `CuspDivFixed`: every automorphism of `tempFrobVF` over the identity of `D_v` fixes the `ℚ`-divisors on the cusps; **possibly false** for this model (not analysed: an automorphism might permute or rescale cusp places compatibly with some automorphism of `B`). `KummerGeomV`: every root of unity of `M_v` is `τ(y)/y` with `τ ∈ Π_v` trivial on the constants of the level of `y` (needs a non-power unit on a covering and the density of `Π_v` in `π₁^et`). `ConstNoDivV`: `⋂_N (L^×)^N = 1` for the constants `L` of a level (needs open images of open subgroups of `Π_v` in `G_{K_v}`). No published statement in these forms; the last two are expected true |
| ~~`Cor53i`~~ **proved** | IUT I Cor 5.3 (i) for the models `F^⊚`, `F^⊛` | introduced in WP-H2b (`Theater/NFBridge.lean`) as the hypothesis of `NFGlobal.Iso.toD_bijective` (`AutRigid`, `AutLift` of `fCircFrob D`, `fStarFrob D`). WP-H2c (PR #58): **proved** (`cor53i_of_cmod`). `AutRigid`: no named hypotheses (`fStarFrob_autRigid`, `fCircFrob_autRigid`). `AutLift`: from the §3.1 inputs `hEl`, `hS`, `hDGC`, `hj` and #19 `CmodSemiAbsConj` (`fCircFrob_autLift`, `fStarFrob_autLift`). No longer a debt |
| cyclotomic rigidity of the global data (c) (uniqueness of `μ^Θ_Ẑ(π₁(†D^⊚)) ≅ μ_Ẑ(†M^⊛)`) | IUT I Ex 5.1 (v) ("`Q_{>0} ∩ Ẑ^× = {1}`", the paper's for `∞κ`; adapted here to `K^×` with one valuation; for `F^×` the paper cites [AbsTopIII] Thm 1.9 (d)) | **uniqueness proved, generically (WP-C4, PR #68, `Global/CycloRigid.lean`)**: `eq_of_map_kummerQ_mem`, `rigidIso_unique` (any cyclotome `Λ`), `legs_unique`, `compatibleLegs_conj`. Hypotheses: characteristic `0`, `pr : Q → Gal(Ω/K)` with open image, a valuation with a uniformiser; no named input. **WP-C5 (PR #79):** variant with `w(f) ≥ 1` (`eq_of_map_kummerQ_mem_of_pos`: `χ = id`, `w(g) = w(f)`); restriction to an open subgroup (`eq_of_map_resQ_kummerQ`) and Kummer classes of a field `L` (`eq_of_map_kummerQ_ext`, generic; the instance at the fixed field of an open `H` is not done); **Phase I instance** at `Aut(π₁(C̲_K))`, `prStar` (`Global/CycloRigidStar.lean`): the Kummer-compatible legs over `conj σ_a` are exactly `{σ_a·}` (`compatibleLegsStar(_phase1)`, `compatibleLegsAllStar(_phase1)`), and `kumFmodStar_legMap(_phase1)` restates `kumFmodStar_transport` with the derived leg. All relative to the **model** cyclotome and Kummer classes, so this is not coricity in the paper's sense. **Existence** of the isomorphism for the group-theoretic cyclotome is [AbsTopIII] Thm 1.9 (b), (d) (published) and is *not* assumed (no consumer yet; the group-theoretic `μ^Θ_Ẑ(π₁(C̲_K))` is not constructed). Not used by the proof of `Cor53i` in WP-H2c (PR #58, `cor53i_of_cmod`), which proceeds through the models |
| ~~`DecompEmbExists`~~ **proved** (WP-H2f) | none: a compatibility of the repository's constructions | `Theater/DecompEmb.lean`, `decompEmbExists` (`Theater/FCircLoc.lean`): for every `v ∈ V^non` there is an embedding `ι : F̄ ↪ \bar{ℚ}_{p_v}` with `ι(decompGal(g) y) = piToG(g) ι(y)`. **Proved, no named hypotheses** (`exists_decompEmb`): every map in `decompGal D v` and `piToG D v` is followed on the fields of constants (`genuinePi1BaseChange`: `resGal` along `ιΩ`; `genuinePi1Cover`: inclusion of the `H`'s, transported along the equalities of curves; `piCKToCmod`: the ring isomorphism `ψ` of `PiCKConstCompat`; `piCmodPr`: `constFmodEquiv`; `piToG`: `kbarEquiv`); `ι = kbarEquiv ∘ ιΩ ∘ transport ∘ ψ⁻¹ ∘ constFmodEquiv⁻¹`. No longer a debt |
| `ψ^NF` (WP-H2f, WP-H2g) | IUT I Ex 5.4 (iv), (v), Def 5.5 (i) (d), Cor 5.6 (ii) | `Theater/NFBridgePsi.lean`, `Theater/NFBridgePsiIso.lean`, at `V^non` only. **Proved, no new debt:** for a suitable `δ` (`E = twistE E' γ`, `χ(γ) = j`), `ψ^NF_j` is the full poly-isomorphism `‡F_j ⥲ F^⊚|δ` (`HT.psiNF_twist_eq_univ`), so it is nonempty. For label `1` this needs no hypotheses; for every `j` it uses the §3.1 inputs of `chi_surjective` (`HT.exists_psiNF_nonempty`). Isomorphisms of `HT`s are compatible with `ψ^NF` (`HT.Iso.psiNF_bijOn`, from `compat_NF`). "Lies over" is an inclusion, so it constrains only `δ`: for every `δ`, `ψ^NF_j` is empty or everything (`HT.psiNF_eq_empty_or_univ`). Not done: equality of the induced poly-morphism with `φ^NF_j`, the claim that other `δ` give the empty set, `V^arc` (blocked by H5) |
| `PFixedLift`, `TauLift` | IUT I Ex 3.3 (iii), Ex 3.2 (vi)(f) | already *consequences* of `FieldLift…` (`pFixedLift_of_fieldLiftEt`, `tauLift_of_fieldLiftEt`); with #12 assumed they are theorems, **except `TauLift` at `V^bad`** (WP-S deviation): it is NOT a consequence of #12 (IUT I Ex 3.2 (vi)(f) is IUT-internal); it stays an input. **P-TauLiftBad (2026-12-24): reduced exactly to `FieldLiftFixesJ`; proved only when `ι(j(E_v)) ∈ ℚ_p`** (`PrimeStrip/TauLiftBad.lean`). Proved equivalences: (1) the `μ_{2l}`-orbit of `q̲_v` is the set of `G_v`-fixed `x` with `x^{2l} = q_v` (`mem_tauOrbit_bad_iff`); so, given `Π_v ↠ G_v`, `TauLift ↔ TateParamLift` (the lifts can be chosen to fix `q_v`; the direction `→` needs no hypothesis). (2) With `KummerRigid` (the lift is unique: [AbsTopIII] Prop 3.2 (iv), proved from `Π_v ↠ G_v`) and the existence of lifts, `TauLift ↔ TateParamFixed` (every lift fixes `q_v`). (3) With `FieldLift`, `TauLift ↔ FieldLiftFixesQ`: every continuous field automorphism `τ` of `\bar{ℚ}_p` compatible with some `σ ∈ Aut(Π_v)` fixes `ι(q_v)`. (4) `FieldLiftFixesQ ↔ FieldLiftFixesJ` (`τ` fixes `ι(j(E_v))`). This step uses `tateJ_map`, proved here (`j(E_q)` commutes with continuous ring maps), and `TateParameter.tateJ_injective`; it also uses that a compatible `τ` preserves `ι(K_v)`. Phase I forms: `tauLift_bad_iff_fieldLiftFixesQ_phase1` and `tauLift_bad_iff_fieldLiftFixesJ_phase1`, from rows #12, #8 `TempAutExtends`, #7 `PivCountable`, `PivGalSurj`. **Proved case:** `tauLift_bad_of_mem_padic_phase1` proves `TauLift` at such `v` from the same rows when `ι(j(E_v)) ∈ ℚ_p` (continuous `τ` fixes `ℚ_p`); `tauLift_bad_of_j_rat_phase1` is the case `j(E_F) ∈ ℚ`; `resInputs_of_bad_of_mem_padic` gives `ResInputs` without the input `TauLift`. This is a condition on `D` and it fails in general. The statement as formalised is not shown to be false or ill-posed, and it does not depend on the chosen root `q̲_v`. **What remains in general is `FieldLiftFixesJ`.** No §3.1 row as formalised gives it: #12 yields some field automorphism normalising `G_v`, with no information about the curve. Two routes are expected to prove it: (i) the absolute `p`-adic GC for `X̲_v` (Mochizuki, J. Math. Kyoto Univ. 47 (2007), Cor 2.12), with `TempAutExtends`: `σ` is then induced by a `τ`-semilinear automorphism of `X̲_v`, so `τ` fixes `j(E_v)`; (ii) IUT's route via [EtTh] Thm 1.6, Cor 2.8 (rows #13/#14). Neither is formalised for the genuine `Π_v`. Adding (i) as a §3.1 row needs two things: a Lean statement of semilinear automorphisms of `X̲_v` acting on `π₁`, and Christian's sign-off. `TauLift` is not a debt of its own (it is an IUT I claim). `TauLift` stays the hypothesis of `resInputs_of_bad` |
| `hEvalKummer` | restates IUT II Prop 1.4 (iii)-type data for an abstract `η` | remove when WP-B0 constructs the environment; then prove |
| `IsThetaRootModel` (record-model def) | IUT I Def 3.1 (e), (f) / [EtTh] Def 2.5 (i) (Publ. RIMS 45 (2009), `references/etth.txt` l.2027–2040) | **WP-ITR (2026-12-29, PR #136).** *What it is:* a **definition**, `IsTypeOneEllTors ℓ X ∧ X.M = S.graphLine ℓ` (`Anabelian/Local.lean`), required of `D` by the field `bad_theta_model` of `LocalThetaData`. It is not a hypothesis of `thm311`, but a defining condition of `D`, so it is in the statement closure. It has **no consumer**: no proof uses it, and the genuine `Π_v`, `χ_v`, theta class and environments use only `M ≤ E[ℓ]` (`hgp_Xv_le`, from `XKu_type`) and the Tate structure. *Why it is a record-model definition:* the graph quotient is that of `K_v^×/q^ℤ` (via the Tate structure), not [EtTh]'s quotient `Π^tp_X ↠ ℤ` of the tempered group. *What WP-ITR did:* (1) it **states** the first clause of Def 2.5 (i) on the genuine tempered groups as `CoordChange.ThetaRootTemp` (generic, `EtaleTheta/ThetaRootTemp.lean`) and `MonoTheta.ThetaRootTempV hv` (`MonoTheta/ThetaRootV.lean`): `Π^tp_Y ≤ ι(Π^tp_X̲_v)`, i.e. the quotient defining `X̲_v → X_v` factors through tfg's graph character. (2) It **proves the reduction** `thetaRootTemp_of` / `thetaRootTempV_of`: `CoverEtale(V)` + `ThetaRootField(V)` ⇒ `ThetaRootTemp(V)`. The proof uses MR14's **proved** `zM` at level `j = ℓ − 1`, the tempered Galois correspondence for MR14's levels (`mem_range_muL_iff_forall`), the lift along `tempPiXEquiv` (`tempToPi_tempPiXEquiv`, new) and the tempered Galois correspondence for the genuine cover (`mem_range_coverTempMap_of`, new). (3) The two inputs are **new debts, not proved, without a published source**: `CoverEtale(V)` (`R_X → R_X̲` is finite étale; expected true; **proved by WP-CEV, PR #137**, `coverEtale` / `coverEtaleV`, so `thetaRootTemp(V)_of_field` needs only `ThetaRootField(V)`) and `ThetaRootField(V)` (a statement about function fields: `σ` fixing the generic point and MR14's level `K(E_{q^{2ℓ}})` satisfies `σ(Q_ℓ) − Q_ℓ ∈ M`; expected true *because* `M` is the graph line and `E_v[ℓ] ⊆ E_v(K_v)`, i.e. because of the record-model condition, `isThetaRootModel_Xv`; possibly false as formalised). **WP-TRF (2026-12-30, PR #138):** `ThetaRootField(V)` is **proved** (`thetaRootField_of`, `thetaRootFieldV`; see the `CoverEtale` / `ThetaRootField` row), hence **`ThetaRootTempV` is proved** (`MonoTheta.thetaRootTempV`). So the record-model condition implies the genuine first clause of Def 2.5 (i) at every `v ∈ V^bad`. *What it uses:* of `X̲_v`, exactly `bad_theta_model` (`|E_v(K_v)[ℓ]| = ℓ²` and `M = μ_ℓ`; only `M ⊇ μ_ℓ` is needed) and `ℓ ≥ 5` (odd). *Can `IsThetaRootModel` now be derived or replaced?* **No (report):** it is a defining condition of the data `D`, not a consequence of anything. Replacing the field by the genuine condition would need (a) the converse `ThetaRootTempV ⇒ M = μ_ℓ` (not proved; on paper it follows since `Π^tp_Y` then acts on `Q_ℓ` through `M`) and (b) moving the field above the tempered groups in the import graph. *Not done:* the **second clause** of Def 2.5 (i) (splitting compatible with the `{±1}`-structure of [EtTh] Thm 1.10 (iii)) is not formalised, and `IsThetaRootModel` stays in the statement closure, because it is part of what `D` is. A genuine replacement of the field of `D` is impossible at its level of the import graph (`Cor312/ThetaData` lies below the tempered groups). (`ThetaRootTempV` is now proved, WP-TRF.) None of `ThetaRootTempV`, `CoverEtaleV`, `ThetaRootFieldV` is used by `thm311`. **Consequence (WP-B0b, 2026-12-23), unchanged:** with the record model, `Π_v` at `V^bad` is `Π^tp` of the curve of type `(1, ℤ/ℓℤ)`, not of `X̿_v` of type `(1, (ℤ/ℓℤ)^Θ)` (IUT I Def 3.1 (e)); see §4 WP-B0b |
| `CuspDecompFix` | modelling input (`Frobenioid/Tempered/EllTate.lean`, "T7c debt 'CuspSet = geometric cusps'", TODO(MR18)) | **not proved; reduced exactly, and shown false as stated for arbitrary places** (P-CuspDecompFix-ActCompat, `Frobenioid/Tempered/EllTateCusp.lean`). (a) For the Tate action `tateGalDeck σ hσ` (any `σ` fixing `s`, so also the genuine Galois part of `tateGalDeckK`): `CuspDecompFix ↔ ∀ i, cuspDecomp i ≤ ker tateDeck` (`cuspDecompFix_tateGalDeck_iff`, proved; independent of the cusps `α` and of `σ`), and `⇐ ∀ i, cuspDecomp i ≤ Π^tp_Ÿ` (`cuspDecompFix_tateGalDeck_of_le_piYddot`). (b) tfg's `CuspSet` takes *arbitrary* places `W i ≥ V`; for `W i = ⊤` the inertia is trivial, `cuspDecomp i = Π^tp_X`, and `CuspDecompFix` forces `χ = 1` (`character_eq_one_of_cuspDecompFix_top`, `not_cuspDecompFix_tateGalDeck_top`): **false as a statement about arbitrary `W`**. (c) What remains, for `W` over the origin of `E` only: `N_{Π^tp_X}(I^tp_W) ≤ Π^tp_Ÿ`. **No published statement in this form** (not in [EtTh]); expected from commensurable terminality of cuspidal inertia ([AbsAnab] Lemma 1.3.7, profinite geometric; [SemiAnbd] proof of Ex 3.10 (ii), citing [Mzk3] Lemma 1.3.7) plus the splitting of the origin in `Ÿ → X` (cf. [EtTh] Prop 1.4 (i)); neither is formalised for tfg's tempered group, and tfg does not prove `I^tp_W ≠ 1`. The *unrestricted* statement is also **possibly false / fails** at places over the zero of `x − e` (cusps of tfg's `X`, where `√(x − e)` ramifies); the restricted input (places over the origin) has no published source in this form but is expected to be true. Not a §3.1 row: no exact published statement. No consumer outside `EllTate.lean` (`cuspMap`, `tatePrimeMap` are unused downstream); the genuine `Π_v` analogue for `galDeckV` is reduced the same way (`PrimeStrip.galDeckOfChar_smul_inr_eq_iff`) but has no decomposition groups to apply it to yet |
| ~~`ActCompat`~~ | modelling input (`EllB.lean`, a property of an arbitrary action of `G` on a field `R`) | **discharged** (P-CuspDecompFix-ActCompat): it is a theorem for every action through `GalDeck t` (`actCompat_galDeck`), `ExtGalDeck t R` (`actCompat_galDeckRad`) or `Deck t` (`actCompat_deck`), and every use in the repository supplies one of these proofs; at the genuine `Π_v`, `v ∈ V^bad`: `PrimeStrip.actCompat_tempFrobV` (a specialisation of `actCompat_galDeck` at `γ = galDeckV`; `radDataL` already used it inside `tempFrobV`). It remains a hypothesis only of the generic constructions `radB`/`radDiv`/`radData`. Its debts.txt line is removed. Caveat (unchanged, not about `ActCompat`): `galDeckV`'s deck part is *defined* by the formula `(−1)^ε s^{−χ}` on the characters `ψ_v`; that it is the action of `Π_v` on `Ÿ_∞ = 𝔾_m^an` (all tempered coverings) is not formalised |
| `PivRatPoint` | `Nonempty (RatPoint (DGv D v))`: a place of `Ω` over a `K_v`-rational point of `X̲_v` | **PROVED** (P-PivRatPoint, PR #60): `PrimeStrip.pivRatPoint` from `Genuine.nonempty_ratPoint` (`Anabelian/Genuine/RatPoint.lean`), for any `(E, ℓ, M, ±)` over a field of characteristic 0: a Chevalley extension to `Ω` of the place at infinity of `k(E)` along the embedding `k(E) → Ω` sending the generic point to `Q_ℓ`; `F_X ⊆ k(Q_ℓ)`, so residues on `F_X` are rational. Depends on `D` only through the curve `X̲_v` over `K_v`; no published theorem assumed (Mathlib, `elliptic-curves` `exists_const_ordInfty_sub_pos`, tfg `ValuationSubring.exists_comap_eq`, `curves-jacobian` `isIntegral_residueField_of_rational`). Its debts.txt line is deleted; it is no longer a conjunct of `Phase1StripHyp` nor a hypothesis of `resInputs_phase1…`, `HT.isoToD_bijective_phase1`, `piToGQuotient_of_pivCountable`. Note: tfg's `RatPoint` only asks for a place with rational residues on `F_X`; it is the paper's "rational point" in that form |
| `LevelsDominated` | C1: `Π^tp_Ÿ ≤ Π^tp_{Ÿ'_{N_j}}` for all `j` (a structural fact about the tempered coverings; no exact published statement found in `references/etth.txt`, `references/semianbd.txt`) | **Discharged (P-LevelsDominated, 2026-12-23): proved, not assumed.** `levelsDominated_tate` (`EtaleTheta/TemperedNGonInput.lean`) proves it for the Tate curve `X = E_q ∖ {O}` over a complete nonarchimedean `K` of characteristic `0` with `‖2‖ = 1` and `s² = q`, at every base point `V` over the unit ball `O`, for every system of levels with `L j ≤ L 0 ⊔ K(E_{q^{N_j}})` (it depends on the levels only through this inclusion). It is `levelsDominated_of_zM` applied to `zM` (`Π^tp_Y ≤ Π^tp_{K(E_{q^{N_j}})}`, from the explicit `2N_j`-gon models of `E_{q^{N_j}}` over the Tate `2`-gon and tfg's `NGon.exists_object`/`FourGon.exists_object`, TFGD runs 6–9). No named hypothesis is used. The theta system of `exists_etaleThetaSystem` satisfies the inclusion, so C1 is exposed as a *proved* binder `hC1` (by `levelsDominated_tate`) in all theta-system existentials: `exists_thetaClassTemp_points`, `exists_thetaClassTemp_cusps`, `exists_thetaClassTemp_deltaTheta`, `exists_thetaClassTemp_thetaKernel`, `exists_thetaClassTemp_prop13` (all in `EtaleTheta/ThetaKerTheta.lean`; the first three were moved there from `ThetaTemperedPoint/Cusp/Prop13.lean`, which `TemperedNGonInput.lean` imports), `exists_thetaRep_inputs`, `exists_thetaEnv(U)_rigidity(_cX)`; their classes are taken at `hC1 V hV`, with no remaining premise `∀ hC1`. Not yet done: (a) the statement for the genuine `Π_v` of `D` at `v ∈ V^bad` is not stated, because the theta class at `v` is still the argument `x` of `envD` (WP-B0b transports the Tate-curve system to `Π_v`; IUT I Def. 3.1 (b) gives odd residue characteristic at `V^bad`, hence `‖2‖ = 1`; WP-B0b must also supply `s`); (b) `piYddotX` (`Π^tp_Y ∩ Π^tp_{L 0}`) agrees with [EtTh]'s `Π^tp_Ÿ` by an argument in the `piYddotX` docstring, not by a Lean proof. The debts.txt line is deleted. The remaining occurrences of `LevelsDominated` are hypotheses of generic lemmas (arbitrary Tate data and levels, where C1 is false in general) |
| `ThetaYddCompat` / `ThetaYddCompatV` (WP-B0c) | none: an identification of two constructions of the same subgroup, `ι(Π^tp_Ÿ̲) ⊆ Π^tp_Ÿ` (`Π^tp_Ÿ̲ = Ker(χ_v, ε_v)` of `Π_v`; MR14's `piYddotX` of the chosen theta system) | **Proved (WP-YDD, PR #127); no longer a debt** (debts.txt lines deleted). `MonoTheta.thetaYddCompatV hv : ThetaYddCompatV hv` (`MonoTheta/ThetaYddV.lean`), from the generic `CoordChange.thetaYddCompat_of` (`EtaleTheta/ThetaYddProof.lean`): `ThetaYddCompat` holds for every `P ⊆ Ker χ` (graph character of `tateDataCover`, the Tate data of `X̲` in the coordinates of `C`) whose lifts fix a square root of `x − X(s)`. (a) `ι⁻¹(Π^tp_Y) = Ker χ` (`comap_iota_piY`, `EtaleTheta/ThetaYddChi.lean`) from the naturality of tfg's deck character along `temperedPi1Map` and the change of geometric point (`EtaleTheta/TateCharNatural.lean`, new, generic); (b) `Π^tp_Y ⊆ Π^tp_{K(E_{q²})}` (MR14's `zM`, proved), and every `σ` fixing `K(E_{q²})` and `√(τ − X(s))` fixes `L_{[2]} ⊇ L 0` (`fix_mulByNField_two`, `EtaleTheta/ThetaYddLevel.lean`), from the explicit identities `sqrtTT² = [2]^*x − e` and `τ_T^* sqrtTT = −sqrtTT` for distinct `2`-torsion points (`EtaleTheta/TateTwoTorsSqrt.lean`; the computational content of `e₂(P, T) = −1`, Silverman AEC III.8; the Weil pairing itself is not used). Inputs used of the chosen system: only `thetaSys_L0`. The identifier remains as the hypothesis `h` of the downstream results (thetaClassV, envDTheta, WP-F2/FROB/KUMINJ/PSI3–5/TCT/CYC, the (iii)(c) conjunct of `Thm311iii`), which can now be discharged by `thetaYddCompatV hv`; the downstream statements were not rewritten (CI cost) |
| `ThetaYCompat` / `ThetaYCompatV` (WP-B0d) | none: an identification of two constructions of the same subgroups, `ι⁻¹(Π^tp_Y) = Π^tp_Y̲` and `ι⁻¹(Π^tp_Ÿ) = Π^tp_Ÿ̲` (MR14's `piY`/`piYddotX` of `tateDataX` and the chosen system vs. `Ker χ_v`, `Ker(χ_v, ε_v)` of `Π_v`); implies `ThetaYddCompat(V)` | **Proved (WP-YDD, PR #127); no longer a debt** (debts.txt lines deleted). `MonoTheta.thetaYCompatV hv` (`MonoTheta/ThetaYddV.lean`) from the generic `CoordChange.thetaYCompat_of` (`EtaleTheta/ThetaYCompatProof.lean`): first conjunct `comap_iota_piY`; second conjunct `thetaYddCompat_of` (`⊇`) and `lift_fix_of_iota_mem` (`⊆`; the level `L 0` of the chosen system contains `φ₂(√([2]^*x − X(s)))`, `sqrtTT_mem_L0`, from `thetaSys_explicit` and `levelCoords_zero`). Hence `thetaAutLift_thetaClassV` (Cor 2.19 (iii), class level) now rests only on the published-source inputs `EtThThm16V`, `EtThProp24V`; its hypothesis can be supplied by `thetaYCompatV hv` (statement not rewritten) |
| `CoverCommGen` / `ThetaCommGenV` (WP-CYC) | none in this form; adapts [EtTh] Prop 2.12 (i) (`references/etth.txt` l.2344–2366: "`Ker(Δ^Θ_* ↠ Δ^ell_*) = l·Δ_Θ ⊆ [Δ^Θ_*, Δ^Θ_*]`", for the tempered/profinite groups of the double-underlined curves) to the ambient group `Π^tp_X̲` and to MR15's algorithm (one argument in `Δ^tp_Y̲`) | **Flagged, not proved** (`EtaleTheta/Env/ThetaCoverGen.lean`, `MonoTheta/GenuineCyc.lean`; debts.txt lines). `l·Δ_Θ = [Δ_X̲^Θ, Δ_X̲^Θ] ⊆ Δ_X^Θ` lies in the subgroup generated by the commutators of the images of `a ∈ Δ^tp_X̲`, `b ∈ Δ^tp_Y̲`. Implies `hLgen` (`hLgen_of`, proved). Expected true: `Δ_X^Θ` is a central extension of `Δ_X^{ab} ≅ Ẑ(1)²` by `Δ_Θ` with the Weil pairing as commutator; the image of `Δ_X̲` is an index-`ℓ` lattice, `Δ^tp_Y̲` reaches its full profinite `Ẑ(1)`-part, so single commutators give `ℓ·Δ_Θ`. None of this is formalised; **possibly false as formalised**. WP-CYC2: no longer a hypothesis of the consumers; `ThetaCommGenV` follows from `ThetaCommTempV` and #25 `TempChiGeomV` (`thetaCommGenV_of`, proved: `Δ_X^Θ` has class 2, `coverCommGen_of_coverCommTemp`). The argument above also needs `x ↦ [g, x]` continuous on `Δ_X^Θ`, i.e. `[[Δ_X, Δ_X], Δ_X]` closed (Nikolov–Segal for f.g. profinite groups; not checked). WP-CYC3: follows from `ThetaCommTempV`, `PivCountable`, `PivGalSurj` alone (`thetaCommGenV_of_piv`, proved; tfg's Theorem B at `v` and the normalised character) |
| `CoverCommTemp` / `ThetaCommTempV` (**introduced**, WP-CYC2, PR #111) | adapted from [EtTh] Prop 2.12 (i) (`references/etth.txt` l.2344–2366, "`Ker(Δ^Θ_* ↠ Δ^ell_*) = l·Δ_Θ ⊆ [Δ^Θ_*, Δ^Θ_*]`", applied to the profinite and to the tempered `Δ_*`); not verbatim | **Flagged, not proved** (`EtaleTheta/Env/ThetaCoverGen.lean`, `MonoTheta/GenuineCyc.lean`; debts.txt lines). `[Δ_X̲^Θ, Δ_X̲^Θ] ⊆ [(Δ^tp_X̲)^Θ, (Δ^tp_X̲)^Θ]` in `Δ_X^Θ` (images of the profinite and of the tempered geometric groups). **Weaker** than `ThetaCommGenV` (`thetaCommTempV_of_thetaCommGenV`, proved); with #25 implies it (`thetaCommGenV_of`). Expected true; **possibly false as formalised**: abstract (not closed) commutator subgroups and abstract quotient `Δ_X^Θ`; [EtTh]'s curves (underlines not preserved in the text file; Rem 2.12.1 l.2393–2406: fails for some curves at `2` and the primes dividing `l`) not checked to be the repository's `X̲_v`; tfg model. WP-CYC3 analysis (not formalised): as `Δ_X^Θ` has class 2 the statement compares the commutator pairing on the images `L ⊇ T` of `Δ_X̲` and `Δ^tp_X̲`; it would follow from (a) `Δ_X` free profinite of rank 2 (so the pairing is the Weil pairing on `Ẑ(1)²`; not available in the stack, main obstacle), (b) `T` containing the profinite `Ẑ(1)`-line and an element of graph coordinate `1`, `L` an index-`ℓ` lattice, (c) continuity of the pairing on the abstract quotient (Nikolov–Segal) WP-TCT (PR #120): **reduced, not proved** (`thetaCommTempV_of_top`, `coverCommTemp_of_top`): from #27 `NikolovSegalLCSClosed`, #28 `DeltaXFinGenV`, #29 `TempDenseV`, #7 `PivCountable`, `PivGalSurj` and the new flagged `TempVertexLineV` (next row). Topological argument: `γ_3(Δ_X)` closed so `Δ_X^Θ` Hausdorff; the image of `[Δ^tp_X̲, Δ^tp_X̲]` equals `{⁅p, δ̄⁆ : p ∈ P}`, compact, hence closed; density of `Δ^tp_X̲` and continuity of the commutator give `[Δ_X̲^Θ, Δ_X̲^Θ] ⊆` it. Neither the Weil pairing (a) nor a separate continuity statement (c) is needed |
| `CoverEtale` / `CoverEtaleV` (**proved**, WP-CEV, PR #137; `EtaleTheta/CoverEtaleProof.lean`), `ThetaRootField` / `ThetaRootFieldV` (introduced, WP-ITR, PR #136; **proved**, WP-TRF, PR #138: `EtaleTheta/ThetaRootFieldProof.lean`, `MonoTheta/ThetaRootV.lean`) | none (properties of the constructed objects; no published source in this form) | inputs of the **proved** reduction `thetaRootTemp(V)_of` of the genuine first clause of [EtTh] Def 2.5 (i), `ThetaRootTemp(V)` (`Π^tp_Y ≤ ι(Π^tp_X̲)`); see the `IsThetaRootModel` row. `CoverEtale`: `R_X → R_X̲` finite étale. **WP-CEV: proved** (`coverEtale`, generic; `coverEtaleV`, at every `v`) with **no named hypothesis**. It is a theorem about the genuine rings (`coverAlgebra` of `galoisData E ℓ M false` over `dataXG E`), not true by definition. It uses `X̲` only through `hgp` (`H_L(X̲) ≤ H_L(X)`). *Proof:* finiteness is pi1's `module_finite_of_charZero`. Étaleness uses pi1's inertia criterion `etale_iff_inertia`: an inertia element `σ` at a valuation ring centered on the `x`-line that fixes `G` fixes `Q_ℓ`. Conjugated along `omegaEquiv` (`C = 1`), `σ` fixes the source of MR14's **proved** finite étale `[m]` (`etale_mulByNField`, `m = ℓ`), hence the point `P` with `mP = G`. `σ` also fixes the `m`-torsion point `Q_ℓ − P`, whose coordinates are algebraic over `K`, and an inertia element fixes such elements. The remaining input was `ThetaRootField(V)` (`thetaRootTemp(V)_of_field`). `ThetaRootField` is a function-field statement and a condition on `M` (on paper false for a line `M ≠ μ_ℓ`). **WP-TRF (PR #138): proved** for `M ⊇ μ_ℓ`, `ℓ` odd, `j = ℓ − 1`, `|E_q(K)[ℓ]| = ℓ²` (`CoordChange.thetaRootField_of`), with **no named hypothesis**. It is a theorem about the genuine objects (Genuine's `divSys`/`Hgp`, MR14's `mulByNEmb`/`levelQN`/`omegaEquiv`), not true by definition. *Proof:* the cocycle of `φσφ⁻¹` at MR14's division point `P_{2ℓ}` is a rational `2ℓ`-torsion point `P(w)`, because `E_q[2] = {P(±1), P(±s)}` and `E_q[ℓ]` is rational (elliptic-curves' `card_torsion_two_le`, `card_torsion_eq_sq_of_odd`). Hence `φσφ⁻¹ ∘ φ_{2ℓ} = φ_{2ℓ} ∘ t_w`. `σ` fixes `φ_{2ℓ}(x_Q ∘ ψ) = φ_{4ℓ}(ψ^*[2]^*x_Q) ∈ levelQN`, so `t_w(x_Q∘ψ) = x_Q∘ψ`. At a Tate point of norm `1` this forces `w^{2ℓ} ∈ q^{ℓℤ}`, so `σ(P_ℓ) − P_ℓ = P(w²) ∈ μ_ℓ`. The transport to `E(Ω(E))` (change of variables `C` + `omegaEquiv`, `act_Qpt_sub_of`) shows that the choice of `divSys` only changes `Q_ℓ` by a rational `ℓ`-torsion point, fixed by `σ`. This resolves the 'possibly false as formalised' concern. `ThetaRootFieldV` is proved from `isThetaRootModel_Xv` (`thetaRootFieldV`), hence **`ThetaRootTempV` is proved** (`thetaRootTempV`). debts.txt lines `ThetaRootField`, `ThetaRootFieldV` deleted. No consumer in the `thm311` chain. **Side finding (on paper, not checked in Lean):** the same record-model condition gives `Π_X̲ = χ_X⁻¹(ℓℤ)`, hence `χ_v(Π_v) ⊆ ℓℤ`, so `TateLoopV` (row 26, `∃ α, χ_v(α) = 1` given `PivCountable`, `PivGalSurj`) is **possibly false**; it has no consumer (debts.txt updated). **WP-TRF:** the premise `ThetaRootTempV` of that argument is now proved, so `TateLoopV` is **expected false** (the remaining steps, `[Π_X : ι(Π_X̲)] = ℓ` and `χ_X` surjective, are on paper only) |
| `CoverVertexLine` / `TempVertexLineV` (**introduced**, WP-TCT, PR #120) | none in this form; adapted from the description of the tempered group of the Tate curve as the tempered fundamental group of a graph of profinite groups ([André] §4, [SemiAnbd] Ex. 3.10) | **Flagged, not proved** (`EtaleTheta/Env/ThetaCommTop.lean`, `MonoTheta/ThetaCommTempV.lean`; debts.txt lines). A compact commutative subgroup `P ⊆ Δ_X^Θ` inside the image of `Δ^tp_X̲` with the image of `Δ^tp_Y̲ = Π^tp_Y̲ ∩ Δ^tp_X̲` in `P · Z(Δ_X^Θ)`. Expected true: the graph coordinate of `Δ^tp_Y̲` is trivial, so modulo the centre its image is the `Ẑ(1)`-line `T(𝔾_m) ⊆ Δ_X^{ab}`, filled by the image of one vertex group (node loops `↦ ±` a generator, cusp loops into `[Δ_X, Δ_X]`), whose image is commutative. Not formalised: tfg has no vertex groups, and the identification `Δ_X^{ab}` with the Tate module is not in the stack. **Possibly false as formalised.** The remaining coordinate content (b) of WP-CYC3's analysis of `ThetaCommTempV` **WP-VLINE (PR #124): not proved.** In tfg's model (no vertex groups) the compact candidate is `vertexGal η` (`MonoTheta/TempVertexGal.lean`): the image in `Δ_X^Θ` of the geometric decomposition group `geomDecomp` of a base point `V'` (closed in the compact `H`), moved to `Vv` along `η : F_{Vv} ≅ F_{V'}`. **Proved:** compact (`isCompact_vertexGal`), inside the image of `Δ^tp_X̲` and of `Δ^tp_X̲ ∩ Ker χ_T` for every Tate data `T` (`exists_vertexHom_eq`: images of moved Galois elements; tfg's `character_galoisToTempered`). **Reduction** (`tempVertexLineV_of_gal`): `TempVertexLineV` follows from the new named `TempVertexGalV` (generic `CoverVertexGal`): for some `V'`, `η`, `vertexGal η` is commutative and contains the image of `Δ^tp_Y̲` modulo the centre. `TempVertexGalV` is **stronger** (fixes `P`), has no published source and **no consumer** in the chain (the consumers keep `TempVertexLineV`); expected true for `V'` over the Gauss point of the Tate coordinate (both images fill the `Ẑ(1)`-line of the Tate uniformisation of `Δ_X^{ab}` modulo the centre, on which the commutator pairing vanishes), expected (not proved) to fail for `V'` with small geometric decomposition group, **possibly false as formalised**. Missing for a proof: the Tate uniformisation of `Δ_X^{ab}` (not even `Δ_X^{ab} ≅ Ẑ(1)²` is in the stack) and the Kummer computation at the Gauss point. Not found false as formalised **WP-TVL (PR #141): not proved; no longer consumed.** The chain takes the new named debt `TempCommRelClosedV` (generic `CoverCommRelClosed`, `MonoTheta/TempCommRel.lean`): the image `W` of `[Δ^tp_X̲, Δ^tp_X̲]` in `Δ_X^Θ` is closed in `Z' = [Δ_X^Θ, Δ_X^Θ]` (`closure W ∩ Z' ⊆ W`). It is weaker than the old input bundle, **not weaker than `ThetaCommTempV`**: given density, `CoverCommRelClosed ⇔ CoverCommTemp ∧ closure(l·Δ_Θ) ∩ Z' ⊆ l·Δ_Θ` (`coverCommRelClosed_iff`, `tempCommRelClosedV_iff`, proved; `W ≤ l·Δ_Θ` always, `tempCommImage_le_coverThetaSub`, and `CoverCommTemp ⇔ W = l·Δ_Θ`), so `TempCommRelClosedV` is `ThetaCommTempV` plus a closedness clause (expected from Nikolov–Segal and finite generation); Nikolov–Segal and finite generation drop out only because that closedness is assumed. The genuinely new content is `TempVertexOpenV`, which has no consumer. **Proved:** `coverCommTemp_of_relClosed` / `thetaCommTempV_of_relClosed` (density + `CoverCommRelClosed ⇒ CoverCommTemp`; commutators of the image of `Δ_X̲` lie in `Z'` and, by density and continuity, in `closure W`; no Hausdorff property, hence no Nikolov–Segal or finite generation, and no `δ`); `coverCommRelClosed_of_vertexLine` / `tempCommRelClosedV_of_vertexLine` (WP-TCT's inputs give `W` closed); `closure_inter_subset_of_nhds`, `coverCommRelClosed_of_vertexOpen` / `tempCommRelClosedV_of_vertexOpen` from the new named statement `TempVertexOpenV` (generic `CoverVertexOpen η δ`: every element of `Z'` in a neighbourhood of `1` is `⁅p, δ̄⁆` with `p ∈ vertexGal η`; no consumer). Both new statements have **no published source**, are expected true (`TempVertexOpenV`: the decomposition group at the Gauss point fills the `Ẑ(1)`-line, `Z'` procyclic, the pairing with `δ̄` of nonzero graph coordinate has open image) and are **possibly false as formalised**. `TempVertexOpenV` quantifies over no element of `Δ^tp_Y̲` and asks no commutativity, unlike `TempVertexGalV`. Missing for any proof: coordinates on `Δ_X^{ab}` and `Z'`, and the Kummer computation at the Gauss point; `TempVertexLineV` itself also needs control of all of `Δ^tp_Y̲` modulo `[Δ_X, Δ_X]`. `thetaRootTempV`, `character_iota`, `M = μ_ℓ` (WP-TRF, WP-YDD) control only the graph coordinate and are not used **WP-TVO (PR #144): `TempVertexOpenV` NOT proved; its commutator-level content is proved.** `tempVertexOpenV_of_abOpen` (`MonoTheta/TempVertexOpen.lean`) derives it from `NikolovSegalLCSClosed` (published), the new `DeltaXTwoGenEtV` (`π₁ᵉᵗ` of `Spec R_{K̄_v}` topologically generated by two elements; [SGA1] Exp. XIII Cor. 2.12 with `g = r = 1`, published **modulo the identification of `Spec R_{K̄_v}` with `E_v ⊗ K̄_v ∖ {O}`, not formalised**; numbering to be checked) and the new `VertexAbOpenV` (generic `CoverVertexAbOpen η δ`: some `p ∈ vertexGal η` and `δ̄` generate an open subgroup of `Δ_X^Θ` modulo `[Δ_X^Θ, Δ_X^Θ]`; an **abelian** statement, no published source, expected true via the Tate line of `Δ_X^{ab}` and Kummer theory at the Gauss point, **possibly false as formalised**). Group theory (proved, `EtaleTheta/ThetaQuotientOpen.lean`, `exists_nhds_commutator_eq_of_isOpen`): in a compact Hausdorff class-2 group with two topological generators `a, b`, `[Q, Q] ⊆ closure ⟨⁅a, b⁆⟩`; an open `closure(⟨p, d⟩·[Q, Q])` contains all `e`-th powers, so `⁅a, b⁆^{e²} ∈ C = {⁅p', d⁆ | p' ∈ P}` (closed), and `closure ⟨⁅a, b⁆^{e²}⟩` is relatively open in `closure ⟨⁅a, b⁆⟩`. `thetaCommTempV_of_abOpen`: `ThetaCommTempV` from `NikolovSegalLCSClosed`, `DeltaXTwoGenEtV`, #7 and `VertexAbOpenV` (no `SmoothCurvePi1TFG`, `TempVertexLineV`, `TempCommRelClosedV`); consumer `etThCor219Cyc_thetaClassV_of_abOpen`. Inputs actually used: `vertexGal η` (through `geomDecomp O V'`, `transportPi η`), the image of `δ` in `Δ_X^Θ`, the group structure and quotient topology of `Δ_X^Θ`. A reduction, not a proof of [EtTh] Prop. 2.12(i) **WP-VAO: `VertexAbOpenV` NOT proved; graph half proved.** `vertexAbOpenV_of_lineOpen` (`MonoTheta/VertexAbOpen.lean`) derives it from #7 (density `tempDenseV_of_piv`, `δ` with normalised graph character `1`) and the new `VertexLineOpenV` (generic `CoverVertexLineOpen η PY`: some `p ∈ vertexGal η` generates with `[Δ_X^Θ, Δ_X^Θ]` a closed subgroup relatively open in `lineSub PY`, the closure of the image of `Δ^tp_X̲ ∩ PY` with the commutators; no `δ`; **no published source, possibly false as formalised**). Proved: `isOpen_coverDeltaTheta` (image of `Δ_X̲` open: `H_X̲` open, quotient maps open), `isOpen_closure_zpowers_sup_lineSub` (graph half), `isOpen_closure_pair_of_line` (compact groups: `S ⊔ N = S·N` closed, `[S ⊔ N : S] = [N : S ∩ N]`), `vertexGal_le_lineSub` (consistency). Inputs actually used: `lineSub PY` only through `Δ^tp_X̲ ∩ PY`; the graph half only through density, `χ(δ) = 1`, `Ker χ = PY` and the openness of `H_X̲`. A reduction, not a proof of [EtTh] Prop. 2.12(i) **WP-VLO (PR #149): `VertexLineOpenV` NOT proved outright; reduced to finite levels.** `vertexLineOpenV_of_levels` (`MonoTheta/VertexLineLevels.lean`) derives it, in the stronger form `lineSub Π^tp_Y̲ ≤ closure(⟨p⟩·[Δ_X^Θ, Δ_X^Θ])`, from `DeltaXTwoGenEtV` and the new `LineLevelsV` (generic `CoverLineLevels η PY A`: some `h` in the geometric decomposition group of `V'` and, at cofinal levels `n`, characters `ρ : Δ_X → E_v(Ω_v)` with open kernel, `n`-torsion values, at least `n²` values and `ρ(Δ^tp_Y̲) ⊆ ⟨ρ(p̃)⟩`; **no published source in this form, possibly false as formalised**; intended instance the `[n]`-division cocycle `divHomV D v n`, constructed with open kernel and `n`-torsion values in the second step below (`EtaleTheta/DivCocycle.lean`), with `n²` values proved by WP-DFV (`divFullV`; classically [Silverman, AEC] III.4.10(c), III.5.4 (verify), III.6.4(b), not in `references/`), while the clause `ρ(Δ^tp_Y̲) ⊆ ⟨ρ(p̃)⟩` is unpublished (expected from MR14's proved `zM` and Kummer theory at the Gauss point, not formalised)). Proved: `mem_topologicalClosure_of_levels` (counting: a two-generated abelian group of exponent dividing `n` has at most `n²` elements), `exists_openSubgroup_deltaPi`, `coverVertexLineOpen_of_levels`; chain `thetaCommTempV_of_levels`, `etThCor219Cyc_thetaClassV_of_levels`. Second step: the characters are constructed (`EtaleTheta/DivCocycle.lean`: the `[n]`-division homomorphisms `Δ_X →* E(Ω)`, `σ ↦ σ(Q_n) − Q_n`, well defined on `Π_X`, open kernels, `n`-torsion values; proved, no named hypothesis), and `LineLevelsV` follows from `DivFullV` (`≥ n²` values; was classical, [Silverman, AEC] III.4.10(c), III.6.4(b); **proved by WP-DFV**, see below) and the unpublished `DivLineV` (generic `CoverDivLine`; possibly false as formalised): `lineLevelsV_of_div`, `vertexLineOpenV_of_div`, `thetaCommTempV_of_div`, `etThCor219Cyc_thetaClassV_of_div` (since WP-DFV their only inputs beyond `DeltaXTwoGenEtV`, #7 and `NikolovSegalLCSClosed` are `DivLineV`). A reduction, not a proof of [EtTh] Prop. 2.12(i) **WP-DFV (PR #152): `DivFullV` PROVED, no named hypothesis** (`EtaleTheta/DivFull.lean`, `card_range_divFam`; `divFullV`, `MonoTheta/VertexLineLevels.lean`): the range of `divHomV D v n` is all of `E_v[n](Ω_v)`, of order `n²`. See the §3.2 row WP-DFV. The `DivFullV` argument is removed from the four `_of_div` consumers; `DivLineV` remains (unpublished, possibly false as formalised) |
| `CoverDivLine` / `DivLineV`, now via `CoverDivLineAt` / `DivLineAtV` (**WP-DLV**, branch `wp-dlv`) | **none** in this form (closest: [EtTh] Prop. 2.12(i), whose proof appeals to "the well-known structure of the 'theta-group' `(Δ^tp_X)^Θ`", `references/etth.txt` l.2344–2385; Tate uniformisation of points, [Silverman, ATAEC] Thm. V.3.1, not in `references/`) | **Flagged, not proved; equivalent per-level form** (`MonoTheta/DivLineLevel.lean`). `DivLineV` asks for ONE `h` in the geometric decomposition group of `V'` working at cofinal levels `n` (`ρ_n = divHomV D v n` maps the image `Ȳ` of `Δ^tp_Y̲` into `⟨ρ_n(p̃)⟩`). Proved: this quantifier order is harmless, `DivLineV ↔ DivLineAtV` (`divLineV_iff_at`; for every `n > 0` SOME `h`), by compactness of `geomDecomp` and the compatibility `ρ_n = m • ρ_{mn}` (`divFam_compat`, from `m • Q_{mn} = Q_n`); and (`coverDivLineAt_ker_iff`) the per-level statement says exactly that `ρ_n(Ȳ)` is the cyclic group generated by some `ρ_n(p̃)` (every `p̃` lies in `Ȳ`, `exists_tempToDelta_eq`). Analysis (not formalised): expected TRUE for `V'` over a type-II (Gauss) point of the skeleton (`Ker χ_v` is tfg's `q^ℤ`-covering, so `ρ_n(Ȳ) ⊆ μ_n ⊆ E[n]`; the decomposition group of such `V'` has image `μ_n`); no formal reason for falsity found. NO published source; unverified, POSSIBLY FALSE as formalised (tfg model caveat removed on the Ȳ side by WP-DLA (A); remaining: `DivLineGenV`). Consumers `*_of_divAt`. **WP-DLA:** implied by `DivLineGenV` (`divLineAtV_of_gen`); half (A) proved (row WP-DLA). |
| `DivLineGenV` (**WP-DLA**, branch `wp-dla`, PR #155) | **none** (classical ingredients: [Silverman, AEC] Thm. III.4.10(c), Cor. III.4.11 for `ψ_N : E_q → E_{q^N}` (verify; not in `references/`); Tate uniformisation [Silverman, ATAEC] Thm. V.3.1, proved in tate-curves-theta) | **Flagged, not proved; half (A) of `DivLineAtV` PROVED** (`MonoTheta/DivLineSplit.lean`). (A) `ybar_subset_lineGroupV`: for every `j`, the image `Ȳ ⊆ Δ_X` of `Δ^tp_X̲ ∩ Π^tp_Y̲` lies in `lineGroupV hv j`, the elements of `Δ_X` with a lift whose conjugate along `omegaEquiv` fixes `levelQN j = K_v(E_{q_v^{N_j}})` (`N_j = 2(j+1)`). Proved from MR14's proved `zM j` through the new generic `CoordChange.lift_fix_levelQN` (`EtaleTheta/ThetaYLevelFix.lean`) and `piYTemp_iff`; no named hypothesis. This removes the tfg model caveat from `DivLineAtV`. (B) the named `DivLineGenV`: some `V'`, `η`, and per `j` some `h ∈ geomDecomp V'` with `ρ_{N_j}(lineGroupV hv j) ⊆ ⟨ρ_{N_j}(p̃)⟩`. `divLineAtV_of_gen` (proved): (A) at level `2n` plus descent `ρ_n = 2ρ_{2n}` (`divFam_compat`). Not formalised: `ρ_N(lineGroupV hv j) = μ_N` (classical: `[N] = π∘ψ_N`, and the Galois group of `K̄(E_q)(Q_N)/K̄(E_{q^N})` is `Ker ψ_N = μ_N`), and the decomposition group of a `V'` over a Gauss point. Expected TRUE; NO published source; unverified, POSSIBLY FALSE as formalised. Consumers `*_of_gen`. |
| `DivLineOrdV` (**WP-DLG**, branch `wp-dlg`, PR #157) | **none** (closest classical facts: the kernel of `E_q → E_{q^N}`, `u ↦ u^N`, is `μ_N`; the decomposition group of a type-II point; neither formalised, not in `references/`) | **Flagged, not proved; half (1) of `DivLineGenV` PROVED as a cardinality bound** (`MonoTheta/DivLineOrd.lean`). (1) `encard_lineGroupV_le`: `ρ_{N_j}(lineGroupV hv j)` has **at most `N_j` elements**. Proof by field degrees in MR14's `Ω(E_{q_v})`, with no Tate uniformisation of torsion points: `K_v(E_{q^N})` lies in the source `L_N` of `[N]` (`LevelQNDegree.lean`, `levelQN_le_mulByNField_half`: the level coordinates are invariant under `E_q[2]`), `[L_N : L_X] ≤ N²` (`MulByNDegree.lean`: embeddings ↔ `E[N]`, `|E[N]| = N²`), `[K_v(E_{q^N}) : L_X] ≥ N` (`2N` translations of `K(E_Q)`, quadratic over `K(E_{q^N})`), hence `[L_N : K_v(E_{q^N})] ≤ N`, and MR14's cocycle takes at most that many values on automorphisms fixing `K_v(E_{q^N})`; transported to `E_v` through `omegaEquiv` and the change of variables (`LineGroupCount.lean`). The identification of the image with the line `μ_N` is **not** formalised, only the bound. Also proved: `lineGroupV hv j` is a subgroup, and every `p̃` lies in it (`vertexDelta_mem_lineGroupV`). (2) the named `DivLineOrdV`: some `V'`, `η`, and per `j` some `h ∈ geomDecomp V'` with `orderOf ρ_{N_j}(p̃) ≥ N_j`; it mentions neither `Δ^tp_Y̲` nor `K_v(E_{q^N})`. `divLineGenV_of_ord` (proved). Expected TRUE for `V'` over a Gauss point; NO published source; unverified, POSSIBLY FALSE as formalised. Consumers `*_of_ord`. |
| ~~`DecompOrdV`~~ (**WP-DLO**, branch `wp-dlo`; **discharged by WP-DOV**, see next row) | **none** (closest classical facts: the stabiliser in `E[N]` of a point over the Gauss point of the Tate curve is `μ_N`; the fundamental inequality, [Engler–Prestel, Valued Fields] Thm. 3.3.4, numbering not checked, not in `references/`; none formalised) | **Flagged, not proved; `DivLineOrdV` REDUCED to it** (`MonoTheta/DivLineDecomp.lean`). Proved, generic (no named hypothesis): `divCoc_conj`, `(σ⁻¹hσ)(Q_N) − Q_N = σ⁻¹(h(Q_N) − Q_N)` for `σ ∈ H_X` and geometric `h`; hence `orderOf_divFam_vertexDelta`: for **every** `η`, `orderOf ρ_N(p̃) = addOrderOf (h(Q_N) − Q_N)`. `divLineOrdV_of_decomp` (proved): `PivCountable → PivGalSurj → DecompOrdV → DivLineOrdV` (the two `Π_v` debts give `η : F_{Vv} ≅ F_{V'}`, `nonempty_fibreIso_V`; `Vv D v` is tfg's `Classical.choose` extension, about which nothing is known). Every consumer already takes `PivCountable`, `PivGalSurj`, so `DecompOrdV` replaces `DivLineOrdV` as the unpublished input of the chain without a new debt (`thetaCommTempV_of_decomp`, `etThCor219Cyc_thetaClassV_of_decomp`). `DecompOrdV`: some valuation ring `V'` of `Ω_v` over `O_v` and, per `j`, some `h ∈ geomDecomp V'` with `addOrderOf (h(Q_{N_j}) − Q_{N_j}) ≥ N_j`; no fibre functor, tempered group or `η`. Expected TRUE for `V'` over the Gauss point `|u| = 1` of the skeleton; NO published source; unverified, POSSIBLY FALSE as formalised. |
| ~~`DecompOrdV`~~ (**WP-DOV**, branch `wp-dov`, PR #161) | none for the statement itself (classical ingredients used, all PROVED here or in dependencies: Tate uniformisation [Silverman, ATAEC] Thm. V.3.1 as formalised in tate-curves-theta (odd residue characteristic); the Gauss norm (multiplicativity proved, `GaussAlg.gauss_mul`); Mathlib's spectral norm; Baer's criterion) | **PROVED (WP-DOV), no longer a debt.** `decompOrdV` (`MonoTheta/DecompOrdGauss.lean`): `V' = Vg`, the preimage of the spectral unit ball under `ι : Ω_v → C̄`, `C = GC K_v` the completion of `Frac(K̄_v[w^ℚ])` for the Gauss norm, `K_v(E) → C` the evaluation at the point `P₀` with Tate coordinates `(X(w), Y(w))` (injective: `X(w)` transcendental, `transcendental_X`); for each `N`, `h_N` pulled back from the isometric automorphism `w^r ↦ χ_N(r) w^r` (`χ_N : ℚ → μ_∞(K̄_v)`, `χ_N(1) = 1`, `χ_N(1/N)` primitive). Proved: `h_N` preserves `V'`, fixes `K̄_v` (`hN_fix_integral`), lies in `H` of `X̲_v` (`galHom_hK_mem_Hgp`: `h_N(Q_ℓ) − Q_ℓ` is the point of `χ_N(1/ℓ) ∈ μ_ℓ(K_v)`, in `M = μ_ℓ` by `IsThetaRootModel`; `μ_ℓ(K̄_v) ⊆ K_v` from `|M| = ℓ`, `mu_Xv`), and `addOrderOf (h_N(Q_N) − Q_N) = N` (`addOrderOf_divCoc`, via `ι(h_N(Q_n) − Q_n) = ` Tate point of `χ_N(1/n)`, `iotaP_divCoc`). Also: `decompOrdV_iff_divLineOrdV` (given `PivCountable`, `PivGalSurj`), `divLineOrdV` (`DivLineOrdV` from `PivCountable`, `PivGalSurj` alone), `thetaCommTempV_of_pi`, `etThCor219Cyc_thetaClassV_of_pi`. Inputs actually used: `K_v` (`‖2‖ = 1`), `E_v` with its Tate structure (`t`, `C_v`, `hC`; the pinning only to identify `M` with Tate points), `ℓ`, `M = graphLine ℓ`, `|M| = ℓ`. Not formalised: the Berkovich-space description of `V'` (Gauss point of the skeleton) and the stabiliser/residue-field heuristics; the proof does not need them. |
| evaluation sections and Gaussian values at `Π_v` (WP-B2c) | IUT I Ex 4.4 (i); IUT II Cor 2.4 (ii) (c), Cor 2.5 (ii), Rem 2.5.1 (i); [EtTh] Prop 1.4 (ii), (iii) | **No new named hypothesis** (PR #88; pass-through of `PivCountable`, `PivGalSurj` for the change of base point, and of the flagged compatibility in two `thetaClassV` statements). **Proved:** the tempered section `G_k → Π^tp` of a rational point (`tempPointSection`: inertia dies in `Π^tp`); `evalSecV`: a continuous section of `augTemp : Π_v → G_{K_v}` (`augTemp_evalSecV`) from any `K_v`-rational point of `X̲_v` at which the coordinate `t` is integral (`evalSecAt` at a base point `V' ≤ x.A`), moved to the base point `Vv` along a fibre-functor isomorphism `η` (an input; existence from the two debts, `nonempty_fibreIso_V`); `ι(galoisToTempered τ) = galoisToTempered(φτφ⁻¹)` (`iota_galoisToTempered`); the chosen theta system satisfies MR14's point conjunct (`thetaSys_points`); **the theta class of the genuine `X̲_v` at a base point `V'` over MR14's rational point `x` over the evaluation point (`LiesOverEval`, a conjunct of the statement) is, on the Galois elements of `D_{V'}` fixing the levels, the Kummer class of `s_v^{−a²}·Θ̈(i)`** (`thetaClassAtV_evalPoint`, on `ι⁻¹(Π^tp_Ÿ)`, no flagged hypothesis). **Not done:** that the rational point of `X̲_v` lies over an evaluation point (coordinates of `X̲_v` vs the Tate coordinate); the base-point independence of the class (so the value of `thetaClassV` along `evalSecV` is not computed; `thetaClassV_evalPoint` has the form `∃ x, LiesOverEval x ∧ (φ(Vv) ≤ x.A → …)`, the implication unproved and possibly vacuous); instantiating WP-B2b's `s` and WP-H2e's `sec` (needs `χ_v`, `ε_v` on moved Galois elements, and `G_v = Gal(Q̄_p/K_v)` vs `Gal(k̄/K_v)`). These inputs remain inputs |
| ~~`PiYFIOpen`~~ (MR13) — **removed (P-PiYFIOpen, 2026-12-23)** | was "every finite-index subgroup of `Π^tp_Y` is open", which with `TempSlimPiX` gave the unpublished `FISlim Π^tp_Y` | **Deleted, together with `FISlim`.** No consumer needs finite-index slimness. They used it only to recover `μ ⊆ Π_Y[μ]` as the union of the centralizers of finite-index subgroups, which abstract group isomorphisms preserve. All the isomorphisms that occur are isomorphisms of mono-theta environments, and those are already isomorphisms of topological groups (`MonoThetaEnv.Iso.e : ≃ₜ*`). So the cyclotome is now the union of the centralizers of **open** subgroups (`openCentralizers`, `MonoThetaEnv.mu`, `Reduction.muPow`), as in [EtTh] Prop 2.11. The consumers' hypothesis is `TempSlim PY`. For `PY = Π^tp_Y` it follows from the published `TempSlimPiX` (§3.1 row 8) by `tempSlim_piY_of_tempSlimPiX` (`EtaleTheta/TempSlimPiX.lean`). For `Π^tp_Y̲` (`Env/ThetaLTors.lean`) it follows by `tempSlim_piYU`. For the genuine `Π_v` at `v ∈ V^bad`, `TempSlim (piYTemp hv)` follows from `TempSlimPiX` instantiated at the Galois data of `X̲_v` (`tempSlim_piYTemp`, `MonoTheta/Genuine.lean`). This uses only that `TempPiv D v` is by definition tfg's `temperedPi1` of `X̲_v` (identified with the genuine `Π_v` by `pivEquivTemp`), and that `piYTemp hv` is by definition `piY (tateDataV hv)`, an open subgroup. `etThCor219Cyc_of_tempSlimPiX` and `etThCor218_of_etThCor219_of_tempSlimPiX` state the two reductions with `TempSlimPiX` in place of `TempSlim`. These reductions are not used in the Phase I chain, and their other hypotheses are not discharged. The abstract `Reduction.reduce` now takes for `D` of `M_k` the automorphisms induced by elements of `D` (`quotD`), so it no longer needs every abstract automorphism to preserve `muPow`. **Status (PR #64, 2026-12-24): done.** No Lean declaration named `FISlim`, `PiYFIOpen` or `fiSlim_*` is left, and `EtaleTheta/FISlimReduction.lean` is deleted. The branch is merged with main after #57 and #62, and CI (`lake build --wfail`, import order) passed on the merge commit. Not done: the other hypotheses of `etThCor219Cyc_of` / `etThCor218_of_etThCor219` (center-freeness, surjectivity, `hLgen`, `hx13`) are still not discharged for the genuine `Π_v`, and `TempSlimPiX` remains a named published debt |
| raw output of Thm 3.11 (i) (WP-RAW) | IUT III Thm 3.11 (i) (a)–(c), (Ind1), (Ind2) | **Not a debt; no named hypothesis.** `raw D` (PR #78). Parts that hold *by construction* (not proofs of the paper): `Raw.modF_map_run` (the (c) datum is the same for every input; `rfl`), `possibleRegion_alg` (possible region of (a) = the whole log-shells, since the datum is `Set.univ`), the triviality of the (Ind2)-action on the log-volume, (b) and (c) components (a **gap**: the action of `Ism` on the packets and the embeddings of (b), (c) into the packets are not constructed, so the (Ind2)-invariance of the log-volume, IUT III Prop 3.9 (i) for `Ism`, is not stated), and `thm311_i_functorial` itself (formal given `run`, as in the paper; WP-Λ2 renamed it, `thm311_i` now also has the last clause). Proved inputs of the naturality of `run`: `capsuleShells_map_smul` (WP-A3; at `V^non` itself by construction of `Ind2At.map`, real inputs `IsmOn.permCongr_mem`, `arcLogShellFunctor_map_smul`), `packetVol_map` (WP-A3), `gaussGen_fixed` + `shell_mk_fixed` (via `orbitEquivRecon_of_profinite`, [Mzk2] Prop 3.2). Deviations from the text: (b) is the semi-simplified Gaussian monoid `Ψ^ss_gau` of IUT II Prop 4.1 (iv) (formal values `j² log p_v`) at all `v ∈ V^non`, not the splitting monoid `Ψ^⊥_LGP` of III Prop 3.5 (ii)(c) at `V^bad`; (c) is one copy (not one per `j`), without the Frobenioids `F^⊛_MOD ≅ F^⊛_mod`. **WP-RAW2 (PR #84), still not a debt and no named hypothesis:** new components `Raw.integralF` (datum `I(P_j)_p`), `Raw.nvolF` (procession-normalised volumes), `Raw.modPosF` (positions of `M^⊛_MOD` in the packets). Proved: `exists_pow_smul_mem_packetIntegral` (`I^ℚ` = packet), `TensorPacket.map_image_packetIntegral`, `packetProj_image_modelLattice`, `packetVol_packetIntegral`, `sum_summandWeight`, `procNormVol_map`, `reindex_modelModEmb`, model-level `componentVol_proj_modelAut`. By construction: the independence of `modPosRun` and of `packetIntegral` of the identifications (union over all of them); the (Ind2)-action on the new components (identity, a gap). **WP-RAW3 (PR #93), still not a debt and no named hypothesis:** the (Ind2)-action on (a'), (a''), (a'''), (c'), (b') is now the action of the copies of `Ism` on the genuine packets (`LogShell.ismPacket`); its construction uses the comparison `unitsQToTilde` (`LogShell/IsmField.lean`; injectivity proved for `G ≅ Gal(Ω/k)` from local class field theory via `unitsBarEquiv`) and depends on `β ∈ Ind2At P` only through the copies at `P_{j,t,v}`, `v ∣ p`, read through an identification (the choice of the representing element of `Ism(G_v)` does not matter, `readIsmG_agree`). Proved: `TensorPacket.map_ismPacket` (equivariance), `smul_packetIntegral`, `packetVol_smul`, `Raw.smul_integralRun`, `Raw.smul_volRun`, `Raw.smul_nvolRun`, `raw_ind2_fixed` (the (Ind2)-invariance of the log-volumes, implicit in Thm 3.11 (i)(a) and Prop. 3.9 (ii); the paper does not state it separately). By definition: `ismPacket_mk`, `procNormVol_smul`, `Packet.autMap_mk`. New component (b') `Raw.splitPosF` (`RawSplit.lean`): positions of the field-side `Ψ⊥ = μ_{2l}·(q_v^{j²})^ℕ` (`LogLink.perpMonoid`, `ThetaLink.gaussGen`, from `D.qroot`) at `V^bad`; naturality proved from `reindex_modelSplitEmb`, independence of the identifications by construction. Deviations: not the vertically coric `Ψ⊥_LGP` (no Kummer theory of `Π_v`; WP-B2c, PR #88, not merged), recorded at every label `t ≤ j`, no multiplicative action. (b) `Ψ^ss_gau` is kept (used by WP-ii). **WP-RAW4 (PR #114), still not a debt and no named hypothesis:** the archimedean components (a_∞) `Raw.arcIntegralF`, (a'''_∞) `Raw.arcNvolF` are now functors of the genuine archimedean packets `LogShell.ArcPacket P j` (functions from the identifications `ψ_{t,v} : C(P_{j,t,v}) ≃ O^▷_ℂ` to the model packet `ArcPkt D j`, compatible with the changes of identification; depends on `P` only through the `TM^⊢`-objects of the capsule `j`; no choice), transported along isomorphisms of processions (`ArcPacket.map`: identifications pulled back along the `V^arc`-components, factors relabelled; `map_id`, `map_comp` proved). The `ℤ/2`-copies of `Ind2At P` act on them (`MulAction`, conjugation of the summand `(t, v)` iff the copy `β_{j,t,v}` is the generator; depends on `β` only through its `V^arc`-factors). Proved: `exists_flagRel`, `FlagRel.unique` (from WP-A2's `ArcLogShell.map_eq_or`), `ArcPacket.map_smul` (equivariance), `arcElem_smul` (the action is the one induced by WP-A2's action on the log-shells), `smul_arcIntegralAt`, `map_image_arcIntegralAt`, `arcPacketVolAt_eq` (independence of the identifications), `arcPacketVolAt_smul`, `arcProcVolAt_smul` (IUT III Prop 3.9 (i), (ii) at `∞`: invariance under the `ℤ/2`-copies), `arcPacketVolAt_map`, `arcProcVolAt_map`; `Raw.smul_arcIntegralRun`, `Raw.smul_arcNvolRun` added to `raw_ind2_fixed`; the naturality `Raw.arcIntegralF_map_run`, `Raw.arcNvolF_map_run` is now proved (it held by construction before). By definition: `arcPacketVolAt_arcIntegralAt` (`μ^log(I) = 0`). New component (c'_∞) `Raw.arcModPosF`: positions of `M^⊛_MOD` in the factor `t` of the archimedean packets (Thm 3.11 (i)(c) puts `M^⊛_MOD` into `∏_{v_ℚ ∈ V_ℚ} I^ℚ`), read through all identifications and continuous embeddings `K_v → ℂ`; naturality proved (`map_image_posAt`); `ℤ/2` fixes it (`smul_posAt`; a consequence of reading through all identifications). The (Ind2)-action on (b) `gaussF` and (c) `modF` stays the identity, now with the reason stated (Raw.lean): neither is a subset of the packets, and the paper's (b), (c) are acted on only as subsets of the packets, which are (b'), (c'), (c'_∞). Deviations: the identification `K_v ≅ log(D⊢_v)` in (c'_∞) is WP-A2's `equivClosedBall` composed with `σ_v` (coordinate `z/π`); `arcElem` is not proved natural; the multiplicative action of `Ψ⊥_LGP` is still not constructed |
| vertically coric splitting monoids `Ψ^⊥_LGP` at `V^bad`; Thm 3.11 (i)(b), (ii)(b) (WP-PSI) | IUT III Prop 3.5 (i), (ii)(c) (`references/iut3.txt` l.5833–6000); Thm 3.11 (i)(b), (ii)(b) (l.8960–8990, l.9095–9100, l.9139–9150) | **Not a debt; no named hypothesis** (PR #109; `Multiradial/PsiLGP.lean`, `Kummer/PsiLGPKummer.lean`, `RawSplit.lean`). **Constructed:** `HG v = H¹(G_v, Ẑ(1))` (`G_v` read as `Gal(\bar{ℚ}_p/K_v)` via `LogLink.gvEquivKv`, `Ẑ(1) = lim μ_n(\bar{ℚ}_p)`), the Kummer map `kum v`, the field-side `Ψ⊥_FLGP = perpUnits v = μ_{2l}·(q_v^{j²})^ℕ` (= WP-RAW3's `perpAt`, `coe_mem_perpUnits`), the Gaussian element `gaussEt v = (κ(q_v^{j²}))_j` and `Ψ^⊥_LGP = psiLGP v` = Kummer image of `perpUnits v`; inputs: `K_v ⊆ \bar{ℚ}_p`, `l`, `D.qroot` only (no Hodge theater or vertex: "vertically coric" **by construction**). **Proved:** `kum_injective` (`K_v` Kummer-faithful), `mem_psiLGP_iff` (`Ψ^⊥_LGP = κ(μ_{2l})·γ^ℕ`), `isUnit_psiLGP_iff` (units = `κ(μ_{2l})`, at `V^bad`, Prop 3.5 (ii)(c) bracket), `perpUnits_norm_eq_one`, `Raw.splitPosRun_eq_perpAt`. **By construction:** `psiLGPEquiv_apply` (the iso is the Kummer map, `rfl`), surjectivity in `thm311_ii_b_psiLGP`. Raw output: datum (b') `Raw.splitPosRun` is now defined from `psiLGP` read through the inverse Kummer map (same set as before). `Thm311ii` gets three conjuncts: `thm311_ii_b_psiLGP` (bijection `Ψ⊥_FLGP ⥲ Ψ⊥_LGP`), `thm311_ii_b_psiLGP_units`, `thm311_ii_b_psiLGP_log` (roots-of-unity clause as `m` varies). **Gaps (precise):** the Gaussian element is **defined** as the Kummer class of `q_v^{j²}`, not computed from the theta class of `Π_v`, so (ii)(b) compares a monoid with its own Kummer image; towards the paper's algorithm only WP-B2c's `thetaClassAtV_evalPoint` exists, and what is missing is (1) base-point independence of the evaluated class (computed at base points `V'` over the evaluation point, not at `Vv D v`; `thetaClassV` needs `ThetaYddCompatV`), (2) evaluation sections at all labels (rational points over the evaluation points need an `N`-th root `u ∈ K_v` of `s_v^a·√−1`), (3) the `l`-th root (`Π_v` is `X̲_v`, not `X̿_v`: only `γ^{−ℓ}` is accessible), (4) `s_v` vs `q_v^ℓ` (agree up to sign, not formalised), (5) coefficients `Ẑ(1)` of `\bar{ℚ}_p` instead of the cyclotome of `Π_v`, and classes on `G_v`, not inflated to `Π_v` (surjectivity of `Π_v → G_v` at `V^bad` is debt H3). Not done: `∞Ψ⊥` (`ℚ_{≥0}`-exponents), `Ψ_LGP ⊇ Ψ⊥_LGP`, the multiplicative action on the packets (since WP-GAP7, #170: on the model summands, faithful, with its log-volume change; §3.2 row WP-GAP7), the Hodge theaters' own Gaussian monoids |
| the Gaussian element of `Ψ^⊥_LGP` from the theta class of `X̲_v` (WP-PSI2) | IUT III Prop 3.5 (i) (`references/iut3.txt` l.5833–6000); IUT II Cor 2.4 (ii)(c), Cor 2.5 (ii), Rem 2.5.1 (i), (ii) (`references/iut2.txt` l.4219–4250) | **Not a debt; no named hypothesis; no flagged hypothesis** (PR #112; `Multiradial/PsiLGPTheta.lean`, `MonoTheta/GaussThetaV.lean`). **Proved:** `qv_eq_qroot_pow` (Tate parameter of `X̲_v` from `D.localData.tateX` = `D.qroot^{2ℓ}`, by `TateStructure.t_eq` and the curve equality of `X̲_K → X_K`), `svSign_sq` (`s_v = ±q_v^ℓ`, sign not determined; gap (4) of WP-PSI), `kum_sv_zpow_neg_sq` (`κ(s_v^{−(j+1)²}) = (κ(±1)^{j+1}·gaussEt_j^ℓ)^{−1}`), generic `exists_kummer_pullback` (mod-`n` Kummer classes pulled back along a `K`-embedding `ψ : Q → Ω` are Kummer cocycles of any `n`-th root in `Ω`), **`thetaEvalKummer_kum`** / **`thetaEvalKummer_gaussEt`** / `thetaEvalKummer_zero`: for every label, level `m`, `u ∈ K_v^×` with `u^{2(m+1)} = s_v^a·i`, there is MR14's rational point `x` over `u` such that at every base point `V'` over `x`, for every `K_v`-embedding `ψ : \bar{ℚ}_p → Ω_v`, `n ∣ 2(m+1)` and representatives, WP-B2c's theta class `thetaClassAtV hv V' n` equals, up to a coboundary, on the Galois elements of `D_{V'}` fixing the levels, the pull-back along `ψ` of the mod-`n` reduction of `κ(s_v^{−a²}·Θ̈(i))`, i.e. at the label `j + 1` of `(κ(svSign)^{j+1}·gaussEt_j^ℓ)^{−1}·κ(Θ̈(i))`, at the label `0` of `κ(Θ̈(i))`. Proof: WP-B2c's `thetaClassFull_evalPoint` + Kummer theory; generic (`GaussThetaGeneric`), instantiated by one term. **Inputs:** WP-B2c's class (MR14's chosen system pulled back along `ι`; `K_v`, `X̲_v`, its Tate structure, `s_v`, base point `V'`), `gaussEt` (`K_v ⊆ \bar{ℚ}_p`, `l`, `D.qroot`), arbitrary `ψ`. **Remaining gaps (precise):** (1) base points: the comparison is in `Π^tp_{X̲_v}` at `V'`, not at `Π_v`'s base point `Vv D v`; a change of base point controlling the class on elements acting nontrivially on `μ_n` is not available (WP-F2 handles trivially acting elements; the class changes by the functional-equation factors of `Θ̈`); (2) only an open subgroup of `D_{V'}`, only mod `n ∣ 2(m+1)`: `gaussEt` is not *determined* by these statements (restriction to open subgroups is not injective on `H¹`; no uniqueness claimed); (3) rational points need `u ∈ K_v`; (4) only `gaussEt^{−ℓ}` (`X̲_v`, not `X̿_v`); (5) coefficients via `ψ`, not the cyclotome of `Π_v`; `D_{V'} → Gal(\bar{ℚ}_p/K_v)` (restriction along `ψ`) not identified with `piToG` (H3); (6) dividing out the label-`0` value `κ(Θ̈(i))` (IUT's normalisation) is not done: it needs a comparison of base points over different evaluation points (cf. (1)); (7) `ThetaEvalKummerG` omits the existence conjunct `∃ W ≤ x.A` (it treats the base points `V'` with `valX ≤ x.A`, vacuous if none). So `gaussEt` is still **defined** from `D.qroot`; `Ψ^⊥_LGP` is not yet computed from `Π_v` alone |
| the Gaussian element of `Ψ^⊥_LGP` from `Π_v`: base point and label-`0` normalisation (WP-PSI3) | IUT III Prop 3.5 (i) (`references/iut3.txt` l.5832–6000); IUT I Ex 4.4 (i) (`references/iut1.txt` l.6374–6420); IUT II Cor 2.4 (ii), Cor 2.5 (ii), (iii), Rem 2.5.1 (i) (`references/iut2.txt` l.3993–4240) | **Not a debt; no named hypothesis; at `Π_v` only the flagged compatibility of `thetaClassV`** (PR #117; `MonoTheta/ThetaEvalMove.lean`). **Proved:** `evalTriv_kummerMap_conj` (étale Kummer class at `c⁻¹hc` = at `h` if `c` fixes `μ_n` and the root); `evalTriv_thetaClassPull_conj`, **`evalTriv_thetaClassPull_moved`** (the theta class at `η⁻¹τη`, base point `V`, equals `thetaClassFull` at `τ`, base point `V'`, for a change of base point `η` whose étale transport has a lift `ê` fixing `μ_n`, the level `L(n−1)` and the chosen root of `η_{n−1}` — "adapted"); **`thetaClassPull_movedEval`** (at moved evaluation elements `γ` (`MovedEvalAt`, a definition) over MR14's point over the evaluation point labelled `a`, the class mod `j+1` is `σ(β)/β`, `σ = augT γ ∈ G_K`, `β^{j+1} = s^{−a²}·Θ̈(i)`: depends on `γ` only through its image in `G_K`); **`thetaClassPull_movedEval_div`** (label `a` vs label `0` with the same image `σ`: `θ(γ) = σ(β)/β·θ(γ₀)`, `β^{j+1} = s^{−a²}`: label-`0` value divided out); at `Π_v` (base point `Vv D v`, `P = piYddTemp hv`, class `thetaClassV`): **`ThetaGaussRatio` / `thetaGaussRatio_holds`** with `g = (svSign^{j+1}·(q_v^{(j+1)²})^ℓ)^{−1}` (Kummer class `(κ(±1)^{j+1}·gaussEt_j^ℓ)^{−1}`); `moved_mem_piYddTemp` (moved Galois elements fixing `√(x−e)` lie in `Ker(χ_v, ε_v)`, any `η`). **Inputs:** MR14's chosen system pulled back along `ι` (`K_v`, `X̲_v`, Tate structure, `s_v`, `O_v`, `Vv D v`); quantified over `η`, `ê`, `V'`, `τ`; `i`, `u`, `u₀` inputs. **Remaining (precise):** (1) existence of an ADAPTED change of base point — **closed by WP-PSI4** (next row) from the named debt `PivTempDense` (density); (2) that every `σ` (open subgroup) is the image of moved evaluation elements at both labels — **closed by WP-PSI4** (next row); (3) open subgroups / finite level / rational points as in WP-PSI2; (4) only `(q_v^{(j+1)²})^ℓ` (`X̲_v`, not `X̿_v`); (5) sign `svSign` undetermined (within `μ_{2l}`); (6) `σ ∈ Gal(k̄/K_v)` (target of `augTemp`) vs `gaussEt ∈ H¹(Gal(\bar{ℚ}_p/K_v), Ẑ(1))` — **written out by WP-PSI4** (`gaussKummer_eval`, next row; values at elements fixing `μ_{m+1}`); inflation H3 not used; (7) at `Π_v` the class needs the flagged compatibility (possibly false as formalised). **Gap (3) (rational points) of WP-PSI3 is not closed by WP-PSI4** (closed by WP-PSI5, row below) (the comparison is non-vacuous only where `i, u, u₀` exist: `ζ₈ ∈ K_v`, power condition) |
| WP-PSI3 gaps (1), (2): adapted changes of base point and surjectivity onto `σ` (WP-PSI4; gap (3) not closed: non-vacuous only if `i, u, u₀` exist, i.e. `ζ₈ ∈ K_v` and `u^{2(m+1)} = s_v^{j+1}·i`) | IUT III Prop 3.5 (i) (`references/iut3.txt` l.5832–6000); IUT I Ex 4.4 (i) (`references/iut1.txt` l.6374–6420); IUT II Cor 2.5 (ii) (`references/iut2.txt` l.4131–4200); density: [SemiAnbd] §6 (`references/semianbd.txt` l.3440–3447, citing [André] §4.5) | **One new named debt `PivTempDense`** (density of the image of tfg's `Π^tp_{V'}` in the étale group at finite level; published in [SemiAnbd] §6 for André's group; for tfg's model expected true, not verified, **possibly false as formalised**); pass-through of `PivCountable`, `PivGalSurj` (change of base point `nonempty_fibreIso_V`) and of `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`) (PR #121; `MonoTheta/DecompLift.lean`, `MonoTheta/ThetaEvalAdapted.lean`). **Proved:** `DecompLift.card_le_finrank`, `finite_span_residues` (residue-degree bound `f ≤ [F₂:F₁]` over a rational point, elementary), **`DecompLift.exists_decomp_lift`** (for a finite extension `F₂` of the function field of a `k`-rational point `A`: a finite `T ⊆ k̄` such that every `g ∈ G_k` fixing `T` lifts to a `k`-automorphism of `Ω` fixing `F₂` and stabilising `A`; from continuous-kummer-theory's `exists_decompositionMap_eq_of_fixes`); `transportPi_trans` (transport of `η ≫ α` is `tempToPi α · transport η`); `exists_transport_fix`, **`exists_adapted`** (from `TempDenseAt` — a definition, a statement — an ADAPTED change of base point exists: gap (1) of WP-PSI3); **`exists_decomp_tau`** (for MR14's rational point `x` of `L j` and a base point `V'` over it: every `g` in an open subgroup `Fix(T)` of `G_K` is the image of `τ ∈ D_{V'}` over `R_X̲` fixing `μ_{j+1}` and a prescribed finite set, with `φτφ⁻¹` fixing `L 0`, `L j`; O a complete DVR (`IsAdicComplete`); no hypothesis otherwise); **`exists_movedEvalAt`**, **`exists_movedEvalAt_pair`** (every `σ ∈ Fix(T)` is `augT` of moved evaluation elements over `x` and over `x₀` in any `P` containing the moved Galois elements fixing a finite set: gap (2)); **`thetaGaussRecoveredG_holds`** and at `Π_v` **`ThetaGaussRecovered` / `thetaGaussRecovered_holds`**: MR14's points `x`, `x₀` over the evaluation points labelled `j+1`, `0` and a finite `T ⊆ k̄` with: for every `σ ∈ G_{K_v}` fixing `T` there are moved evaluation elements `γ, γ₀ ∈ Π^tp_Ÿ̲ ⊆ Π_v` with `augTemp γ = augTemp γ₀ = σ`, and `θ(γ) = σ(β)/β·θ(γ₀)` for every `(m+1)`-th root `β` of `g = (svSign^{j+1}·(q_v^{(j+1)²})^ℓ)^{−1}` — the Kummer character of `g` on `Fix(T)` is computed from the theta class of `Π_v` (`ThetaGaussRecovered` is a definition; the theorem is the content). **Inputs:** as WP-PSI3; `exists_decomp_tau` uses `x` only through `x.A` and the rationality of `L j` at it, `V'` only through `φ(V') ≤ x.A`; `exists_adapted` only `η₀` and density at `V'`; at `Π_v` the finite set is `{gammaV hv}` (membership in `Π^tp_Ÿ̲` by `moved_mem_piYddTemp`). **Remaining (precise):** WP-PSI3 gap (3) rational points NOT closed by WP-PSI4 (closed by WP-PSI5, next row) (`thetaGaussRecovered_holds` is non-vacuous only when `i ∈ K_v`, `i² = −1`, `u, u₀` with `u^{2(m+1)} = s_v^{j+1}·i`, `u₀^{2(m+1)} = i` exist, which needs `ζ₈ ∈ K_v`); the debts `PivTempDense`, `PivCountable`, `PivGalSurj` and `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`); WP-PSI3's gaps (3) (rest), (4), (5), (7) unchanged (open subgroup `Fix(T)`, not explicit; level `m`; only `(q_v^{(j+1)²})^ℓ` (`X̲_v`); sign `svSign` undetermined). **Gap (6) written out:** `psi_evalTriv_kummer`, `psi_evalTriv_h1Proj` (generic) and **`gaussKummer_eval`** (proved): for every `K_v`-embedding `ψ : \bar{ℚ}_p → k̄` and `σ` fixing `μ_{m+1}`, the scalar `σ(β)/β` is `ψ` of the value at `σ|_{\bar{ℚ}_p}` (`resOf ψ σ`) of the mod-`(m+1)` reduction of `(κ(svSign)^{j+1}·gaussEt_j^ℓ)^{−1} ∈ H¹(Gal(\bar{ℚ}_p/K_v), Ẑ(1))` (values at elements acting trivially on `μ_{m+1}` only; inflation H3 not used) |
| WP-PSI5: points over finite extensions (removes WP-PSI4's `ζ₈ ∈ K_v`; the rational-point part of WP-PSI3 gap (3)) | IUT II Rem 1.4.1 (`references/iut2.txt` l.1520–1612: `(μ−)_Ÿ̈ ∈ Ÿ̈_k(k)` since `k ∋` a primitive `4l`-th root of unity); [EtTh] Prop 1.4 (iii) (`references/etth.txt` l.1072–1110: "if L is a finite extension of K̈, and y ∈ Ÿ̈(L) is a non-cuspidal point, then the restricted classes … are equal to the values … of Θ̈ … at y") | **Not a debt; no new named hypothesis.** Pass-through of `PivCountable`, `PivGalSurj`, `TempDenseV` (`PivTempDense` is proved from it since WP-VLINE, `pivTempDense_of_tempDenseV`; consumers `thetaGaussRecoveredExt_holds_of_tempDenseV`, `exists_thetaGaussRecoveredExt_of_tempDenseV`) and `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`) (PR #123). **Proved:** `algebraMap_tsum`, `TateParameter.bc`, `bc_tateCurve`, `bc_X`, `bc_Y`, `bc_theta`, `etaleTheta_bc`, `thetaLevel_bc` (the Tate curve, its coordinates, `Θ̈` and `f_N` commute with an isometric extension `K → K'`); `mapRing`, `evalTate_mapRing`, `poly_eq_zero_of_eval_bc` (an element of `K'[E_{q'}]` vanishing at the `K`-Tate points is `0`); **`evalTate_mapRing_thetaLevel`** (MR14's level function `F_N` has the values `f_N(u'^N)` at all `K'`-Tate points: comparison with `exists_levelData` over `K'` at the `K`-points); `exists_finiteExt_roots` (a complete finite extension containing given roots: adjoin in `K̄`, spectral norm — discharges the inputs `u, u₀`); `EtaleTheta/ThetaExtPoints.lean`: `evalCoverExt`, `exists_place_ext` (a place of `Ω` over a `K'`-point: centre = kernel of the evaluation), `LiesOverExt` (definition), `finResidues_ext`/`FinResidues` (residue field of the point finite over `K`), `isIntegral_of_finResidues`; **`thetaSys_evalPlaces`** (`ThetaExtPointsSys.lean`: at a place over `u' ∈ K'^×`, `u'^{2(j+1)} = s^a·i`, MR14's `ClassAtPoint` with value `s^{−a²}·Θ̈(i)`, by MR14's `classAt_place_mul`, which needs no rational point); `DecompLift.exists_decomp_lift_of_span`, `finite_span_residues_of_fin` (decomposition lifts over a point with finite residue field); `MonoTheta/ThetaEvalExt.lean`: `PlaceClass`, `MovedEvalAtPl` (definitions; `MovedEvalAt … x` is `MovedEvalAtPl … x.A` by definition), `thetaClassPull_movedEvalPl(_div)`, `exists_decomp_tauPl`, `exists_movedEvalAtPl(_pair)`, `ThetaGaussRecoveredPl`/`thetaGaussRecoveredPl_holds`, **`ThetaGaussRecoveredExtG`/`thetaGaussRecoveredExtG_holds`** (generic, no condition on roots of unity in `K`); at `Π_v` (`ThetaEvalExtV.lean`): **`ThetaGaussRecoveredExt`** (definition, a statement), **`thetaGaussRecoveredExt_holds`**, `exists_sqrt_neg_one_Kv`, **`exists_thetaGaussRecoveredExt`**: for every `v ∈ V^bad`, `j`, `m` there are `i ∈ K_v` (`i² = −1`), a complete finite `K'/K_v`, `u, u₀ ∈ K'^×` over the evaluation points labelled `j+1`, `0` at level `m`, places over them and a finite `T ⊆ k̄` such that for all `σ ∈ G_{K_v}` fixing `T` there are moved evaluation elements `γ, γ₀ ∈ Π^tp_Ÿ̲ ⊆ Π_v` with `augTemp γ = augTemp γ₀ = σ` and `θ(γ) = σ(β)/β·θ(γ₀)` for every `(m+1)`-th root `β` of `(svSign^{j+1}·(q_v^{(j+1)²})^ℓ)^{−1}`. **Inputs actually used:** a place enters only through itself, `K ⊆ A`, `PlaceClass`, `FinResidues`; `K'` only through the evaluation at `u'`. **Remaining (precise):** the debts `PivCountable`, `PivGalSurj`, `TempDenseV` and `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`); WP-PSI3's other gaps unchanged: only an open subgroup `Fix(T)` (not explicit; it now also fixes the residue field of the points) and level `m`; only `(q_v^{(j+1)²})^ℓ` (`X̲_v`, not `X̿_v`); the sign `svSign` undetermined; gap (6) as in WP-PSI4 (`gaussKummer_eval`). The points are points of MR14's finite levels `L_m` over `K'` (`u^{2(m+1)} = s_v^{j+1}·i ∈ K_v`), not IUT's `K_v`-rational point `(μ−)_Ÿ̈` itself (whose decomposition group is a section of all of `G_{K_v}`); the comparison is on `Fix(T)` only. |
| the Gaussian element of `Ψ⊥_LGP` against the theta class of `Π_v`, as a conjunct of `thm311` (WP-GAP) | IUT III Thm. 3.11 (i)(b), (ii)(b) (`references/iut3.txt` l.8964–8990, l.9095–9100); Prop. 3.5 (i), (ii)(c) (l.5832–6000) | **Not a debt; no new named hypothesis; `Phase1Hyp` unchanged** (PR #158; `MonoTheta/PsiGaussPiV.lean`). New **fourth conjunct of `Thm311i`**: `∀ v ∈ V^bad, ∀ j m, MonoTheta.PsiGaussFromPiV hv j m`, proved by `MonoTheta.psiGaussFromPiV` from `Phase1StripHyp.pivCountable`, `Phase1StripHyp.pivGalSurj` (both derived from `Phase1StripHyp`), with `TempDenseV` from `tempDenseV_of_piv` (WP-TED) and `ThetaYddCompatV` from `thetaYddCompatV` (WP-YDD). **Proved:** WP-PSI5's `exists_thetaGaussRecoveredExt_of_tempDenseV` combined with WP-PSI4's `gaussKummer_eval`, `β` eliminated (`exists_kbar_root`; generic `thetaGaussValuedPl_of_recovered`, `thetaGaussValuedExtG_of_recovered`, formal substitution). Statement: there are `i ∈ K_v` (`i² = −1`), a complete finite `K'/K_v`, points over the evaluation points labelled `j+1`, `0` at level `m`, places over them and a finite `T ⊆ k̄` such that for every `σ ∈ G_{K_v}` fixing `T` there are moved evaluation elements `γ, γ₀ ∈ Π^tp_Ÿ̲ ⊆ Π_v` with `augTemp γ = augTemp γ₀ = σ`, and, if `σ` fixes `μ_{m+1}`, for **every** `K_v`-embedding `ψ : \bar{ℚ}_p → k̄`: `θ(γ) = gaussValPiV hv j m ψ σ · θ(γ₀)`, `θ = thetaClassV hv (m+1)`, `gaussValPiV` (a **definition**) = `ψ` of the value at `resOf ψ σ` of the mod-`(m+1)` reduction of `(κ(svSign)^{j+1}·gaussEt_j^ℓ)^{−1}`. **Inputs actually used:** the theta side depends on `Π_v` through MR14's chosen theta system of `X̲_v` (`K_v`, Tate structure, `s_v`, `O_v`, base point `Vv D v`); the Gaussian side on `D.qroot`, `l`, the quantified `ψ` (`svSign = s_v·q_v^{-ℓ}` is theta-side data: by the proved `kum_sv_zpow_neg_sq` the right-hand side is `κ(s_v^{-(j+1)²})` mod `m+1`, linked to `gaussEt` by the proved `s_v² = q_v^{2ℓ}`, `qv_eq_qroot_pow`). **What it is not:** `gaussEt` is still **defined** from `D.qroot`; this conjunct is a consistency between the theta class and `gaussEt` through that identity (not fully independent constructions), not a computation of `Ψ⊥_LGP` from `Π_v`. **Remaining (precise):** only `gaussEt^ℓ` (`X̲_v`, not `X̿_v`), sign `svSign` undetermined; only on `Fix(T) ∩ Fix(μ_{m+1})`, mod `m+1` (does not determine `gaussEt`: restriction to open subgroups is not injective on `H¹`); points of MR14's finite levels over `K'`, not `(μ−)_Ÿ̈`; `G_{K_v}` compared with `Gal(\bar{ℚ}_p/K_v)` through `ψ`, not `piToG` |
| the torsion and `×μ` parts of `∞Ψ_env` at `V^bad`, as a conjunct of `thm311` (WP-GAP2) | IUT III Thm. 3.11 (iii)(c) (`references/iut3.txt` l.9220–9240), via (cR) of Cor. 2.3 (l.4077) = (av)–(dv) of Thm. 2.2 (ii); (bv) (l.3746–3750: "`Πμ(M^Θ_∗(†D>,v)) ⊗ Q/Z` […], relative to the natural isomorphism `Πμ(M^Θ_∗(†D>,v)) ⊗ Q/Z ⥲ ∞Ψ_env(†D>)^μ_v` of [IUTchII], Remark 1.5.2"); the `×μ`-Kummer isomorphisms of the diagram of Thm. 2.2 (ii) (l.3690–3712) | **Not a debt; no new named hypothesis; `Phase1Hyp` unchanged** (PR #160; `Kummer/Thm311iiicTors.lean`). New conjunct `Kummer.Thm311iiicTorsV hv hY` of the `V^bad` part of `Thm311iii` (beside `Thm311iiicV`, `FrobRowV`), proved by `Kummer.thm311iiicTorsV` from `h.1.pivCountable`, `h.1.pivGalSurj`. **Proved:** `∞Ψ^μ_env = kumV(μ(K_v))` (`infPsiTors_eq_map_kumV`: WP-F2's `infPsiTors_eq'` + WP-KUMINJ's `kumV_injective` + generic `torsionOf_map_of_injective`); `kumXmuV a = 1 ↔ a ∈ μ(K_v)` (`kumXmuV_eq_one_iff`, generic `xmuOfHom_eq_one_iff`). **Formal given these:** `torsKumV : μ(K_v) ≃* ∞Ψ^μ_env`, `kumXmuVEquiv : O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env` (equal to the Kummer maps on elements, by definition). **Inputs actually used:** WP-iii3's `infPsiEnv` (depends on `Π_v` with its Galois presentation, `Π_Ÿ̲`, `K_v ⊆ Ω`, chosen roots, MR14's chosen theta system pulled back along `ι`). **What it is not:** (bv) itself — the paper's torsion is `Πμ ⊗ Q/Z` (all roots of unity) on the direct limit over the open `J ⊆ Π_v`, not formed; at `J = Π_v` the torsion is only `μ(K_v)`; `Πμ` of the environments is not used; not the vertical Kummer isomorphisms of Thm. 2.2 (ii) (the source is `O^×_{K_v}/μ`, not a Frobenius-like monoid of a Hodge theater); no comparison with `Ψ^ss_cns(†F⊢_△)^{×μ}_v`. **Remaining (precise):** the direct limit over `J`; cyclotomic rigidity `EtThCor219Cyc` (reduced to the possibly false `DivLineGenV`); (dv) (evaluation sections of the genuine `Π_v` into `Π_Ÿ̲`, at the fixed base point) |
| the Kummer map `∞Ψ^{×μ}_env → Ψ^ss_cns(†D⊢_△)^{×μ}_v = O^{×μ}(G_v)` at `V^bad`, as a conjunct of `thm311` (WP-GAP3) | IUT III Thm. 3.11 (iii)(c) (`references/iut3.txt` l.9220–9240) via the diagram of Thm. 2.2 (ii) (l.3690–3712): "the final upper horizontal arrow is the poly-isomorphism determined by composing the isomorphism determined by the inverse of the second displayed natural isomorphism of Proposition 2.1, (vi), with the poly-automorphism of `Ψ^ss_cns(†D⊢_△)^{×μ}_v` induced by the full poly-automorphism of the `D⊢`-prime-strip `†D⊢_△`" (l.3727–3732) | **Not a debt; no new named hypothesis; `Phase1Hyp` unchanged** (PR #162; `Kummer/Thm311iiicCns.lean`). New conjunct `Kummer.Thm311iiicCnsV hv hY` of the `V^bad` part of `Thm311iii` (beside `Thm311iiicV`, `FrobRowV`, `Thm311iiicTorsV`), proved by `Kummer.thm311iiicCnsV` from `h.1.pivCountable`, `h.1.pivGalSurj`. It says: there is `κ : ∞Ψ^{×μ}_env →* O^{×μ}(G_v)` with (1) `κ (kumXmuV a) = kumUnits v (unitOfKv v a)` for `a ∈ O^×_{K_v}` (**by definition** of `cnsKumV`; it **determines** `κ`, since `kumXmuV` is surjective, and its existence needs WP-GAP2's `ker kumXmuV = μ(K_v)`); (2) `κ` injective (**proved**, `cnsKumV_injective`; content: WP-GAP2's kernel, injectivity of `ι` and of `kumUnits`); (3) `range κ = latticeG G_v ⊤`, the image of `O^×(G_v)` in `O^{×μ}(G_v)`, built from the topological group `G_v` alone (**proved**, `range_cnsKumV`, from `range_cnsKv`: WP-A1's local class field theory `mem_latticeG_iff_fixed`, Galois descent `fixed_top_iff`, `nrm_map`, `hball_auto`); (4) the image is fixed by the inner automorphisms of `G_v` (**formal** from (3), `oxMuMap_inner_of_mem`). **Inputs actually used:** WP-iii3's `infPsiEnv` (as in row WP-GAP2), WP-K's `kumUnits v` (depends on `v` only), the chosen embedding `ι = iotaV v : K_v → \bar{ℚ}_p` (`IsAlgClosed.lift`), with `G_v = Gal(\bar{ℚ}_p/ι K_v)` by definition. **What it is not:** not the group-theoretic arrow of Prop. 2.1 (vi) (`κ` is built through the field `K_v`; the group `G_{K_v}` of the Galois presentation of `Π_v`, through which `kumV` is defined, is **not** compared with `G_v`, nor `Π_v → G_{K_v}` with `piToG`); not onto `O^{×μ}(G_v)` (only onto the lattice of `G_v`: the direct limit over `J` is not formed); one map, not the poly-isomorphism (the poly-part is the formal last clause of `Thm311iiicV`, for which `κ` now provides an explicit injective `φ`); no Frobenius-like lower row. **Remaining (precise):** the direct limit over `J` (item 2 of §6.x), which would extend `κ` to an isomorphism onto `O^{×μ}(G_v)`; the group-theoretic construction from `Π_v ↠ G_v`; cyclotomic rigidity; (dv) |
| the direct limit over `J` of the torsion of `∞Ψ_env` at `V^bad` ((bv) beyond `J = Π_v`), as a conjunct of `thm311` (WP-GAPJ) | IUT III Thm. 3.11 (iii)(c) (`references/iut3.txt` l.9220–9240) via (cR) of Cor. 2.3 (l.4077) = (av)–(dv) of Thm. 2.2 (ii); (bv) (l.3746–3750: "`Πμ(M^Θ_∗(†D>,v)) ⊗ Q/Z` […], relative to the natural isomorphism `Πμ(M^Θ_∗(†D>,v)) ⊗ Q/Z ⥲ ∞Ψ_env(†D>)^μ_v` of [IUTchII], Remark 1.5.2") | **Not a debt; no new named hypothesis; `Phase1Hyp` unchanged** (PR #164; `MonoTheta/KummerLevel.lean` generic, `Kummer/Thm311iiicLim.lean`). New conjunct `Kummer.Thm311iiicLimV hv hY` of the `V^bad` part of `Thm311iii` (beside `Thm311iiicV`, `FrobRowV`, `Thm311iiicTorsV`, `Thm311iiicCnsV`), proved by `Kummer.thm311iiicLimV` from `h.1.pivCountable`, `h.1.pivGalSurj`. **Construction (generic, parametrised by the level):** for `L/K_v` finite in `Ω`: `G_L ⊆ G_{K_v}` ≅ `Gal(k̄/L)`, `J_L = aug⁻¹(G_L) ⊆ Π_v`, `Π_Ÿ̲ ∩ J_L`, `J_L → G_L`, Kummer map `kum_L` of `L` (chosen roots; classes independent), `M^×_TM(J_L) = kum_L(O^×_L)`, `∞θ` restricted to `J_L`, `∞Ψ_env(J_L) = M^×_TM(J_L)·∞θ(J_L)^ℕ`, restriction maps, Mathlib `DirectLimit` of the torsion subgroups. **Proved:** `∞Ψ^μ_env(J_L) = kum_L(μ(L))`, `kum_L` injective (WP-F2's geometric nontriviality and WP-KUMINJ's `kumHom_injective`, restricted to `J_L`); restriction `Π_v ⊇ J_L ⊇ J_{L'}` compatible with the Kummer classes and the torsion; `lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)` (**all** roots of unity), the class of `kum_L ζ` going to `ζ`. **By construction:** `∞θ(J_L)` = restriction of `∞θ_env`. **Inputs actually used:** those of WP-iii3's `infPsiEnv` (`Π_v` with its Galois presentation, `Π_Ÿ̲`, `K_v ⊆ Ω`, MR14's chosen theta system pulled back along `ι`) plus chosen roots at each level. **What it is not:** all open `J` (only the `J_L = aug⁻¹(G_L)`, which contain `ker aug`; a general `J` lies in `J_{K_J}`, not compared); `Πμ ⊗ Q/Z` (the source is `μ(Ω)`, field side; no cyclotomic rigidity); only torsion is passed to the limit. **Remaining (precise):** the limit of the whole `∞Ψ_env(J)` and of the `×μ`-parts, the extension of WP-GAP3's `κ` to an isomorphism onto `O^{×μ}(G_v)` (needs the lattice computation of WP-GAP3 for every open subgroup of `G_v`, with `ι` extended to `k̄`), general open `J`, cyclotomic rigidity `EtThCor219Cyc`, (dv) |
| cyclotomic rigidity at the theta class of `Π_v` (`v ∈ V^bad`), as a conjunct of `thm311` (WP-CYCR) | IUT III Thm. 3.11 (iii)(c) (`references/iut3.txt` l.9220–9240) via (cv) of Thm. 2.2 (ii) and Rem. 2.2.1 (i) (l.3771–3785: the projective system of mono-theta environments "allows the reconstruction of the mono-theta-theoretic cyclotomic rigidity isomorphism `(l · Δ_Θ) ⥲ Π_μ` […] — i.e., not just the `Ẑ^×`-orbit of this isomorphism!"); [EtTh] Cor. 2.19 (i) (`references/etth.txt` l.3384–3410, "(Cyclotomic Rigidity)") | **No new debt line for a mathematical statement; one new bundle line `Phase1HypCyc`; `Phase1Hyp` unchanged** (PR #166; `Kummer/Thm311iiicCyc.lean`). New conjunct `Kummer.Thm311iiicCycV hv hY` of the `V^bad` part of `Thm311iii` (7th, beside `Thm311iiicV`, `FrobRowV`, `Thm311iiicTorsV`, `Thm311iiicCnsV`, `Thm311iiicLimV`, `Thm311iiicXmuLimV`): the **implication** `NikolovSegalLCSClosed.{0} → TempSlimPiX (at X̲_v) → DeltaXTwoGenEtV D v → ∀ N ≥ 1, EtThCor219Cyc hv N (thetaClassV hv N hY)`, proved by `Kummer.thm311iiicCycV` from `h.1.pivCountable`, `h.1.pivGalSurj` (a pass-through of WP-DOV's `MonoTheta.etThCor219Cyc_thetaClassV_of_pi`, i.e. WP-CYC's reduction `etThCor219Cyc_thetaClassV_of`, WP-TCT/WP-DLO's `thetaCommTempV_of_decomp`, WP-DOV's `decompOrdV`). `Phase1HypCyc D` (in `Thm311.lean`) bundles the three antecedents for all `v ∈ V^bad`; `thm311_cyc` is the unconditional form under `Phase1Hyp D ∧ Phase1HypCyc D`. **Why an implication, not new conjuncts of `Phase1Hyp`:** `DeltaXTwoGenEtV` is **not a verbatim published statement** ([SGA1] XIII Cor. 2.12 is about `π₁(E_v ⊗ K̄_v ∖ O)`; the statement is about the étale `π₁` of `Spec R_{K̄_v}`, `R` the coordinate ring of the base change of `DGXv D v`, and that identification is not formalised; SGA1 numbering unchecked); `NikolovSegalLCSClosed` is checked only against the arXiv abstract; `TempSlimPiX` is [SemiAnbd] Ex. 3.10 for tfg's `temperedPi1` (identified with André's group by tfg's proved Theorem A). Only this conjunct uses them, so adding them to `Phase1Hyp` would make all of `thm311` conditional on a non-verbatim input. **Vacuous** if an antecedent fails (`DeltaXTwoGenEtV` expected true, not proved). **The conclusion is substantive** (all environments `M ≅ envD hv N x` and input subgroups matching `thetaLV`, `thetaKV`, `Δ_Y̲`: the algorithmic relation `IsCyc` (the paper's isomorphism of cyclotomes) is `s^alg(l) ↦ x(l)⁻¹`), not by definition. **Inputs actually used:** `Π_v` with its Galois presentation, `thetaLV`, `thetaKV`, the theta class `thetaClassV` (MR14's chosen theta system pulled back along `ι`), `envD`; through WP-DOV the Gauss point `Vg` and the `h_N` (choices; the statement does not depend on them). **Model caveat** (`EtThCor219Cyc` docstring): the inserted class is `η̈^Θ`, not its `ℓ`-th root (IUT I Def. 3.1 (e)), so the pairing `l·Δ_Θ ⊗ ℤ/N → μ_N` is `ℓ` times an isomorphism, degenerate for `ℓ ∣ N`. **What it is not:** the reconstruction of `Π_μ` and `(l·Δ_Θ) ⥲ Π_μ` from an abstract projective system; compatibility over `N` ([EtTh] Cor. 2.19 (ii), discrete rigidity); no upgrade of WP-GAPJ's `μ(Ω)` to `Πμ ⊗ Q/Z` and no relation of the Kummer classes' `μ` with a cyclotome of `Π_v` (**not feasible now**: by the model caveat the pairing at `η̈^Θ` does not identify `μ_N(Ω_v)` with a cyclotome of `Π_v` for `ℓ ∣ N`; for `ℓ ∤ N` the surjectivity of the pairing (Weil pairing) and the compatibility over `N` are not formalised). **Remaining (precise):** the `ℓ`-th root of the theta class (the curve `X̿_v`), discrete rigidity over `N`, the surjectivity of the pairing, then `Πμ ⊗ Q/Z ≅ lim_L ∞Ψ^μ_env(J_L)` |
| the direct limit over `J` of the `×μ`-part of `∞Ψ_env` at `V^bad`, and WP-GAP3's `κ` extended to an isomorphism onto `O^{×μ}(G_v)` (WP-GAP4) | IUT III Thm. 3.11 (iii)(c) (`references/iut3.txt` l.9220–9240) via the diagram of Thm. 2.2 (ii) (l.3690–3712): "the final upper horizontal arrow is the poly-isomorphism determined by composing the isomorphism determined by the inverse of the second displayed natural isomorphism of Proposition 2.1, (vi), with the poly-automorphism of `Ψ^ss_cns(†D⊢_△)^{×μ}_v` induced by the full poly-automorphism of the `D⊢`-prime-strip `†D⊢_△`" (l.3727–3732) | **Not a debt; no new named hypothesis; `Phase1Hyp` unchanged** (PR #165; `Kummer/Thm311iiicXmuLim.lean`, generic part in the same file). New conjunct `Kummer.Thm311iiicXmuLimV hv hY` of the `V^bad` part of `Thm311iii` (sixth, beside `Thm311iiicV`, `FrobRowV`, `Thm311iiicTorsV`, `Thm311iiicCnsV`, `Thm311iiicLimV`), proved by `Kummer.thm311iiicXmuLimV` from `h.1.pivCountable`, `h.1.pivGalSurj`. **Construction (generic):** on WP-GAPJ's levels `J_L = aug⁻¹(G_L)`: `∞Ψ^{×μ}_env(J_L) = (envL)^×/(envL)^μ`, the `×μ`-Kummer map `kumXmuL : O^×_L → ∞Ψ^{×μ}_env(J_L)`, restriction maps (also from `J = Π_v`), Mathlib `DirectLimit`; `τ = extIota : k̄ ≃+* \bar{ℚ}_p` extending `ι = iotaV v` (a **choice**, `IsAlgClosure.equiv`); `O^×_L → O^×_{\bar{ℚ}_p}`, `a ↦ τ a`. **Proved:** `kumXmuL` surjective (`θ|_{J_L}` adds no units) with kernel `μ(L)` (`kumL_injective`) at every level; restriction compatible with the `×μ`-Kummer classes; `y ∈ k̄` is integral over `O_{K_v}` iff `‖τ y‖ ≤ 1` (spectral norm; `nrm_le_one_of_monic_root`, `nrm_le_one_iff_coeff`, lift of the minimal polynomial to `ℤ_p[X]`); every norm-one unit of `\bar{ℚ}_p` is `τ a` for `a ∈ O^×_L`, `L = K_v(τ⁻¹u)`; hence `lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}_{\bar{ℚ}_p}` and, with WP-A1's `oxMuGalEquiv` (local class field theory), `Λ : lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}(G_v)`; `Λ` sends the restriction to any `J_L` of `kumXmuV a` to `cnsKv a = κ(kumXmuV a)` (`Λ` extends WP-GAP3's `κ`). **By definition:** `Λ [kumXmuL a] = [τ a]` under `oxMuGalEquiv` (this determines `Λ`). **Inputs actually used:** those of WP-GAPJ's system (`Π_v` with its Galois presentation, `Π_Ÿ̲`, `K_v ⊆ Ω`, MR14's chosen theta system, chosen roots), the chosen `ι`, the chosen extension `τ`, and `G_v = Gal(\bar{ℚ}_p/ι K_v)`. **What it is not:** all open `J` (only the `J_L`); the group-theoretic arrow of Prop. 2.1 (vi) (built through the fields `L` and `τ`; `G_{K_v}` of `Π_v` not compared with `G_v`, the levels `J_L` not compared with the open subgroups of `G_v`: that level `L` maps onto the lattice of `Gal(\bar{ℚ}_p/τ L)` is not stated); `Λ` depends on `τ`; one isomorphism, not the poly-isomorphism; the theta part of `∞Ψ_env(J_L)` is not passed to the limit; no Frobenius-like lower row. **Remaining (precise):** general open `J`, the group-theoretic construction from `Π_v ↠ G_v`, the limit of the whole `∞Ψ_env(J)`, cyclotomic rigidity `EtThCor219Cyc`, (dv) |
| Prop. 3.9 (iv)(b) for every Borel region of the packets in coordinates, as a conjunct of `thm311` (WP-GAP5) | IUT III Thm. 3.11 (ii) (`references/iut3.txt` l.9162–9165: "as one varies `m ∈ ℤ`, the isomorphisms of (a) are [precisely!] compatible, relative to the log-links of the `n`-th column […], with the respective log-volumes [cf. Proposition 3.9, (iv)]"); Prop. 3.9 (iv)(b) (l.6750–6756); Rem. 3.9.4 (v) (l.7263–7307: "the measure space `k_{i_A}` may be regarded as a product measure space of [finite extensions of] "`k`" as in (iii), (iv), so one may extend (iii), (iv) to `k_{i_A}` by applying (iii), (iv) to each factor of this product measure space") | **Not a debt; no new named hypothesis; `Phase1Hyp` unchanged** (PR #167; `Kummer/PacketLogLinkBorel.lean`). New conjunct of `Thm311ii` (the **last**, (ii).17, so that the numbering of the others is unchanged), `Kummer.thm311_ii_a_packetLogLinkBorel`, proved by `Kummer.packetVol_logLink_borel` **without any input from `Phase1Hyp`**. **Proved:** for every `F`-prime-strip `P`, capsule `j`, summand `c`, label `α` (`v = c α`), every `ℚ_p`-linear `Φ : K_v^σ ≅ ⊗_t K_{c t}` and **every Borel set `B ⊆ K_v^σ` of `σ`-tuples of deep units** `{‖x − 1‖ ≤ ‖2p‖}`: the log-link of `P` maps every coordinate `x_i` of `x ∈ B` to `ι(log x_i)` (WP-L), and the packet log-volumes at `Prc(n,∘D⊢_T)` of the Kummer images of regions with summand projections `Φ(Log B)`, `Φ(B)` agree (`Log` = `log` in every coordinate). Generic inputs: `LogLink.measure_pi_image_of_isometryOn` (new: a coordinatewise isometry `closedBall a ρ → closedBall b ρ` preserves the product measure of every Borel subset; from WP-L's `map_restrict_eq_of_isometryOn`, Mathlib's `Measure.pi_map_pi`, `Measure.restrict_pi_pi`, Lusin–Souslin), `LogShell.componentVol_image_congr_pi` (from WP-P39b's `piMeasure_eq`, uniqueness of Haar measure). WP-P39b's conjunct (ii).6 is the case `B = ∏ A_i`; the new one is not a formal consequence of it (the product measure of a non-rectangular `B` is not a product of one-factor measures). Since `Φ` is bijective, the regions `Φ(B)` are all Borel regions of the packet inside `Φ(U^σ)` (`U` the deep units). **Inputs actually used:** the concrete packet `T` (number field, places `c t ∣ p`), `Φ`, `kumPacket` (the identity on each factor **by construction**, WP-ii), WP-L's `logLinkUnits` at `v` (**by definition** independent of the strip). **What it is not:** it holds for every `F`-prime-strip alike, so it does not distinguish the vertices of a column; `Φ` is quantified, not canonical, and the log-link acts on `Φ(B)` through `Φ ∘ Log ∘ Φ⁻¹`; regions meeting the non-deep units (e.g. the whole log-shell, where `log` is not injective) are not covered; `R^ss` is not formalised; nothing at `V^arc`. **Remaining (precise):** item 5's `V^arc` part (the surjections "↠" of (Ind3)), `R^ss`, regions outside `Φ(U^σ)` |
| (Ind3) at `V^arc`: the surjections "↠" of Prop. 3.5 (ii)(b), as a conjunct of `thm311` (WP-GAP6) | IUT III Thm. 3.11 (ii) (`references/iut3.txt` l.9150–9157: "certain natural inclusions '⊆' at `v_ℚ ∈ V^non_ℚ` and certain natural surjections '↠' at `v_ℚ ∈ V^arc_ℚ` — cf. Proposition 3.5, (ii), (a), (b)"); Prop. 3.5 (ii)(b) (l.5926–5945: "a closed ball as in (2) contains, for each `m′ ≥ 1`, a subset that surjects, via the `m′`-th iterate of the log-link of the `n`-th column […], onto the subset of the group of units `(Ψ_cns(n,m−m′F≻)_{|t|})^×_v` on which this iterate is defined"); Def. 1.1 (ii) (l.1372–1420, `exp` as the universal covering) | **Not a debt; no new named hypothesis; `Phase1Hyp` unchanged** (`Kummer/ArcUpperSemi.lean`). New conjunct of `Thm311ii` (the **last**, (ii).18), `Kummer.ArcUpperSemiArc D n`, proved by `Kummer.arcUpperSemiArc` **without any input from `Phase1Hyp`**. **Proved:** (1) for every `m′ ≥ 1`, `exp^[m′]` maps the points `z` of the closed ball of radius `π` with `ArcChain m′ z` (every `exp^[i] z`, `1 ≤ i ≤ m′`, a unit) **onto** `arcIterDom m′ = exp^[m′] '' {z | ArcChain m′ z}` (the units on which the `m′`-th iterate, as a correspondence that only concerns units, is defined); content: the last logarithm can be taken principal, `‖log u‖ ≤ π` for `‖u‖ = 1`; (2) `arcIterDom 1` = unit circle, `arcIterDom 2 = {exp(±i)}`, `arcIterDom m′ = ∅` for `m′ ≥ 3` (`Re exp(±i) = cos 1 ≠ 0`): the paper's clause is **vacuous for `m′ ≥ 3`** (the paper does not say so); (3) (1) for the Kummer readings (`LogLink.kummerRead`, any `ψ`) of the units of the arc constituent at `v` of the strip with label `t` of `ht D (n, m − m′)`; (4) in the coordinates `z/π` of the genuine archimedean packets of `Prc(n,∘D⊢_T)`, every `⊗_t x_t/π` with `x_t` at one place and `|x_t| ≤ π` (units; points of the `π`-balls) lies in the datum `Raw.arcIntegralRun` (tensor-norm computation, `norm_arcTprod`). **Inputs actually used:** Mathlib's `Complex.exp`/`Complex.log`, WP-MR26's `kummerRead` (only through its value in `ℂ`), WP-ARC's `arcTprod`, WP-RAW4's `arcIntegralAt`. **What it is not:** the iterates are the `ℂ`-reading `exp^[m′]`, not built from elements of WP-Λ's vertical arrows (the universal covering of the units of `A_{†D_v}` is not constructed), so the vertices `(n, m)`, `(n, m − m′)` are not compared; the Kummer isomorphism at `V^arc` from the `F`-strips to the packets is not constructed ((4) is for complex numbers of absolute value `≤ π`); it holds for every `F`-strip alike (every vertex carries the same Hodge theater by definition); stable under the change of reading (complex conjugation), which is why it does not depend on `ψ`. **Remaining (precise):** the log-link iterates at `V^arc` on the genuine strips (universal covering of the units), the Kummer isomorphism of (i) at `V^arc`, log-volumes at `V^arc` as `m` varies (Rem. 3.9.4 (vi)), `R^ss` |
| The multiplicative action of `Ψ⊥_LGP` on the packets, as a conjunct of `thm311` (WP-GAP7) | IUT III Thm. 3.11 (i)(b) (`references/iut3.txt` l.8964–8990: "the splitting monoid `Ψ⊥_LGP(n,◦HT^{D-Θ±ellNF})_v` […] which we regard — via the natural poly-isomorphisms […] — as a subset of `∏_{j ∈ F*_l} I^ℚ(S±_{j+1,j}; n,◦D⊢_v)` equipped with a(n) [multiplicative] action on `∏_{j ∈ F*_l} I^ℚ(S±_{j+1,j}; n,◦D⊢_v)`"); Prop. 3.4 (l.5809–5817: "the component labeled `j` […] is a subset of `I^ℚ(S±_{j+1,j}; ‡F_v)` […] that acts multiplicatively on `I^ℚ(S±_{j+1,j}; ‡F_v)`"); Prop. 3.2 (l.5489–5530, the summand `log(A,αD⊢_v)`) | **Not a debt; no new named hypothesis; `Phase1Hyp` unchanged** (PR #170; `Kummer/PsiLGPAction.lean`). New conjunct of `Thm311i` (the **last**, (i).5), `∀ p j c, Kummer.PsiLGPActV j c`, proved by `Kummer.psiLGPActV` **without any input from `Phase1Hyp`**. **By construction:** the action `Kummer.psiLGPAct j c : Ψ⊥_LGP(v) →* (⊗_t K_{c t})^×` (`c : Fin (j+2) → V_p` a place over `p` for every label of the capsule `S±_{j+2}`, `v = c (j+1)`): the `j`-th component (label `j+1`) read back in `K_v^×` through the inverse Kummer isomorphism `PsiLGP.psiLGPEquiv`, placed in the factor labelled `j+1` (`psiLGPAct_psiLGPEquiv`); this is the paper's "regard as a subset […] equipped with a multiplicative action", not a result. **Proved** at `v ∈ V^bad`: (1) the action is faithful (`psiLGPAct_injective`: one component `ζ·q_v^{N(j+1)²}` determines `ζ`, `N` since `‖q_v‖ < 1`; the factor inclusion into the nonzero ring `⊗_t K_{c t}` is injective); (2) for `y = κ(ζ)·γ^N` and every region `X` of positive finite Haar measure, `μ^log(y·X) = μ^log(X) − N·(j+1)²·ord_p(q_v)·log p` (`componentVol_psiLGPAct_smul`; Haar modulus `LocalConstruct.componentVol_units_smul` and IUT IV Prop. 1.4, `componentVol_prod_incl_smul_integral`); (3) `ord_p(q_v) > 0`; (4) `y` is a unit iff its action preserves the integral structure `(R_I)^∼` of the summand (`isUnit_iff_smul_integral`; also iff it preserves the log-volume of one region, `isUnit_iff_componentVol`). **Inputs actually used:** `K_v`, `ι`, `l`, `D.qroot` at `v` (through `PsiLGP.psiLGP`), the completions `K_{c t}`; no Hodge theater, strip or vertex. **What it is not:** the action on the mono-analytic `I^ℚ(S±_{j+1,j}; n,◦D⊢_v)` of `D⊢`-prime-strips (the summand is the model `⊗_t K_{c t}`, the coordinates in which `packetVol` measures, WP-A3's `packetVol_eq`); the log-shell integral structure of Prop. 3.2 (ii) (the integral structure used is the maximal order, the normalisation of `componentVol`); (Ind2)-equivariance; `Ψ⊥_LGP` computed from `Π_v` (`γ` still **defined** from `D.qroot`; the volume formula is about that `q_v`); `∞Ψ⊥`. **Remaining (precise):** the action through the raw output's identifications `TensorPacket.modelEquiv`, the log-shell integral structure, the computation of `Ψ⊥_LGP` from `Π_v` (item 1, (dv)) |
| Thm 3.11 (ii) (WP-ii) | IUT III Thm 3.11 (ii); Prop 3.5 (ii)(a), (c); 3.9 (ii); 3.10 (ii) | **Not a debt; no named hypothesis** (`Kummer/Thm311ii.lean`, PR #87). **Proved** for the raw output at `Prc(n,∘D⊢_T)` and the column `m ↦ ht D (n, m)`: (a) tensor-packet form of Prop 3.5 (ii)(a). The Kummer image of the `ℤ_p`-span of tensors of units and log-iterates lies in `I(Prc_j)_p = Raw.integralRun` for every `m`, which is the (Ind3) `⊆` at `V^non` (`thm311_ii_a_packet`). (a) Prop 3.9 (ii) for `kumPacket` (`thm311_ii_a_vol`). (b) The log-link kills exactly the roots of unity among the units (`thm311_ii_b_log`). (c) Prop 3.10 (ii) for the datum (c) (`thm311_ii_c_nonInterference`) and the log-Kummer clause (`thm311_ii_c_logKummer`). **By construction:** `kumPacket` is the identity on each factor `K_v`. The Frobenius-like region does not depend on the vertex (WP-K `frobRegion_eq`). `thm311_ii_a_logVol` restates WP-L. **Not done:** `Ψ^⊥` and (b) itself, `V^arc`, Prop 3.9 (iv) for packets with ≥ 2 labels beyond product regions (one-label packets: WP-P39 row; product regions and (iv)(a) on the realified product: WP-P39b row), the Frobenioids of (c), and the non-compatibility of `M_mod` (§4 WP-ii) |
| `Aut_+(D_v)`, `D-Θ^±`-, `D-Θ`-bridges (WP-H2e) | IUT I Def 6.1 (iii), 6.4, 4.6 (ii), Prop 6.7 | **partly done, PR #75** (§4 WP-H2e): `Aut_+` from local `±`-labels at the genuine `Π_v` (separation proved at `V^good` only; labels from the Galois model, not group-theoretic); bridges by transport of the model (`nonempty_iso` by construction); Prop 6.7: construction `toTheta`, constituents computed at `V^good` (full poly-isos); `†D_≻ = †D_0`, well-definedness, functoriality not done; at `V^bad` the evaluation sections are an input (`SectionFamily`), not constructed. No new named debt |
| Kummer isomorphisms `kumRegion`, `kumSplit`, `kumMOD` (WP-K) | IUT II Cor 4.6 (i)–(iii), 4.8 (ii); IUT III Prop 3.5 (i), (ii), 3.10 (i) | **No new named hypothesis** (PR #83). Proved: `kummer_image_kumRegionV` (Prop 3.5 (ii)(a) single factor, `j = 0`, `V^non`), `kumUnits_smul`, `MMODk_vertex`. By construction (not proofs of the paper): `frobRegion_eq`, `kumRegion_upperSemiCompatible`, `kumSplit_gen`, `gaussRun_coric`, `kumMOD_loc`. `kumMOD` uses the §3.1 inputs `hEl`, `hDGC` (pass-through via `kumFmodEquiv`). Frobenius-like sides are the model's (no extraction of `O^▷(†C_v)` or of the field of `†F^⊚`); see §4 WP-K |
| Frobenioids of datum (c), `F^⊛_MOD ≅ F^⊛_mod` (WP-MOD) | IUT III Ex 3.6 (i)–(iii), Prop 3.7 (i), (ii), Prop 3.9 (iii), Prop 3.10 (ii), Thm 3.11 (i)(c), (ii)(c); Rem 3.10.1 (i) | **Not a debt; no named hypothesis** (PR #95, `Multiradial/ModFrob/{Basic,Data,Lattice,Haar,Rlf,LogVol}.lean`). **Proved:** generic `idTorEquiv : IdFrob M ≌ TorFrob M` (Ex 3.6 (iii), for any subgroup `M ⊆ ∏_i K_i^×` of almost units); `MD D P`, the datum (c) `Raw.modRun D P` read as a subgroup of `∏_{v∈V} K_v^×` (subgroup property from `MMODk_eq`); `thm311_i_c` (Thm 3.11 (i)(c), non-realified `F^⊛_mod ⥲ F^⊛_MOD` of the datum, one copy per label `j`); `productFormula_MD` (from Mathlib's `prod_abs_eq_one` and the exact valuation transfer `log_norm_embedding_algebraMap`); global degrees: preserved by `thm311_i_c`, equal on isomorphic objects, `n·deg J₁ ≤ deg J₂` along morphisms; `integral_iff_isOfFinOrder` (Prop 3.10 (ii) in `∏ K_v^×`) and `thm311_ii_c_MOD_trivial` (roots of unity fix every object of `F^⊛_MOD`, `F^⊛_mod`; the `m`-compatibility of the "MOD" Kummer isomorphisms is not proved, it holds by construction); Haar scaling law `logVol (x·O_L) = c_L log ‖x‖` for discretely valued proper ultrametric `L` (via Mathlib's `distribHaarChar`), hence `deg_eq_logVol` (Prop 3.9 (iii) at `V^non`: `deg J = Σ_{V^non} (weight_v/c_v) logVol_v(J_v) + Σ_{V^arc} weight_v log r_v`; the scalars `weight_v/c_v` are chosen place by place, not a single global normalisation, and `c_v` is not computed; the content is the Haar scaling law). **By definition / by construction:** `toTor` preserves Frobenius degrees and induces the identity on `M`; `MD_eq` (datum independent of the input); copies for different `j` are the same category; the Kummer isomorphisms `kumFMOD`, `kumFmod` at the vertices are transports along equalities of subgroups (`MDv_eq` from WP-K's `MMODk_vertex`; Frobenius-like side = model), independent of `m`, and `kumF_compat` holds by construction. **Deviations:** `F^⊛_mod` is the Ex 3.6 (ii) category on the completions `K_v` with `O_{K_v}`, not the Prop 3.7 (ii) one built from `Ψ_log(^{A,α}F_v)` with `J_v ⊆ I^ℚ(^{A,α}F_v)` (this is why the "mod" non-compatibility has no content here); principal fractional ideals `x_v·O_{K_v}` (f.g. = principal at `V^non` not formalised); `K_v` are completions of `K`, as in the text (ramification remark in `ModFrob/Basic.lean`). Realified (`ModFrob/Rlf.lean`): `F^{⊛ℝ}` **defined** as the model Frobenioid on the realified monoids (`RlfFrob M`, the same category for "mod" and "MOD"; identification with [FrdI] Prop 5.3 not formalised), realification functors `rlfId`, `rlfTor`, **proved** compatibility `rlfCompat` with `toTor` (`thm311_i_c_rlf`) and `n·deg ≤ deg` along morphisms. **Not done:** the uniqueness assertion of Ex 3.6 (iii); archimedean Haar log-volumes (the `V^arc` term is `weight_v · log r_v`); comparison of `logVol_v` with WP-A3's packet `componentVol` and Prop 3.9 (iv) for packets (**done for one-label packets by WP-P39**, PR #99; `c_v = 1` computed there); the "mod" non-compatibility of (ii)(c) (Rem 3.10.1 (i)) is a non-existence statement, **not formalised and not a debt**: the lattice vertices carry the model local monoids, so it has no formal content on these objects (reason in `ModFrob/Lattice.lean`) |
| Prop 3.9 (i), (iii), (iv) for packets (WP-P39) | IUT III Prop 3.9 (i), (iii), (iv) (`references/iut3.txt` l.6608–6758); Thm 3.11 (ii)(a), last sentence | **Not a debt; no named hypothesis** (PR #99; `ModFrob/HaarModulus.lean`, `LogShell/PacketHaar.lean`, `Kummer/PacketLogLink.lean`). **Proved:** (1) `distribHaarChar_adicCompletion`: the Haar modulus of `K_v = v.adicCompletion K` is Mathlib's normalised `‖·‖_v` (`O_v` is the disjoint union of `N(v)` translates of `{‖y‖ < 1}`; Mathlib's `exists_valuation_sub_lt_of_integer`, density of `K`), hence `c_v = 1` (`cV_eq_one`) and `deg_eq_logVol_weight`: `deg J = Σ_{V^non} weight_v · logVol_v(J_v) + Σ_{V^arc} weight_v · log r_v(J)`, one normalisation (`μ(O_{K_v}) = 1`) with the global weights of `deg`. (2) For any `ℚ_p`-algebra isomorphism `E : L ≅ ⊗_t K_{c t}` of an ultrametric proper field onto a concrete packet: `E(O_L) = (R_I)^∼` (`image_closedBall_algEquiv`) and `componentVol (E S) = logVol_L(S) / [L : ℚ_p]` (`componentVol_image_algEquiv`). Such an `E` exists exactly for the one-label packets (`oneFactorEquiv`, `Kummer.capsuleEquiv`). `ModFrob/PacketDeg.lean`: `deg_eq_componentVol`, the degree with WP-A3's packet log-volumes of the one-label packets: `deg J = Σ_{V^non} weight_v [K_v : ℚ_{p_v}] componentVol_v(E_v J_v) + Σ_{V^arc} weight_v log r_v(J)` (each `v` its own weight; the normalized weights of Rem 3.1.1 over `v ∣ v_ℚ` are not formalised). Corollary `norm_prime_eq`: `‖p‖_v = p^{-[K_v : ℚ_p]}` (local degree formula for Mathlib's norm, from comparing the two scaling laws). (3) Prop 3.9 (iv)(b) for the one-label coric packets (`Kummer.packetVol_logLink`, `thm311_ii_a_packetLogLink`, added to `Thm311ii`): the log-link of an `F`-strip maps a Borel set `A` of deep units of `K_v` to `ι(log A)`, and `packetVol` of the Kummer images of regions with summand projections `E(log A)`, `E(A)` agree (`= logVol_v(A) / [K_v : ℚ_p]`). Inputs: WP-L's `logLink_prop12_iii_borel` via WP-MOD's `logVol_padicLog_image`. **Restrictions / by construction:** holds for every `F`-strip alike (all vertices carry the model `K_v`), so it does not distinguish the vertices; `kumPacket` is the identity on each factor by construction (WP-ii). **Not done here:** packets with ≥ 2 labels and (iv)(a): see the WP-P39b row (product regions; realified product of Prop 3.7 (v)); `V^arc` |
| Prop 3.9 (iv) for packets with several labels; (iv)(a) on the realified product (WP-P39b) | IUT III Prop 3.9 (iv)(a), (b) (`references/iut3.txt` l.6738–6757); Rem 3.9.4 (i), (iii), (v) (l.6914–7307); Prop 3.7 (v) (l.6375–6420); Thm 3.11 (ii)(a), last sentence | **Not a debt; no named hypothesis** (PR #101; `LogShell/PacketProduct.lean`, `Kummer/PacketLogLinkMulti.lean`, `ModFrob/LgpVol.lean`). **Mechanism (the paper's):** Rem 3.9.4 (v): the packet `k_{i_A} = ⊗_α k_{i_α}` is a `k_{i_α}`-algebra and "may be regarded as a product measure space" of copies of `k_{i_α}`; the log-link compatibility for `R^ss(k_{i_A})` is "the `d_α`-th tensor power" of that for `R^ss(k_{i_α})` (Prop 1.2 (iii) in each factor). **Proved:** (1) generic (`LogShell/PacketProduct.lean`, inputs: only `T` as a finite-dimensional `ℚ_p`-space with Haar measure and integral structure, a proper normed field `k` finite over `ℚ_p`, and `Φ`): for **every** `ℚ_p`-linear isomorphism `Φ : k^σ ≅ T = ⊗_t K_{c t}`, `μ_T(Φ(∏ A_i)) = κ_Φ ∏ μ_k(A_i)` with `κ_Φ ≠ 0` (`haar_image_pi`; uniqueness of Haar measure, `Measure.pi_pi`), hence `componentVol_image_pi_congr` (equal factor measures ⇒ equal packet log-volumes) and `componentVol_image_pi` (`componentVol (Φ(∏ A_i)) = componentVol (Φ(O_k^σ)) + Σ_i logVol_k(A_i) / [T : ℚ_p]`); `exists_semilinear_coords` (coordinates over a subfield `k` acting through an algebra map, `[k : ℚ_p] · d = [T : ℚ_p]`), `factorAlgHom` (`PiTensorProduct.singleAlgHom`). (2) `Kummer.packetVol_logLink_multi` (Prop 3.9 (iv)(b) for the coric packets of **every** capsule `j`, product regions): for every `F`-strip `P`, label `α`, `v = c α`, every `Φ : K_v^σ ≅ T` and Borel sets `A_i` of deep units of `K_v`, the log-link of `P` maps `A_i` to `ι(log A_i)` and the packet log-volumes of the Kummer images of regions with summand projections `Φ(∏ log A_i)`, `Φ(∏ A_i)` agree; `packetVol_logLink_multi_eq` gives the common value; `exists_kvCoords`: `K_v`-linear `Φ` (through the factor `α`) exist, with `d = d_α`. Inputs: WP-L's `logLink_prop12_iii_borel` and (1). Added to `Thm311ii` (`thm311_ii_a_packetLogLinkMulti`). (3) `ModFrob/LgpVol.lean`: `RlfObj.deg_eq_of_iso` (isomorphic objects of `F^{⊛ℝ}` have equal degree), `lgpVol_eq_of_iso`, `lgpVol_ofIdeals` (content: Prop 3.9 (iii), `deg_eq_logVol_weight`), `lgpVol_ofIdeals_packet`; the last two facts (`lgpVol_eq_of_iso`, `lgpVol_ofIdeals`) added to `Thm311ii`. **By definition / by construction:** `LgpAmb D P = ∏_j FrobRlf D P j` (the ambient product of Prop 3.7 (v); `C^⊩_LGP`, `C^⊩_lgp` themselves are **not constructed**, they need `C^⊩_gau` of IUT II Cor 4.10); LGP and lgp ambients coincide since WP-MOD's realified Frobenioids of `F^⊛_mod`, `F^⊛_MOD` are the same category by definition; `lgpVol` (average over `j` of global degrees) is a definition; `kumPacket` is the identity on factors (WP-ii). **What does not distinguish vertices:** everything here. `logLinkUnits` does not depend on the strip by definition (WP-L), the packets are the coric ones at `Prc(n,∘D⊢_T)`, and the datum (c) `MD D P` does not depend on the input (`MD_eq`); so "relative to the log-link" in (iv)(a) has no content on these objects. **Not done:** `R^ss(−)` itself (only product regions `Φ(∏ A_i)`, the image of `Sub(K_v)^σ`); the `α`-independent `ℚ_p`-variant (`R^ss(ℚ_p)^{⊗ d_A}`; the generic theorem applies, Prop 1.2 (iii) for `ℚ_p` is not instantiated); regions that are not products; `C^⊩_LGP`, `C^⊩_lgp`, `Ψ_{F_LGP}`; local fractional ideals inside `I^ℚ(^{A,α}F_v)` (WP-MOD's are in `K_v`); `V^arc` |
| bi-coric `F^{⊢×μ}`-strips, `Θ×μ_LGP`-link compatibility (WP-iii) | IUT III Thm 1.5 (iii), Thm 3.11 (iii)(a), (d); Rem 2.3.2; IUT II Rem 1.8.1 | **No new named hypothesis** (PR #86, `Kummer/ThetaLink.lean`, `V^non`). **Proved:** `fmuInduced_not_full` (the induced poly-isos of `F⊢×μ_△(D⊢_△)` are not full), `fmuInduced_subset_kumConj` (Kummer isos compatible with the horizontal arrows over each `D⊢`-iso), `kumConj_image` ((iii)(a); **both sides full**, content = WP-T's `unitIso_surjective` + equivariance of the Kummer iso), `unitIsoQ_surjective` (Thm 2.2 (i), second arrow, for the `q`-pilot strip), `fmod_unit_insulated` ((d) insulation, from `nonInterference`). **By construction / by definition** (not proofs of the paper): `fmuTri`, `kumTri` are the same at every vertex; `oxMu_aut_fixes_torsion` (zero map `μ → O^{×μ}`). `F⊢×μ_△(−)` is applied to the group `G_v`, with `D⊢`-isos entering through [Mzk2] Prop 3.2. **Not done:** Thm 2.2 for the theta monoids of `envDTheta` (needs Frobenius-like theta monoids, `lim_N`, `EtThCor219Cyc`), (iii)(b), (c), most of (d), `V^arc` **WP-iii2 (PR #90, `Kummer/ThetaLink2.lean`):** no new named hypothesis; `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`) is passed through (`thetaClassV` needs it). **Proved:** `transV_thetaClassV` (the genuine theta classes are compatible in `N`, i.e. `∞θ_env ∈ lim_N H¹(Π^tp_Ÿ̲, μ_N)`, from MR14's `thetaClassCompatible_tate` + naturality of the pull-back along `ι`); `map_transition_thetaMonoidTheta` (the theta monoids of `envDTheta` form a projective system); `envConj_image` ((iii)(b) at the `F^{⊢×μ}`-level, `V^non`; **both sides full**; `kumConj_image` transported along the by-construction `natEnv`, no content beyond (a)). **By construction:** `fmuEnv = fmuAlg(G_{K_v})` (the group `envD` is built over, not reconstructed from the environment), `natEnv` (via the chosen `galK`), `envConj_eq`. `thm311_iii_partial` collects (a), (b) and the `V^bad` results; it is **not** Thm 3.11 (iii). **Not done:** `lim_N` monoids `∞Ψ_env`, `∞Ψ^μ`, `∞Ψ^⊥` (at finite `N`, `×μ` is trivial), (dv) splittings (evaluation sections are inputs), Frobenius-like `Ψ_{F_env}`, `F⊩_env`, `gkvEquiv ∘ augV = piToG`, (iii)(c) beyond the theta data (cyclotomic rigidity = debt `EtThCor219Cyc`), (iii)(d) `∞κ`-coric structures, `V^arc` **WP-iii3 (PR #97, `Env/LimN.lean`, `MonoTheta/KummerLim.lean`, `MonoTheta/AugPiToG.lean`, `Kummer/ThetaLink3.lean`):** no new named debt; one new explicit hypothesis `ThetaGeomNontriv`; `ThetaYddCompatV` explicit in every `lim_N` object. `∞Ψ_env = M^×_TM · ∞θ^ℕ` (`infPsiEnv`, the submonoid generated by the unit Kummer classes `infUnitKum` and `infTheta`, level `J = Π_v`; the limit `lim_N` of the finite-level monoids is a group, since `μ_N` has exponent `N`, and serves only as ambient `infPsiLim`). **Proved:** `infPsiEnv_le_infPsiLim` (`∞θ_env ∈ lim_N`, from `transV_thetaClassV`), `kumV_mem_infPsiUnits` / `kumV_mem_infPsiTors` (Kummer classes of `O^×_{K_v}` / `μ(K_v)` are units / torsion of `∞Ψ_env`), `infTheta_mem_infPsiUnits_iff` (`θ` is a unit iff `θ^k ∈ M^×_TM` for some `k > 0`); under the explicit hypothesis `ThetaGeomNontriv` (theta cocycles nontrivial of large order at geometric elements; proved in WP-F2 (`thetaGeomNontriv`, from `ThetaYddCompatV`, `PivCountable`, `PivGalSurj`), not a debt): `infTheta_notMem_infPsiUnits` (`θ` is not a unit), `infPsiUnits_eq` (`∞Ψ^× = M^×_TM`), `infPsiTors_eq`. `envTrans` ((cv): morphisms `M^Θ_n → M^Θ_m` of [EtTh] Def 2.13 (ii), induced environment formed in the model), `gkvEquiv_augV` (`gkvEquiv ∘ augV = piToG`, no hypothesis; `natEnv` induced by the identity of `Π_v`). **By definition / formal:** `∞Ψ⊥ ⊇ ∞Ψ^μ`, the zero composite `∞Ψ^μ → ∞Ψ^{×μ}`, and `thm22_ii_V` (compatibility with arbitrary automorphisms of `F⊢×μ_△(D⊢_△)_v`, quantified over all `φ : ∞Ψ^{×μ} → O^{×μ}(G_v)`). **Not done:** Frobenius-like row (the Hodge theater's `tempFrobVF` has no theta function), the Kummer poly-iso of `×μ`, (bv) (no direct limit over `J`), (dv) (evaluation sections), `ℚ_{≥0}`-exponents, (iii)(c), (d) |
| `ThetaGeomNontriv` for the genuine theta class (WP-TGN, WP-F2) | [EtTh] Prop 1.4 (i) (simple zeroes of `Θ̈` at the cusps) in the form needed by WP-iii3; IUT II Prop 3.1 (i) (`∞Ψ_env = M^×_TM · ∞θ^ℕ`) | **No new named hypothesis, no debt** (PR #106, `EtaleTheta/ThetaClassValue.lean`, `MonoTheta/ThetaClassBasePoint.lean`, `Kummer/ThetaGeomNontriv.lean`). (F1) `exists_thetaSys` now contains MR14's cusp clause `CuspTameAt` (`thetaSys_cuspTame`; same proof, from `exists_etaleThetaSystem`), which trivial units do not satisfy. (F2) route (a): the cusp computation is moved to `Vv D v` along the existing change of base point (`nonempty_fibreIso_V`, debts `PivCountable`, `PivGalSurj`, pass-through). **Proved:** `piRes_injective_level` (`Π_{L'} → Π_X` injective for étale levels), `evalTriv_classAt_eq` (the class at an element acting trivially on `μ_n` only depends on its image in `Π_X`), `deckCharacter_conjEquiv` (graph characters are invariant under the change of base point), `exists_moved_inertia`, `exists_geom_thetaClassPull` (generic), **`thetaGeomNontriv`** (from `ThetaYddCompatV` and the two debts) and the versions `infTheta_notMem_infPsiUnits'`, `infPsiUnits_eq'`, `infPsiTors_eq'` without the hypothesis `ThetaGeomNontriv`. Still conditional on `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`) (needed for `thetaClassV` to exist). |
| independence of the chosen theta system (WP-RIG) | [EtTh] Prop 1.3 ("the set of cohomology classes `O^×_{K/K̈} · η^Θ_N` … is independent of the choices of `s_1, s_N, τ_N`"), Prop 1.4 (iii) (the classes `O^×_K̈ · η̈^Θ` are "precisely the 'Kummer classes' associated to `O^×_K̈`-multiples of `Θ̈`"); Thm 1.6 (iii) | **No new named hypothesis, no debt** (PR #110, `EtaleTheta/ThetaSysUnique.lean`). Whether WP-F2's specification of `exists_thetaSys` determines the class mod `N` was **not decided**. Instead the missing clause was added: **`ThetaSysExplicit`** (`ThetaLevelTranslation.lean`): `L_j = K₀(ι g_X, ι g_Y)`, `η_j = ι F` with `g_X, g_Y, F ∈ K(E_q)` of values `x_Q(u^N)`, `y_Q(u^N)`, `f_N(u^N)` at Tate points. It is a new conjunct of MR14's `exists_etaleThetaSystem` (the data its proof builds the system from) and of `exists_thetaSys` (`thetaSys_explicit`). **Proved:** `thetaSysExplicit_unique` / `_heq`: two systems satisfying it have equal levels and equal units in `Ω`. This uses only that clause, via `eq_of_hasTateValue`: an element of `K(E_q)` is determined by its values at Tate points. `eq_thetaSys_of_explicit`: every such system is the chosen one. **By substitution from that** (not separate results): `thetaClassTemp_heq_of_explicit`, `classOfIotaP_eq_thetaClassPull` (the pulled-back class of any such system is `thetaClassPull`, and the chosen system's `ThetaYddCompat` follows from the other system's), and at `v`: `exists_eq_thetaClassV_of_explicit` (`MonoTheta/ThetaClassVUnique.lean`: the class of any such system of `E_{q_v} ∖ {O}` is `thetaClassV hv N h`, via the generic wrappers `SysC1`, `SysCompat`, `classOfSys`). **Not** [EtTh] Thm 1.6. The system is normalised by its values at points, so it has no `O^×`/`ℤ`-conjugate indeterminacy at all. The anabelian statement (the class is determined by `Π^tp_X` up to that indeterminacy) remains the debt `EtThThm16`. Still open: independence from `omegaEquiv hC` and from the base point `V` |
| Thm 3.11 (iii)(c) at `V^bad` (WP-IIIC) | IUT III Thm 3.11 (iii)(c) (`references/iut3.txt` l.9213–9259), Cor 2.3 (`n,◦R`, `(cR)` = (av)–(dv) of Thm 2.2 (ii), l.4055–4141), Thm 2.2 (ii) | **No new named hypothesis, no debt** (PR #108, `Kummer/Thm311iiic.lean`). New conjunct of `Thm311iii`: `∀ v (hv : v ∈ V^bad) (hY : ThetaYddCompatV hv), Kummer.Thm311iiicV hv hY`; the hypothesis `ThetaYddCompatV`, proved by `thetaYddCompatV` (WP-YDD), is a hypothesis inside the conjunct, not part of `Phase1Hyp`; the proof uses `PivCountable`, `PivGalSurj` from `Phase1StripHyp` (via WP-F2). **Inputs:** those of WP-iii3's `infPsiEnv` only (Galois presentation of `Π_v`, `Π_Ÿ̲`, `K_v ⊆ Ω`, chosen roots, MR14's chosen theta system pulled back along `ι`); no vertex, no `F⊢×μ`-strip. **Proved:** generic `perpOf_inf_unitsOf`, `xmuOfHom_surjective`; at `V^bad` `infPsiPerp_inf_infPsiUnits` (`∞Ψ⊥ ∩ ∞Ψ^× = ∞Ψ^μ`, the shape of the splitting, not the splitting by evaluation), `kumXmuV_surjective`, `kumXmuV_eq_one_of_isOfFinOrder` (the `×μ`-Kummer map `O^×_{K_v} → ∞Ψ^{×μ}`; injectivity modulo torsion **not** proved (since WP-GAP2, #160: kernel = `μ(K_v)` at `J = Π_v`, `Kummer.Thm311iiicTorsV`)). Re-used: WP-iii3's (av), `envTrans` ((cv)), WP-F2's `∞Ψ^× = M^×_TM`. **Formal:** the compatibility with arbitrary automorphisms of `F⊢×μ_△(D⊢_△)_v` (by definition of `×μ`). **Not done:** Frobenius-like theta data of the Hodge theater and their Kummer isomorphism (no theta function in `tempFrobVF`; WP-FROB adds MR14's level units `Θ_F` and a Kummer surjection `Ψ_F ↠ ∞Ψ_env`, row "Frobenius-like theta monoid"), the Kummer poly-isomorphism `∞Ψ^{×μ} ⥲ Ψ^ss_cns(F⊢_△)^{×μ}_v`, cyclotomic rigidity (`EtThCor219Cyc`, PR #102), the lifting of `Aut(Π_v)` (needs `EtThThm16V`, `EtThProp24V`, `ThetaYCompatV`, `TempSlimPiX`; left out of `thm311`), `Aut(Π_v)`-stability of the theta monoids, (bv), (dv), `n,◦R ⥲ n+1,◦R` (identity **by construction**), `V^arc` |
| Frobenius-like theta monoid at `V^bad` and its Kummer map (WP-FROB) | IUT II Ex 3.2 (i), Prop 3.3 (i), (ii) (units), Prop 3.4 (i) (`references/iut2.txt` l.5202–5440); IUT III Prop 2.1 (ii), (iii), Thm 3.11 (iii)(c) (Frobenius-like row) | **No new named hypothesis, no debt** (PR #115; `Env/LimNKummer.lean`, `EtaleTheta/ThetaClassFrobConst.lean`, `Kummer/FrobThetaV.lean`). **Inputs:** the Frobenius-like side depends on `D`, `v` only through `K_v`, `q_v`, `s_v` and MR14's theta system for `E_{q_v} ∖ {O}` chosen by `Classical.choose` (the one behind `thetaClassV`); the Kummer map additionally uses all inputs of `thetaClassV` and `ThetaYddCompatV hv` (proved, `thetaYddCompatV`; hypothesis inside the conjunct). **Constructed:** the Frobenius-like container `FrobContV` (`∏_N` units of the coordinate rings of the levels `L (N-1)`, actual functions), the constants `constFV`, `Θ_F = (η_{N-1})_N` (`thetaFV`), `Ψ_F = O^×_{K_v} · Θ_F^ℕ` (`psiFrobV`), the Kummer map `kumFrobV` (= `kumFrob` at every level, then the class on `Π_Ÿ̲ ⊆ Π_v`). **Deviation (why not fully faithful):** `Θ_F` is MR14's family of algebraic level units, **not** a theta function of the Hodge theater's tempered Frobenioid (`tempFrobVF` has none and the units are not embedded into its function field); `ℕ` instead of `ℚ≥0` exponents; no `Π_v`-conjugates `Θ^α`. **By definition:** `kumFrobV Θ_F = ∞θ_env` (`kumFrobV_thetaFV`). **Proved:** generic `map_envOf`, `envKum_surjective`, `envKum_injective_iff`, `map_mem_perpOf`/`unitsOf`/`torsionOf`; `CoordChange.piToGk_toLevel_iotaP` (the image of `γ ∈ P` in `G_K` through a level and `ι` acts on `K̄` as `φ ∘ aug(γ) ∘ φ⁻¹`), `kumLev_constUnit`/`kumFrob_constUnit` (Kummer classes of constants through the levels and `ι` = Galois Kummer classes pulled back along the augmentation; uses `kummerMap_const` of continuous-kummer-theory); at `V^bad`: `kumFrobV_constFV` (`κ ∘ const = kumV`), `map_psiFrobV` (`κ(Ψ_F) = ∞Ψ_env`, so `Ψ_F ↠ ∞Ψ_env`), `thetaFV_notMem_units`, `kumFrobV_mem_perp`/`units`/`tors`, and `kumPsiV_injective_iff`: `Ψ_F → ∞Ψ_env` is injective **iff** `kumV` is injective on `O^×_{K_v}` (the last two use WP-F2, i.e. `PivCountable`, `PivGalSurj`). **WP-KUMINJ (PR #122; `Util/PadicPowInter.lean`, `MonoTheta/KummerInj.lean`; no new debt):** **proved** `kumV_injective` (`kumV` injective on all of `K_v^×`), hence `kumPsiV_injective` and the Kummer isomorphism `kumPsiVEquiv : Ψ_F ≃* ∞Ψ_env` (the analogue of Prop 3.3 (i) for this `Ψ_F`, with the deviations above). Proof: a trivial class on `Π_Ÿ̲` gives `N`-th roots of `a` fixed by `aug(Π_Ÿ̲)`; this image has index `≤ 2` in `G_{K_v}` (`hsurj_of_piv`, i.e. `PivCountable`, `PivGalSurj`, and `ε_v` valued in `ℤ/2`), so its fixed field `L` is finite over `K_v` (Krull topology, `InfiniteGalois.isOpen_iff_finite`); `⋂_N (L^×)^N = 1` for every finite extension of `ℚ_p` (generic, proved: compactness of the unit ball of `L ⊆ \bar{ℚ}_p` and `‖x^p − 1‖ ≤ ‖x − 1‖·max(‖p‖, ‖x − 1‖)`). Inputs of `kumV_injective`: `K_v` finite over `ℚ_{p_v}`, the Galois presentation of `Π_v` with `χ_v`, `ε_v`, the chosen roots, and the two debts; not `ThetaYddCompatV`. Bundled as `Kummer.FrobRowV` (`frobRowV`), conjoined with `Thm311iiicV` in `Thm311iii`. **Not done:** the Hodge theater's `Θ_v`, `Π_v`-equivariance (inner automorphisms), `O^▷`/`Ψ_cns` of Prop 3.3 (ii), Prop 3.4's compatibility with automorphisms of `G_v ↷ (Ψ_F)^{×μ}`, cyclotomic rigidity, `V^arc` |
| `GalFibreSurj` / `PivGalSurj` (WP-GFS, PR #126) | not an IUT claim: tempered Galois theory (§3.1 row 7) | **Not proved; possibly false as formalised; still a conjunct of `Phase1StripHyp`.** `GalFibreSurj O R A Ω`: at every base point, morphisms between objects of tfg's `galO` are surjective on `tempFibre`-fibres. **Why possibly false:** `galClassO` (tfg `Andre/OrbGaloisClass.lean`) only asks the model map `j : Spec B → 𝒯` of the scheme level to be scheme-theoretically dominant. tfg's (gal) holds anyway, because `Aut` acts through the deck group of the special fibre's universal covering, but the tempered covering presented can be **disconnected**. Sketch (scheme case `A = 1`, **not formalised**): `E = 𝔾_m/q^ℤ`, `v(q) = m`, `R = 𝒪(E ∖ 0)`, `B = R`; `H` has the `m/2`-gon model (nodes `uv = ϖ²`) and `j_H = [2] ∘ (U ⊆ E)`; `G` has the `m`-gon model and `j_G` the inclusion; `f` is `id` on levels and `[2]` on models. Then `Φ G ≅ Φ H ≅ ℤ` and `Φ f` has image a coset of `2ℤ`. Not checked: the model map, tfg's universal covering of the Zariski special fibre, the analogue for `DGv D v`. **Proved (formal, no debt; `PrimeStrip/GalFibreSurjEquiv.lean`):** `surjective_map_of_transitive`, `surjective_map_iff_lift` (abstract); `galFibreSurj_iff_lift` (`GalFibreSurj` ⟺ every automorphism of `H ∈ galO` lifts along every `f : G ⟶ H` on fibres); `galFibreSurj_iff_trans` (given `hctbl` at every base point, ⟺ `GalFibreTrans`: `temperedPi1` transitive on the fibres of all of `galO`; `GalFibreTrans` is a `def` with no consumer). Inputs: only tfg's (gal), (dom), (rig), nonempty fibres of `galO`, iut's `exists_fibreAut_app_eq`. **Corrected form (not done):** restrict `galO` to `j` an open immersion (`dom_midO` uses the proved `StrongComponentAS`, whose `j₁` is only scheme-theoretically dominant (`IsOpenImmersion j₁` is dropped there as unused); only the unproved `Statement.StrongComponent` states it. So (dom) for the open-immersion class needs tfg's W10 proof (`W10MainComponent.lean`) strengthened to output `IsOpenImmersion j₁` (and an open-immersion top-level `j`), or another route; not checked that domination survives), then [Andre] Ch. III for connected coverings plus a comparison of tfg's category with André's; `PivCountable` and all consumers would move to the restricted class |
| `GalFibreSurj` / `PivGalSurj` refuted (WP-GFS2, PR #128) | not an IUT claim: tempered Galois theory (§3.1 row 7) | **`GalFibreSurj` is false as formalised; `PivGalSurj D v` and `Phase1StripHyp D` are false unless one of two named inputs fails.** **Proved (standard axioms only):** `not_surjective_of_shadow` (formal, abstract: `w : G ⟶ H` is not surjective on fibres if `G, H` map compatibly to `X ← Z → W` with `Z → X` injective on fibres and two fibre elements of `H` have the same image in `X` but different images in `W`); `not_galFibreSurj_of_cover` (`PrimeStrip/GalFibreCounter.lean`): for any `[Spec R / A]` (`A` trivial) with Tate data `T`, the hypothesis `TateLevelGal T` and a topological double cover `R'` (finite étale domain, involution `σ`, every geometric point `t` or `t ∘ σ`, `σ` moves the base point) with an object `Z`, `a : Z ⟶ X₀` injective on fibres, `b : Z ⟶ coverObj R'` (= the output of tfg's `FourGon.exists_object`), `¬ GalFibreSurj O R A Ω`; `not_galFibreSurj_of_fourGon` (the same from tfg's `FourGon.Input`); `not_pivGalSurj`, `not_phase1StripHyp` (`PrimeStrip/PivGalSurjFalse.lean`): at `DGv D v` (base point `Vv D v`, Tate data `tateDataV hv`), `TateLevelGalV hv → FourGonCoverV hv → ¬ PivGalSurj D v`, and then `¬ Phase1StripHyp D`. **The construction (genuine tfg objects):** `H = OrbGal.obj` over the scheme level `(R', 𝒯_T, Spec(R → R') ≫ j_T)` (the Tate model of the base, so `j` has degree 2 onto its image: not birational); it lies in `galO` (all conditions of `galClassO` checked; `σ` extends to the model as the identity); `e : H ⟶ X₀`, `c : H ⟶ coverObj R'` by tfg's `exists_hom_preMap`; the twisted automorphism `T_σ = OrbGal.twHom … σ` fixes the image in `X₀` and moves the image in `coverObj R'`; `G ∈ galO` dominating `(H, y)`, `(Z, z₀)` by tfg's (dom) (`galoisLimitData_galO`), tfg's (rig) and the shadow lemma give `Φ(G ⟶ H)` not surjective. Geometrically `H` presents the pullback of the universal graph covering of the Tate curve along a topological double cover: two components. **Inputs (named hypotheses of the refutation only, not of `thm311`; `debts.txt`):** `TateLevelGal T` / `TateLevelGalV hv` (side conditions of `galClassO` for tfg's Tate model `V(F) ⊆ ℙ²_O`: `IsSemistableLevel`, special fibre noetherian of dimension `≤ 1`, `j` dominant (`T₀`, quasi-sober, connected are proved: `quasiSober_tateLevel₁`, `connectedSpace_tateLevel₁`); expected true, nodes `uv = ϖⁿ` (tfg `TateNodeGerm`); not proved; no verbatim published source); `FourGonCoverV hv` (a finite étale domain `R'` over the coordinate ring of `X̲_v` with `FourGon.Input` for `tateDataV hv` and the deck involution; expected true: the pullback of the 2-isogeny `E_{q²} → E_q`, `u ↦ u`, along `X̲_v → E_v`, connected because `ℓ` is odd; constructed in iut only for the Tate curve `E_q ∖ {O}` (`Iut.EtaleTheta.exists_fourGonInput`, Galois data `DX t`), the transport to `X̲_v` is not done). **What remains to make the refutation unconditional:** prove `TateLevelGalV` (semistability of tfg's Tate model as `ModelCode.IsSemistable`, its special fibre noetherian of dimension `≤ 1`, dominance of `j`) and `FourGonCoverV` (transport of `exists_fourGonInput` from `DX t` to `X̲_v`, plus the involution `σ` as an algebra automorphism). **Consequence:** `Phase1StripHyp` must be repaired (restrict `galO` to open-immersion `j`, §3.2 row WP-GFS) before `thm311` can be non-vacuous. Uses: `not_galFibreSurj_of_cover` depends only on the displayed inputs; `not_pivGalSurj` depends on `D` only through `v ∈ V^bad`, `DGv D v`, `tateDataV hv`, `Vv D v` and the two inputs |
| `PivGalSurj` / `Phase1StripHyp` moved to tfg's open-immersion class `galOI` (WP-GALOI, PR #130) | not an IUT claim: tempered Galois theory (§3.1 row 7) | **Repair of WP-GFS2; `GalFibreSurjOI` NOT proved (named debt), no refutation known.** **Dependency:** tfg bumped to `1f3ea1c` (tfg PR #4: `Statement.StrongComponentASOI` proved; `galClassOI` = `galClassO` + `IsOpenImmersion Lv₁.j`, `Andre/OrbGaloisOI.lean`; (gal), (rig) inherited via `galClassOI_le`, (dom) `isDominating_galClassOI`; `galoisLimitData_galOI` unconditional; `isOpenImmersion_j_of_galClassOI`). `galOI` is tfg's (`galClassOI O R A Ω Unit₁`), not redefined in iut. **Which group is `Π_v`:** tfg's `temperedPi1 O R A V hV` is `FibreAut (tempFibre O R A V hV)` on the whole category `TempObj O R A`; it does **not** depend on a class of Galois objects, so `Π_v` (`TempPiv D v`) is literally the same group as before (not just isomorphic); a class only enters the hypotheses of `exists_natIso`, `exists_fibreAut_app_eq`, tfg's `temperedPi1_hasONSChainO`. **New (`PrimeStrip/GalOI.lean`):** `exists_ptGal_seq_restrict`, `exists_ptGal_seq_extend` (formal: for `𝒢' ≤ 𝒢` with `𝒢'` dominating, a dominating sequence for `𝒢` gives one for `𝒢'` and conversely), hence `hctblOI_iff` (the countability input for `galO` ⟺ for `galOI`; so `PivCountable`/`tempCountable`, used by tfg's `temperedPi1_hasONSChainO` in the `galO` form, stay with `galO`, and `hctblOI_of_hctbl` restricts them); `isRigidTo_galClassOI`, `nonempty_fibre_galClassOI` (restrictions); `GalFibreSurjOI` (**named debt**); `galFibreSurjOI_of_galFibreSurj` (formal restriction; the hypothesis is refuted); **`exists_tempFibre_isoOI`** (change of base point from `GalFibreSurjOI` and the `galO` countability input, by `exists_natIso` with `galoisLimitData_galOI`); `GalFibreTransOI`, `galFibreSurjOI_iff_lift`, `galFibreSurjOI_iff_trans` (the WP-GFS equivalent forms for `galOI`, formal). **New (`PrimeStrip/GalOICounter.lean`, proved, standard axioms):** `not_mono_ind_j` (the model map of an induced level is not mono if `X'.Lv.j` identifies two distinct geometric points; uses `IndData.specMap_ev_j` and surjectivity of `ev`), `not_galClassOI_obj` (then no `OrbGal.obj D hX …` over `X'` is in `galClassOI`), `specMap_comp_coverTateLevel_j`, **`not_galOI_coverTateObj`**: every `OrbGal.obj` over the universal object of WP-GFS2's level `coverTateLevel T R'` (in particular WP-GFS2's `H`) is **not** in `galOI` when `σ` moves a geometric point. So WP-GFS2's refutation does not apply to `galOI`; this does not prove `GalFibreSurjOI`. **Moved to `galOI`:** `PivGalSurj D v := GalFibreSurjOI … (DGv D v) …` (`PivBadH3.lean`; former form `PivGalSurjO` := `GalFibreSurj`, kept for the refutation `not_pivGalSurjO`, `pivGalSurj_of_pivGalSurjO` formal); `tempQuotient_of_ratPoint` (`PivBadTransfer.lean`) and `nonempty_fibreIso_V` (`EvalSectionV.lean`) use `exists_tempFibre_isoOI`, so every consumer of `hsurj_of_piv`, `augTemp_surjective`, `nonempty_fibreIso_V`, `tempPiv_quotient`, `piToGQuotient_of_pivCountable` now runs on `galOI` with unchanged statements; `galoisLimitData_galOI_V`, `hctblOI_of_pivCountable`, `exists_fibreAut_app_eq_V` (transitivity on fibres of `galOI` objects) and the named statement `TateLoopV` (§3.1 row 26) in `PivTateLoop.lean`; `LevelCofinal` (`PivLevelCofinal.lean`) now quantifies over `galOI` only (a weaker statement; since WP-PLC it is proved from the four WP-PLC rows, `levelCofinal_of_dominated` adapted: it uses no condition of `galClassOI` beyond those of `galClassO`), `hctbl_of_levelCofinal` extends the `galOI` sequence to `galO` (`exists_ptGal_seq_extend`). **Removed:** `not_phase1StripHyp` (it refuted the former bundle with `PivGalSurjO`; the current `Phase1StripHyp D` is not known to be false). **Kept with `galO` (clearly marked):** `GalFibreSurj`, `GalFibreTrans` and the WP-GFS equivalences, `GalFibreCounter.lean`, `not_pivGalSurjO`, `exists_tempFibre_iso`, `isRigidTo_galClassO`, `nonempty_fibre_galClassO`, `tempCountable`/`PivCountable`, `PiTpONS.lean`. **Attempted, not done:** a proof of `GalFibreSurjOI` (connected coverings; needs that every object of `galOI` is connected for `tempFibre`, i.e. `GalFibreTransOI`, which is the content of André's Galois theory for tfg's category; not available in tfg). Proof route, recorded in the `GalOI.lean` module docstring: (1) the model map `f.ψ` is surjective (projective, hence closed, model; dominant `j_H`; open immersion not needed); (2) geometric points lift (tfg `exists_comp_eq_of_etale`); (3) some lift and some point of the covering space map into the given `H⁰`-orbit. Step (3) compares the Galois action on lifts with the deck action on universal coverings of special fibres. It fails for WP-GFS2's `H` and is not formalised. Steps (1)–(2) are not formalised either. **Status:** `GalFibreSurjOI` expected true; source [André] Ch. III (Y. André, *Period mappings and differential equations. From ℂ to ℂ_p*, MSJ Memoirs 12 (2003)), not in `references/`, not checked line by line, not verbatim for tfg's objects; not shown false or ill-posed. Uses: `exists_tempFibre_isoOI` uses only tfg's `galoisLimitData_galOI`, the restrictions of the `galClassO` rigidity/nonemptiness, `GalFibreSurjOI` at `V'` and the countability input at `V` |
| `GalFibreSurjOI` / `PivGalSurj` reduced to `ModelFibreTransOI` / `PivModelFibreTrans` (WP-GFSOI, PR #139) | not an IUT claim: tempered Galois theory (§3.1 row 7) | **`GalFibreSurjOI` PROVED from the new named statement `ModelFibreTransOI`** (`galFibreSurjOI_of_modelFibreTransOI`, `PrimeStrip/GalFibreOIInd.lean`, standard axioms). `ModelFibreTrans f` (`PrimeStrip/GalFibreOI.lean`): for `f : G ⟶ H` in `TempObj`, the pairs `(γ, e)` (`γ` an `R`-algebra automorphism of `B_G` with `γ ∘ f.φ = f.φ`, `e` an automorphism of the model of `G` over `O` with `j ≫ e = Spec γ ≫ j`, `e ≫ f.ψ = f.ψ`) act transitively on the connected components of every fibre of `f.ψ_s : Z_G → Z_H`. It is a statement about models and special fibres only (no covering spaces, no fibre functor). `ModelFibreTransOI` is `ModelFibreTrans f` for all `f` in `galOI`; `PivModelFibreTrans D v` is it at `DGv D v` and **replaces `PivGalSurj D v` as the last conjunct of `Phase1StripHyp`** (`PivGalSurj` proved from it: `pivGalSurj_of_pivModelFibreTrans`, accessor `Phase1StripHyp.pivGalSurj`; consumers `piToGQuotient`, `thm311` (iii)(c) unchanged otherwise). **Proved, generic topology (`PrimeStrip/GalFibreTop.lean`):** `exists_eq_of_trans` (lifting through a closed map `g : X → Y` of a locally connected space, with covering maps `q : E → Y`, `π : P → X`, `h` over `g`, and a group of homeomorphisms over `Y` transitive on the connected components of the fibres of `g`: a clopen argument in `X ×_Y E`; `isClopen_range_fib`, `isClosedMap_fib_snd`); `locallyConnectedSpace_of_noetherianSpace`. **Proved, `TempObj` (`GalFibreOI.lean`):** `sp_modelAut`, `liftSpGroup`, `exists_preMap_eq_of_trans`, `FibreLiftCond` (a lifting condition: `H⁰`-translate, lift of the geometric point, a preconnected set over the range of `f.ψ_s`), `surjective_fibreMap_of_trans`, `locallyConnectedSpace_Z`. **Proved, induced levels (`GalFibreOIInd.lean`):** the copy map `cmap` of a morphism of induced levels and the factorization `φcopy` through one copy, `exists_lift_of_copy` (geometric points on a copy in the image lift; `B'_H` a domain by tfg's `isDomain_of_connected`), `copy_ψ_inc` (the model map sends the copy `s` into the copy `cmap s`; `j_G` dominant), `inc_mem_range_ψ` (it hits the whole copy: `ψ` closed, `j_H` dominant, `φcopy` injective), `copy_sp`, `copy_ρ_inc`, `copy_Θ`, **`fibreLiftCond_orbGal`** (every morphism of `OrbGal` normal forms satisfies `FibreLiftCond`), `surjective_fibreMap_galOI` (transport along the isomorphisms to the normal forms). These formalise steps (1)–(3) of the WP-GALOI proof route, (3) given `ModelFibreTrans`. **Status of `ModelFibreTransOI`:** NOT proved; expected true; argument on paper (not formalised): the model map of `G` factors through the quotient by the model automorphisms over `B_H` (quotients by finite groups, SGA1 V 1.1), the map to the normal semistable model of `H` is proper and birational on each copy, hence has connected fibres (Zariski's connectedness theorem, EGA III₁ 4.3.1 / Hartshorne III Cor 11.4), and a finite group acts transitively on the connected components of the preimage of a connected set; copies are moved by `H⁰`-elements in the kernel of `f.φ.r`. **Not a verbatim published statement**; none of these sources is in `references/`, numbering to verify. **Possibly false as formalised**: the paper argument is not checked against tfg's definitions (it needs tfg's models projective (`ModelCode`) and normal, extension of the automorphisms over `B_H` to the model (galClassO (rig)) compatibly with `f.ψ`, and transitivity on the copies of the induced level over a copy of `B_H`; at `DGv D v` the orbifold group `A` is trivial, `DGv_HL`). Uses: `galFibreSurjOI_of_modelFibreTransOI` uses only tfg's `galOI` data (open immersion is not used beyond membership; dominance of `j`, connectedness of `B'_G`, smoothness of `R` over `K`, `O` a DVR, `Ω` algebraically closed) and `ModelFibreTransOI` |
| `ModelFibreTransOI` / `PivModelFibreTrans` proved from two named classical statements (WP-MFT, PR #142) | not an IUT claim: tempered Galois theory (§3.1 row 7) | **`PivModelFibreTrans D v` PROVED from the two new named statements `SteinGaloisFibreTrans` and `SemistableNormal`** (`pivModelFibreTrans_of_classical`, `PrimeStrip/PivModelFibreTrans.lean`; standard axioms). Generic: **`modelFibreTransOI_of_classical`** (`PrimeStrip/ModelFibreTransProof.lean`): `ModelFibreTransOI O R A Ω` for `A` trivial (`Subsingleton A`), `O` a DVR, `R` smooth over `K` and a domain, `Ω` algebraically closed of characteristic `0` with `R → Ω` injective. **The two named statements** (`PrimeStrip/ModelFibreStein.lean`, new debts.txt lines, **not verbatim published statements**): `SteinGaloisFibreTrans`: for schemes, `f : X ⟶ Y` proper, `X` reduced, `Y` locally noetherian with normal local rings, open immersions `Spec B ⟶ X` (dominant), `Spec B' ⟶ Y` compatible with `φ : B' → B` integral whose kernel is generated by an idempotent, every prime of `B` containing the kernel of an `R₀`-point to `Ω` (alg. closed, char `0`), and automorphisms `(γ, e)` of `X` over `f` transitive on the `Ω`-points of `B` over each `Ω`-point of `B'` ⟹ they are transitive on the connected components of every fibre of `f`. Sources: Stein factorisation and Zariski's connectedness theorem [EGA III₁] (4.3.1), (4.3.3) (Hartshorne III Cor 11.3, 11.5 in the projective case), transitivity of a finite group on primes over the invariants [Bourbaki AC] V §2 no. 2 Thm 2 (Mathlib `Ideal.exists_smul_of_under_eq`); none in `references/`, numbering **(verify)**; argument on paper only; **possibly false as formalised only through a slip in the hypotheses**; **without the idempotent-kernel condition it is false** (normalisation `𝔸¹ → ` nodal cubic `⊆ 𝔸²`, trivial group: all other hypotheses hold, the fibre over the node has two points). `SemistableNormal`: local rings of tfg's semistable models (`ModelCode.IsSemistable`) over a DVR are normal domains (normality of `O[u,v]/(uv − ϖⁿ)`, `O[u]`; étale ascent [Stacks 033C], faithfully flat descent [Matsumura CRT, Cor. to Thm 23.9] **(verify)**). **Formal (proved):** `modelFibreTrans_of_schemeFibreTrans` (special fibre vs scheme fibre), `schemeFibreTrans_of_iso` (conjugation along isomorphisms of `TempObj`); for `f : G₀ ⟶ H₀` between the `OrbGal` normal forms (`schemeFibreTrans_orbGal`): `f.ψ` proper, `𝒯_H` locally noetherian, normal local rings of `𝒯_H` (from `SemistableNormal` on the copies of `H`, transported along the copy inclusions), reducedness of `𝒯_G` (`j₁` scheme-theoretically dominant from the reduced `Spec B₁`, Mathlib `IsSchemeTheoreticallyDominant.isReduced`; semistability of `G` not used), `j_G`, `j_H` open immersions, `j_G` dominant, `f.φ` integral, `ker f.φ` generated by the idempotent of the copies of `B_H` killed by `f.φ` (`ker_eq_span_idem`, copy maps injective), primes of `B_G` contain kernels of geometric points (`exists_ker_le`; geometric points of the domain `B₁` are injective since `R → Ω` is), and **transitivity** (`exists_autOver`): for `t₁, t₂` on copies `s₁, s₂` with `t₁ ∘ φ = t₂ ∘ φ`, the Galois clause of `galOI` gives `σ` with `u₁ ∘ σ = u₂`; tfg's twisted automorphism `(OrbGal.twF, OrbGal.twψ)` for `c = s₁⁻¹ s₂` (model extension by the `galOI` clause, `OrbGal.exists_modelIso`) carries `t₁` to `t₂`; `twF ∘ φ = φ` by the `H`-equivariance `f.φ.f_σ` (no copy maps needed), `twψ ≫ f.ψ = f.ψ` by density of `j_G` (`𝒯_G` reduced). **Uses** of `galOI`: connectedness, Galois property and a geometric point of `B₁`, extension of automorphisms to the model, semistability of the level of `H` (only via `SemistableNormal`), scheme-theoretic dominance and open immersion of `j₁`, the normal form; not the universal coverings. **`Phase1StripHyp`**: the conjunct `PivModelFibreTrans D v` is replaced by `SteinGaloisFibreTrans.{0} ∧ SemistableNormal.{0}` (accessor `Phase1StripHyp.pivModelFibreTrans`); debts.txt line `PivModelFibreTrans` deleted. **What remains:** the two named statements (classical, not verbatim published); `ModelFibreTransOI` for nontrivial `A` (not needed for `thm311`, not attempted). Docstrings of `PivBadH3.lean`, `GalOI.lean` and of the theta modules that still describe `PivModelFibreTrans` as an open conjunct were **not** edited (they would rebuild the theta stack in CI); this row and `Input.lean` are authoritative. |
| `SemistableNormal` proved (WP-SSN) | not an IUT claim: commutative algebra of semistable models (§3.1 row 7) | **`SemistableNormal` PROVED** (`semistableNormal`, `PrimeStrip/SemistableNormalProof.lean`; standard axioms): every local ring of a semistable projective model over a DVR (tfg's `ModelCode.IsSemistable`) is an integrally closed domain. Proof: at `x`, the semistability clause gives an affine `U ∋ x`, `A = Γ(U)`, the prime `𝔭` of `x`, a ring `C` with étale maps `g : A → C`, `f : M → C` and a prime `𝔮` of `C` over `𝔭`, `M` the node `O[u,v]/(uv − ϖⁿ)` or `O[X]`. (a) `M` is an integrally closed domain: tfg's `Node.isDomain`, `Node.isIntegrallyClosed` (`ϖⁿ ≠ 0`; `O[u,v]/(uv − c) ≅ O[T, cT⁻¹] ⊆ K[T,T⁻¹]`), Mathlib's instance for `O[X]` ([Stacks, Tag 030A]); (b) `C_𝔮` is an integrally closed domain: tfg's `isDomain_localization_of_etale`, `isIntegrallyClosed_localization_of_etale` (étale ascent, [Stacks, Tag 033C], for a normal domain); (c) `A_𝔭 → C_𝔮` is flat (Mathlib `RingHom.Flat.localRingHom`) and local, hence faithfully flat, so `A_𝔭` is a domain and integrally closed by tfg's `isIntegrallyClosed_of_faithfullyFlat` (descent; Matsumura CRT Cor. to Thm. 23.9, numbering **(verify)**); (d) the stalk is `A_𝔭` (Mathlib `IsAffineOpen.isLocalization_stalk`). **Uses** of the model: only the semistability clause at `x` (not projectivity or flatness); of `O`: integrally closed domain, `ϖ ≠ 0`; the `O`-compatibility of `f`, `g` is not used. No IUT content. **`Phase1StripHyp`**: the conjunct `SemistableNormal.{0}` is removed; at `v ∈ V^bad` only `SteinGaloisFibreTrans.{0}` remains of WP-MFT (`pivModelFibreTrans_of_stein`; accessor `Phase1StripHyp.pivModelFibreTrans` kept). debts.txt line `SemistableNormal` deleted. **What remains:** `SteinGaloisFibreTrans` (named, not verbatim published, possibly false as formalised only through a slip in the hypotheses). |
| `SteinGaloisFibreTrans` proved from the Stein factorisation (WP-SGF, PR #148) | not an IUT claim: Stein factorisation, Zariski connectedness and Galois transitivity for proper maps onto normal schemes (§3.1 row 7) | **`SteinGaloisFibreTrans` PROVED** (`SteinGaloisProof.steinGaloisFibreTrans_of_stein`, `PrimeStrip/SteinGaloisProof.lean`; standard axioms) from the **one** new named statement **`SteinFactorisationAffine`** (`PrimeStrip/SteinGalois.lean`, new debts.txt line), which is **published**: [Stacks, Tag 03H0] (Theorem 37.53.4, *Stein factorization; Noetherian case*), read over `S = Spec R` with [Stacks, Tag 01LY] (Lemma 27.4.7: over an affine open `can` is `f⁻¹(U) → Spec Γ(f⁻¹(U), 𝒪_X)`); the formal statement keeps exactly two of its conclusions (`R → Γ(X, 𝒪_X)` finite; fibres of `X ⟶ Spec Γ(X, 𝒪_X)` preconnected, weaker than "geometrically connected"); quoted and checked on the Stacks site; also [EGA III₁] (4.3.3), (4.3.1) (EGA numbering **(verify)**, not in `references/`). Bourbaki's transitivity ([Bourbaki AC] V §2 no. 2 Thm. 2) is **Mathlib's theorem** `Algebra.IsInvariant.exists_smul_of_under_eq`, not a hypothesis. **Proved in Lean** (Mathlib language only, `PrimeStrip/SteinGaloisAlg.lean`, `SteinGaloisScheme.lean`, `SteinGaloisProof.lean`): (1) an affine `V ∋ y` with `Γ(Y, V)` a noetherian normal domain (`exists_affine_domain`, from `exists_isDomain_away`: a reduced `R_s`, `s` in all minimal primes not below `𝔭`, is a domain); (2) a basic open `D(c) ⊆ V` meeting `f(Spec B)` with `j_Y⁻¹ D(c) = D(b')` (`exists_common_basicOpen`); (3) generic points of `Spec B` lie over generic points of `Spec B'` (`isMinimalPrime_comap`, from the idempotent kernel, the prime covering and the transitivity); (4) the restriction `Γ(X, f⁻¹V) → Γ(Spec B, D(φ b')) = B_{φ b'}` is injective (`appLE_injective`: density of `Spec B`, `X` reduced, (3)); (5) on `B'_{b'} → B_{φ b'}`: injectivity, **invariants** (an element fixed by the automorphisms lies in `B'_{b'}`: its minimal polynomial over the generic point is separable, char `0`, with a single root since all geometric points over one injective point are conjugate, hence of degree `1`) and jointly injective geometric points (`bridge`); (6) the automorphisms `(γ, e)` over `f` give a **finite** group `G` of `Γ(Y,V)`-automorphisms of `Γ(X, f⁻¹V)` (`finite_algEquiv_of_forall_eq_zero`, via (4), (5)), with invariants `Γ(Y, V)` (normality of `Γ(Y, V)`, finiteness from Tag 03H0); (7) Bourbaki moves the prime of `x` to that of `x'`, equivariance of `f⁻¹V → Spec Γ(X, f⁻¹V)` (`toSpecΓ_secAut`), and the connected fibres of Tag 03H0 (`stein_affine`) conclude. The claim `Spec B = f⁻¹(Spec B')` of the paper argument is **not needed**. `Phase1StripHyp` at `V^bad` now takes `SteinFactorisationAffine.{0}` (accessors `Phase1StripHyp.steinGaloisFibreTrans`, `Phase1StripHyp.pivModelFibreTrans` unchanged for consumers); debts.txt line `SteinGaloisFibreTrans` deleted, the "possibly false as formalised" caveat is discharged. **Uses**: `SteinFactorisationAffine` is a statement about schemes only (no IUT data, no `D`). |
| κ-, `∞κ`-, `∞κ×`-coric structures and their Kummer theory (WP-KAPPA) | IUT I Rem 3.1.7 (i), (ii), Ex 5.1 (v); IUT III Rem 2.3.2, 2.3.3 | **No new named hypothesis, no debt** (PR #94, `Kappa/{Basic,InfKappa,Kummer,Genuine,GenuineKummer,Localize,Coordinate}.lean`). **Constructed from `D`:** `Emod D = ofJ j(E_F)` over `F_mod` (depends on `D` only through `j`), its 2-torsion polynomial `gMod D` (strictly critical points), and `MKappa D ⊆ F̄(x)`, `MInfKappa D`, `MInfKappaTimes D ⊆ \bar{L}_C = AlgebraicClosure (F̄(x))` with `U_L = F_mod^×`. Local versions at `(F_mod)_v` (`MKappaV`, …, `U_L` = units of `(F_mod)_v`). The `x`-coordinate of `ofJ j` is a **chosen coordinate** on `|C_L|`; the κ-coric sets do not depend on it up to the induced affine change of coordinate (`mem_MKappa_iff_model` for every `W/F̄` with `j(W) = j(E_F)`, `mem_MKappa_iff_EF` for `E_F` itself, `Kappa/Coordinate.lean`, proved). **Proved** (all genuine, by instantiating proved generic lemmas): Rem 3.1.7 (i) "`f`, `c·f` κ-coric ⇒ `c ∈ μ`" (`isOfFinOrder_of_mul`), "never both `f`, `f⁻¹`" (`not_inv`); Rem 3.1.7 (ii) "κ-coric ⇔ `∞κ`-coric on `\bar{L}·L_C`", the root-of-unity criterion for `∞κ×`, divisibility and `μ·P ⊆ P`, and **existence of a degree-4 κ-coric `f_sol` defined over `F_mod`** (`exists_fsol`, `exists_fsolV`, `fsol_defined_over_Fmod`); IUT III Rem 2.3.2 radial/coric decoupling `M^{∞κ×} → U_L μ/μ` with kernel `M^{∞κ}` (`decoupling`); **IUT I Ex 5.1 (v) cyclotomic rigidity for κ-coric Kummer classes**: `χ_*κ(f) = κ(g)` with `f` nonconstant κ-coric, `g` κ-coric ⇒ `χ = id`. Both of the paper's steps are used: `Q_{>0} ∩ Ẑ^× = {1}` (WP-C5's computation without the sign condition) and "the inverse of a nonconstant κ-coric function is never κ-coric" (IUT III Rem 2.3.3) (`eq_of_map_kummerQ_kappa`). Hence uniqueness of the isomorphism of cyclotomes for `κ(M^κ)` for any `Λ`, `S` (`rigidIso_unique_MKappa`, with `f_sol` as the nonconstant element); the κ-part of the localization poly-morphisms of IUT II Cor 4.8 (iii): for every `F_mod`-embedding `ι : F̄ ↪ \bar{(F_mod)_v}` (they exist, `nonempty_locEmb`), base change maps `MKappa D` into `MKappaV D v` (`mapKappa_mem`; generic `IsKappaCoric.map`, `IsInfKappaCoric.map`). **Deviations:** Kummer classes of `M^κ ⊆ k(x)^×` in `H¹(Q, Ẑ(1))` for one `Q` (the paper: `M^{∞κ}`, `lim→_H` over `π₁^{κ-sol}`); `μ_M ≅ ℚ/ℤ` not formalised; "restricts to a root of unity" for algebraic `f` is read through a power `fⁿ ∈ k(x)`. **Not done:** `M^⊛_{∞κ}(†D^⊚)` reconstructed from `π₁(†D^⊚)` ([AbsTopIII] Thm 1.9), `π₁^{κ-sol}` and Rem 3.1.7 (iii), (iv), "every element of `L` is a value" (Hensel), the `F^⋇_l`-labelled copies and the Kummer compatibility of the localization (IUT II Cor 4.7, 4.8), so Thm 3.11 (iii)(d) itself is still not stated |
| κ-solvable functions, `π₁^{κ-sol}`, values of κ-coric functions, Kummer compatibility of the localization (WP-KAPPA2) | IUT I Rem 3.1.7 (ii) ("every element of `L` appears as a value"), (iii), (iv); IUT II Cor 4.7 (ii), 4.8 (iii) | **No new named hypothesis, no debt** (PR #100, `Kappa/{Values,ValuesLocal,ValuesSol,KappaSol,KSolAut,KappaSolGenuine,KummerLoc,KummerLocGenuine}.lean`). **Proved:** (1) Rem 3.1.7 (ii) "every element of `L` appears as a value of some κ-coric rational function on `C_L` at some `L`-valued point of `C_L` that is not critical" for `L = F_mod` (`Genuine.exists_value_eq_Fmod`; elementary for `L` algebraic over `ℚ`: `f = 1 + α g/(x-a)^4`, no Hensel needed) and for `L = (F_mod)_v` (`Genuine.exists_value_eq_FmodV`, `Kappa/ValuesLocal.lean`: `α ∈ F_mod` of large valuation, the root of `(b-a)^4 = (α/(c-1)) g(b)` from Hensel's lemma via Mathlib's `HenselianRing` for local fields; `f` is even defined over `F_mod`); the point is read as an `L`-point of the coarse space `𝔸¹_x`; and for every solvably closed `L^□` between `L` and `\bar{L}` (`Genuine.exists_value_eq_sol`, `exists_value_eq_solV`, `Kappa/ValuesSol.lean`: `S₄` is solvable (proved, not in Mathlib), so a solvably closed field contains the roots of its quartics, in particular of `f_sol(x) = c`; `L^□` is an explicit argument). (2) Rem 3.1.7 (iii), (iv) on the field side, `L = F_mod`, `\bar{L} = F̄`, `\bar{L}_C = AlgebraicClosure (F̄(x))`, `F_sol = Iut.solvableClosure`: `F̄(x)/F_mod(x)` algebraic (so `\bar{L}_C` is an algebraic closure of `L_C`), every `σ ∈ Gal(\bar{L}_C/L_C)` acts on `F̄(x)` through its coefficients (`KSol.apply_algebraMap`) and preserves `M^{∞κ}` (`apply_mem_MInfKappa`: the action underlying `π₁^{κ-sol} ↷ M^⊛_{∞κ}`); κ-solvable elements, `L_C(κ-sol)` (generated **over `L_C`**: the paper's exact sequence presupposes `L_C ⊆ L_C(κ-sol)`), its normality and the tautological exact sequence (`exact_sequence_mod`); κ-sol-open subgroups, `Aut^{κ-sol}`, `Out^{κ-sol}`, the conjugation square (commutes **by construction**) and "center-free ⇒ cartesian" (`cartesian_mod`, center-freeness a **hypothesis**, not proved; no consumer, so no debt); `pairIso` (a formal compatibility statement only: normality of `PiKSol = π₁^{rat/κ-sol}`, `γ` bijective on `M^{∞κ}`, and the formal identity `γ(πf) = (γπγ⁻¹)(γf)`; since `M^{∞κ} ⊆ L_C(κ-sol)`, `PiKSol` acts trivially on `M^{∞κ}` and the relevant action is that of `Gal(\bar{L}_C/L_C)`, i.e. of the quotient `π₁^{κ-sol}`; it does not construct the symmetrizing isomorphisms). Terminology (IUT I Ex 5.1 (v)): `Gal(\bar{L}_C/L_C(κ-sol))` is `π₁^{rat/κ-sol}`, `π₁^{κ-sol} = Gal(L_C(κ-sol)/L_C)` is the quotient, `outMap` is the κ-sol-outer representation `π₁^{κ-sol} → Out^{κ-sol}(π₁^{rat/κ-sol})`. (3) Kummer compatibility of the localization, field side (`kummer_loc`): for every `F_mod`-embedding `ι : F̄ ↪ \bar{(F_mod)_v}`, every extension `Φ : \bar{L}_C → Ω'` and `n ≥ 1`, the restriction `Gal(Ω'/\bar{(F_mod)_v}(x)) → Gal(\bar{L}_C/F̄(x))` is continuous and `res^* Φ_* κ_n = κ_n ∘ ι_*` on `F̄(x)^×` (generic `KummerLoc.kummer_res`). **Not done:** the center-freeness of `Gal(\bar{L}_C/L_C(κ-sol))` (= `π₁^{rat/κ-sol}`) (IUT I Lemma 2.7 (vi), (vii), [NodNon] Thm C); the linear disjointness of `L_C(C_K)` and `F(μ_l)·L_C(κ-sol)` (Rem 3.1.7 (iii)); the profinite topologies of `Aut^{κ-sol}`/`Out^{κ-sol}`; the labelled copies `j ∈ LabCusp(†D^⊚)` with their symmetrizing isomorphisms (needs `π₁(C_K)` and its cusps compared with these Galois groups); the group-theoretic `M^⊛_{∞κ}(†D^⊚)` from `π₁(†D^⊚)` ([AbsTopIII] Thm 1.9; not added as a named hypothesis since nothing consumes it, as for WP-C4), hence the compatibility with the *group-theoretic* Kummer isomorphisms. So Thm 3.11 (iii)(d) is still not stated |
| poly-isomorphisms of the κ-coric pairs induced by isomorphisms of `D^⊚`s; IUT III Thm 3.11 (iii)(d), κ-part (WP-IIID) | IUT III Thm 3.11 (iii)(d) (`references/iut3.txt` l.9286–9321, quoted in `Kappa/Thm311iiid.lean`); IUT I Ex 5.1 (i), (v); IUT II Cor 4.7 (iii), 4.8 (iii) | **No named debt since WP-SGA** (PR #104 introduced `AbsTopIIIThm19Rat`, §3.1 row 23; PR #107 proved it, see the next row; `Kappa/Thm311iiid.lean`). **Definition:** `kapPoly pr a eA eB ⊆ π₁^{rat} = GalMod D`, for `a : A ⟶ B` an isomorphism of `D^⊚`s and identifications `eA`, `eB` with `B(π₁(C̲_K))⁰`: the `γ` with `pr γ ∈ N(π₁(C̲_K))` whose conjugation carries `eA ∘ a⁻¹` to `eB` up to isomorphism; it uses `A`, `B` only through `eA`, `eB`, the class of `a` and `pr`, and no `F^{⊢×μ}`-prime-strip. **Proved:** `kapPoly_nonempty` (`pr` surjective + `HShell.AllRelated`, Phase I `Mmod.allRelated`), `kapPoly_comp`, `one_mem_kapPoly`, `kapPoly_mul_ker` (the kernel indeterminacy of Ex 5.1 (i)), `apply_mem_MInfKappa_iff`, `apply_mem_MInfKappaTimes_iff` (every `γ ∈ π₁^{rat}` is bijective on `M^{∞κ}`, `M^{∞κ×}`; content WP-KAPPA2's `apply_mem_MInfKappa`), `piKSol_apply_of_mem_MInfKappa` (action factors through `π₁^{κ-sol}`), `locPhi_comp`, `loc_image_eq` (the localization poly-morphism at `v ∈ V^non` is stabilized by `π₁^{rat}`), `loc_mem_MInfKappaV`; bundled as `Thm311iiidKappa`, a conjunct of `Thm311iii` (with `pr = Kappa.Genuine.prRat D` since WP-SGA; before, `h.prRat`, chosen from the conjunct of `Phase1Hyp`). **By construction:** the pair is the genuine one (the same for every `D^⊚`), and the compatibility with the horizontal arrows holds because nothing depends on an `F^{⊢×μ}`-strip. **Not done:** the group-theoretic construction from an abstract `π₁(†D^⊚)`, the labels `j`, `V^arc`, the Kummer classes in `lim→_H H¹(H, μ_Ẑ)` and the compatibility of `γ` with them, the evaluation maps of (ii)(c). So `Thm311iii` contains a **partial** (iii)(d) |
| the natural surjection `π₁^{rat}(C_{F_mod}) = Gal(\bar{L}_C/F_mod(x)) ↠ π₁(C_{F_mod})` (WP-SGA) | IUT I Ex 5.1 (i) (`references/iut1.txt` l.7445–7458: "equipped with its natural surjection to `π₁(†D^⊛)`"); the former §3.1 row 23 | **Proved, no named hypothesis; the debt `AbsTopIIIThm19Rat` is discharged** (PR #107, `Kappa/RatSurj.lean`, `Kappa/RatSurjMod.lean`, `Kappa.Genuine.absTopIIIThm19Rat`). **Construction:** generic (`KSol`, for `L`, `k = L̄`, `Ω` algebraically closed and algebraic over `L(t)`, `t` transcendental over `L`, an `L`-embedding `ι : k → Ω`). `ratLift : k(x) → Ω` (`c ↦ ι c`, `x ↦ t`); `omEquiv : \bar{L}_C ≃+* Ω`, an extension of `ratLift` (**a choice**, `IsAlgClosure.equiv`); `galLCEquiv : Gal(\bar{L}_C/L(x)) ≃ₜ* Gal(Ω/L(t))` (conjugation, `galConj`, Krull topologies); `toPi1`: the quotient `Gal(Ω/L(t)) = H ↠ H ⧸ ⟨⟨S⟩⟩`. At `D`: `Ω = K(Ē_mod)^alg`, `t = x`, `H = ⊤`, `S` = inertia (curves-jacobian's `hemiData (curveMod D.E)`), and `ι = constFmodEquiv⁻¹`, the identification `F̄ ≅ constFmod` that `piCmodPr` already uses. Then `prRat D = genuinePi1HemiEquiv⁻¹ ∘ toPi1 ∘ galLCEquiv`. It depends on `D` only through `F_mod`, `F̄`, `j(E_F)` (via `curveMod D.E`) and the two choices `constFmodEquiv` and `omEquiv`. **Proved:** `continuous_prRat`, `prRat_surjective` (both formal from `galLCEquiv` being an isomorphism and the quotient map), `piCmodPr_prRat` (`piCmodPr ∘ prRat = coef`, from `galLCEquiv_apply_ι`). **Not claimed:** that `prRat` is independent of the choice of `omEquiv`; the group-theoretic reconstruction of [AbsTopIII] Thm 1.9 (still replaced by `Mmod.allRelated`). The name `AbsTopIIIThm19Rat` is historical: the statement proved is the classical surjection, not [AbsTopIII] Thm 1.9 |
| archimedean places, caveat H5 (WP-ARC) | IUT I Ex 3.4, Ex 5.4 (iv); IUT II Def 4.9 (v), Cor 4.10 (iv); IUT III Prop 3.2 (ii), Thm 1.5 (iii), Thm 3.11 (i) | **One new §3.1 debt** (`LatticeUniformization`, row 21), no IUT-internal hypothesis (PR #91, §4 WP-ARC). **Proved:** `uniformization_equation`, `g2V_cube_sub_ne_zero`, the localisation ingredients (`nonempty_arcLocEmb`, `arcLocEmb_curve`, `dense_range_arcLocEmb`), `ker_kummerArcN`, `blackArcOfModel`, `norm_sq_arcTprod`, `image_act_arcIntegral`, `biCoricArc_eq_univ`, `restrict0Full_etalePicture`, `fmuArcInduced_eq_or`, `fmuArcInduced_not_full` (`F^{⊢×μ}`-level of Thm 1.5 (iii) at `V^arc`); under row 21: `lamV_g₂`, `lamV_g₃`, `lamV_equation`. **By construction (not proofs of the paper):** `horizArcVdash_surjective` (the archimedean portion `horizArc` of a horizontal arrow is the full poly-iso of constituents carrying `D⊢_w`; a modelling choice, not derived from WP-T's `horiz`), `Raw.arcIntegralF_map_run` (constant functor). **Not done:** `F^⊚|_v ≅ C_v` at `V^arc` (needs [AbsTopIII] Cor 2.8, 2.9 or the bijectivity of `z ↦ (℘, ℘')`; reason in `PrimeStrip/ArcLoc.lean`), hence `ψ^NF` at `V^arc`; vertical arrows at `V^arc`; archimedean Gaussian monoids (IUT II Prop 4.3, 4.4) and log-volumes; WP-ii at `V^arc` |
| archimedean localisation, `ψ^NF` and log-volumes (WP-ARC2) | IUT I Ex 5.4 (iv), (v), Cor 5.3 (ii); IUT III Prop 3.9 (i)–(iii) at `∞`, Rem 3.1.1 (ii) | **One new §3.1 debt** (`WeierstrassAnalyticIso`, row 22), no IUT-internal hypothesis (PR #98, §4 WP-ARC2). **Proved (no hypothesis):** `ambStr` is an Aut-holomorphic structure (`ambAut`, `ambHol_comp`), `weierT_mem`, `closure_range_arcLocEmb`, `arcLocSpace_X`; `arcProj_image_arcIntegral`, `arcPacketVol_smul`, `arcProcVol_smul`, `ArcReading.arcPacketVol_act`, `arcPacketVol_neg`, `sum_arcSummandWeight`; `logVol_closedBall_of_isometry`, `logVol_Karc`, `deg_eq_logVol_all`. **Under rows 21, 22:** `arcLocSpaceIso`, `fCircLocArcIso : F^⊚|_v ≅ F_v`, `HT.psiNFArc_nonempty`, `HT.psiNFArc_toD_bijective` (the latter from the proved Cor 5.3 (ii) at `V^arc`). **By definition / construction (not proofs of the paper):** the Frobenioid of `F^⊚|_v` is `C_v` (iut's archimedean Frobenioid exists for `ℂ` only; the completion is `ℂ` by `closure_range_arcLocEmb`); the Kummer structure of `F^⊚|_v` is read through the Weierstrass isomorphism, so its compatibility holds by construction; `HT.psiNFArc` is the full set (as in Ex 5.4 (iv)); `arcPacketVol_arcIntegral` (normalisation); `Raw.arcNvolF_map_run` (constant functor). **Not done:** [AbsTopIII] Cor 2.8, 2.9; the archimedean `D-NF`-arrow; the normalisation by the local holomorphic integral structures (discrepancy of Rem 3.9.1 (ii)); the identification with the radial log-volume of [AbsTopIII] Prop 5.7 (ii) **(verify)** |
| vertical arrows, `D-NF` arrow, factor `π` at `V^arc` (WP-ARC3) | IUT III Thm 1.5 (iii), Thm 3.11 (i) last clause; IUT I Ex 3.4 (ii), Ex 4.3 (iii), Def 4.1 (v), Def 5.5 (i)(d), Cor 5.3 (ii); IUT III Rem 3.9.1 (ii), Prop 3.9 (i), (iii) at `∞` | **No new debt** (PR #105, §4 WP-ARC3). **Proved (no hypothesis):** `vertArcVdash_apply` (no choice of point), `vertArcVdash_id_or_conj`, `vertArcVdash_ne_tmSq`, `vertArc_strictly_smaller` (the vertical arrows induce only `id`/`conj` on `D⊢_w`; `tmSq : z ↦ z·|z|` is induced horizontally — that side **by construction** of `horizArc`); `toReal_div_image_eq`, `arcComponentVol_packetCoord`, `isComplex_sectInf`, `arcComponentVol_Karc`, `arcPacketVol_Karc`, `exists_arcRegion`, `arcPacketVol_unitBalls` (one-label packet log-volume = `(1/[F_mod:ℚ]) Σ_v (weight_v/[K_v:ℝ]) logVol_v − log π`; the holomorphic `⊕ O_{K_v}` has `−log π`). **Under `Phase1StripHyp`:** `vertArcVdash_image`, `biCoricAll_eq_univ`, `restrictAll_etalePicture` (now the third conjunct of `thm311_i`, vertical and horizontal arrows at `V^arc`), `biCoricAll_eq_prod`. **Under rows 21, 22 (pass-through):** `phiNFArcDot` (= inverse of `arcLocSpaceIso`), `phiNFArc`, `HT.phiNFArcJ`, `HT.psiNFArc_liesOver`, `_liesOver_unique` (from the proved Cor 5.3 (ii) at `V^arc`), `_eq_liesOver`. **Formal / by construction (not proofs of the paper):** `phiNFArc_eq_univ`, `HT.phiNFArcJ_eq_univ` (`φ^NF_{•,v}` is an isomorphism; `α`, `γ` range over all isomorphisms), so the lying-over condition at `V^arc` is vacuous; `vertArcD` is a projection of the log-link (by definition). **Not done:** `β ∈ Aut_ε(D^⊚)` (other archimedean valuations); the target `C(D^⊚, w)` is the `X_v`-level space, not the orbispace of `C_v` (H5); the `F⊢×μ`-level of the vertical arrows at `V^arc`; packets with two or more labels (factor `2` of Rem 3.9.1 (ii)(a)); radial log-volume **(verify)** |
| `Phase1Hyp`, `thm311` (WP-30) | IUT III Thm 3.11 (i)–(iii) | **Assembly, PR #89, `Multiradial/Thm311.lean`; status document `Plans/Phase1Status.md`.** `Phase1Hyp D := Phase1StripHyp D ∧ hEl ∧ hDGC ∧ CanLift27ArithNonCM` (own debts.txt line). These are exactly the inputs used: `Phase1StripHyp` by the last clause of (i); `hEl`, `hDGC` by `kumMOD` in (ii)(c). `hS` is **derived** from `hDGC` (`Phase1Hyp.belyiCuspSpec`, via `belyiCuspSpec_oncePunctured` and the rational 6-torsion of Def 3.1 (b)). `hj` is **derived** from `CanLift27ArithNonCM` (`Phase1Hyp.hj`, `j_notMem_excJ`). **WP-HJ (PR #150):** `Phase1Hyp` now has `CanLift27ArithNonCMAlgClosed` in place of `CanLift27ArithNonCM`, and `hj` is derived from it with IUT I Def 3.1 (d) (`CKu_core`) and the proved ascent `CoreAscent.isCoreOf_hemi_baseChange`; the text of this row below describes the state before WP-HJ. `CanLift27ArithNonCM`: [CanLift] Prop 2.7 counts the 4 arithmetic classes via [Take2] Thm 4.1 (i); the identification with `excJ` and the form over non-closed fields are **(verify)**. No IUT-internal or flagged debt is used. `thm311 (h) : Thm311i D h ∧ Thm311ii D h ∧ Thm311iii D`: the statements of `thm311_i` (WP-Λ2; since WP-ARC #91 with a third conjunct, the whole strips with their `V^arc`-part via `biCoricArc`, horizontal arrows only, under `Phase1StripHyp` alone; `LatticeUniformization` is not used), of the separate WP-K/WP-ii lemmas at the `n`-th column (`thm311_ii_a_upperSemi`, `_a_kummer`, `_a_packet`, `_a_vol`, `_b_equivariant`, `_b_log`, `_c_MOD`, `_c_nonInterference`, `_c_logKummer`; there is no single `thm311_ii`), and of WP-iii's partial results `thm311_iii_a` and `fmod_unit_insulated` (`V^non` only), written out; proofs are the existing theorems. **Nothing new is proved.** `Thm311iii` has since gained the conjuncts of WP-IIIC (PR #108, (iii)(c) at `V^bad`, with `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`) as an antecedent inside the conjunct, not in `Phase1Hyp`) and WP-κ ((iii)(d)κ, the κ-coric part at `V^non`); see `Plans/Phase1Status.md` §6.1. By-construction / by-definition conjuncts (`thm311_ii_a_upperSemi`, `thm311_ii_c_MOD`, the fullness of `horiz` behind `kumConj_image`; part 1 of (i) is formal given `run`) are labelled in the docstrings. **Possibly vacuous:** no `InitialThetaData` is constructed, and `CanLift27ArithNonCM` is possibly false as formalised (over non-closed fields). `#print axioms thm311`: `propext`, `Classical.choice`, `Quot.sound`. WP-30b (PR #113): closure report `Plans/Phase1Closure.md` (re-run with `scripts/phase1_closure.sh`: debts reached, model-layer definitions, shell-lint entries of the closure), comparator challenge `Plans/Phase1Status.md` §6.1, comparison with `thetaPilotOn` §6.3 (`Multiradial/ThetaPilotCompare.lean`: the same theta values in the same tensor factors; the regions are not compared, since `thm311` has no theta-pilot region) |
| `hj` (j not exceptional) | a condition on `D`, not a theorem | not an assumption of Phase I at all: a hypothesis on the initial Θ-data (no debts.txt line, correctly) |
| every cited IUT result: IUT I Cor 5.3, 5.6, Prop 4.x/6.x, Cor 6.10, 6.12; IUT II Cor 1.10–1.12, 3.5, 4.5–4.11; IUT III Prop 1.2, 1.3, Thm 1.5, Prop 2.1, Thm 2.2, Cor 2.3, Prop 3.2–3.10 | | proved in WP-H…WP-K below, using only §3.1. **WP-T (PR #74):** IUT II Cor 4.10 (iii) (nonempty full poly-iso), (iv) at `V^non` (unit portions are the full poly-iso), Rem 4.10.3 (iii), IUT III Def 3.8 (i) / Rem 3.8.1 (Θ-pilot ↦ q-pilot) are proved for the strips of `D`, with no hypotheses, relative to the modelling choice `FRlfBlackData.SIso` (`ℝ_{>0}`-scaled global part, Cor 4.10 (v)). Cor 4.10 (vi) and Cor 4.11 hold by construction or are combinatorial. Not yet for the strips of an `HT` (§4 WP-T). **WP-Λ (PR #81):** IUT III Prop 1.3 (i), (ii) (a log-link of Hodge theaters is determined by, and exists over, every isomorphism `Ξ` of the associated `D`-data: `HTLogLink.toD_bijective`) and Thm 1.5 (i) (vertical coricity, full: `vert_toD_bijective`, `vertCoric`) are **proved** for the object-level `HT`, from IUT I Cor 5.3 (ii) (`FStrip.isoClassToD_bijective`) with the Phase I inputs of `Phase1StripHyp`; no new hypothesis. Thm 1.5 (ii) (`horizCoric`) is a restatement of WP-T; `ht_toDHT` holds by construction (copies); Thm 1.5 (iv) only as functoriality of WP-A1's log-shells for all `D⊢`-isomorphisms (not the paper's specific poly-isomorphisms); non-commutativity (Rem 1.4.1 (i)) only at the field level (`log_theta_not_commute` on `logColumnKv`). Not done: Prop 1.3 (iii), Thm 1.5 (iii) vertical part and Kummer isos, (v). **WP-Λ2 (PR #85, `Lattice/BiCoric.lean`), all at the `V^non`-parts of the `D⊢`-prime-strips.** Proved with no new hypothesis: IUT II Cor 4.10 (iv), last sentence (`horiz_dLink_surjective`, `horizVdash_surjective`: the horizontal arrows induce the full poly-iso of `D⊢_△`). The proof lifts `Aut(G_v)` to `G_v ↷ O^{×μ}` through the group-theoretic `O^{×μ}(G_v)` and local class field theory (`liftFmu`). Also proved: Cor 4.11 (i) / Thm 1.5 (iii) at the `D⊢`-level (`biCoric_eq_univ`: the composites along paths of the lattice are the full poly-iso; it uses `vert_nonempty`, under `Phase1StripHyp`). Proved: IUT III Thm 3.11 (i) last clause (`restrict0_etalePicture`, `thm311_i`). Since both sides are full, its content is `biCoric_eq_univ`. `vertVdash_image` (vertical part, from `vertCoric`). Thm 1.5 (iv) `D⊢` row (`biCoricLogShell_eq`, functoriality of WP-A1). **By construction:** `n,mD⊢_△` is the tautological `D⊢`-strip for every vertex, because WP-T's strips are built from `D`. Not done: the `F^{⊢×μ}`-level of (iii) (the functorial `F⊢×μ_△(D⊢)`, the Kummer isos `n,mF⊢×μ_△ ⥲ F⊢×μ_△(n,mD⊢_△)`, "strictly smaller"), `V^arc` (WP-T's `F^{⊢×μ}`-strips carry no `TM^⊢`-object), (iv) `F^{⊢×μ}` row and compatibility with Prop 1.2 (viii), (v), Prop 1.3 (iii) |
| `PivCountable` at `V^bad` (WP-CTBL) | countability of the tempered group: [SemiAnbd] Def 3.1 (i), Rem 3.1.1, Ex 3.10 (André's group; not tfg's pointed Galois objects) | **`PivCountable` proved from the new named debt `PivLevelCofinal`** (PR #118, `PrimeStrip/PivLevelCofinal.lean`); `Phase1StripHyp` now contains `PivLevelCofinal` instead of `PivCountable` (`Phase1StripHyp.pivCountable`); the consumers still take `PivCountable` (pass-through). **Proved (generic, any `[Spec R / A]`):** `isEquivariant_of_subsingleton` (morphisms of levels with models out of a level with trivial `H` are equivariant), `exists_universalObj_pt` (tfg's universal object `U_Lv` of such a level, pointed over a geometric point, maps to every tempered object whose level `Lv` dominates compatibly with geometric points; tfg's `exists_hom_fibreMap`), `hctbl_of_levelCofinal` (`hctbl` from `LevelCofinal`, with `tempHctbl_of_cofinal` and `nonempty_fibre_galClassO`); at `X̲_v`: `subsingleton_DGv_A` (the orbifold group `A` is trivial, so trivial-`H` levels are not excluded by type), `pivCountable_of_levelCofinal`. **`PivLevelCofinal D v` := `LevelCofinal` for the Galois presentation of `X̲_v`:** a sequence of levels with models with trivial `H` (noetherian `T₀` quasi-sober connected special fibre of dimension `≤ 1`, a geometric point) such that every level of every orbifold Galois object, at every geometric point, receives a morphism of levels with models from one of them. It depends on `D` only through `X̲_v` over `K_v` (Galois presentation `DGv D v`) and `Ω`; no covering space, no base point. **No published source in this form** (expected true; not shown false). Expected proof: (1) finitely many connected finite étale covers of `X̲_v` of each degree ([SGA1] Exp. IX Thm 6.1, Exp. XII/XIII; finitely many extensions of `K_v` of each degree); (2) countably many projective models up to domination (semistable reduction over finite extensions, resolution of indeterminacy by blow-ups of closed points, Liu AGAC §9.2; finite residue fields) — (2) is not stated in this form in the literature known to us. **Not done:** a Lean proof of `PivLevelCofinal` (needs both inputs, neither in the stack); the docstrings of `PrimeStrip/PivTemp.lean`, `PivBad.lean` (heavy upstream modules, not edited to avoid a full rebuild) still call `PivCountable` a debt |
| `PivLevelCofinal` at `V^bad` (WP-PLC) | none in this form (WP-CTBL); see the four new rows of §3.1 row 7 for the sources of its inputs | **`PivLevelCofinal` proved** (PR #129, `PrimeStrip/PivLevelCofinalModels.lean`, `pivLevelCofinal_of_classical`) from four new named debts at `X̲_v`: `PivEtaleCountable` (countably many connected finite étale `R`-algebras up to isomorphism; **not published in this form**), `PivRegularModel` (a good model of each nontrivial connected cover), `PivResolveIndet` (every model `(c₁, j₁)` over `O` of a cover with a good model is dominated by a good model), `PivModelsCountable` (good models countable up to `j`-compatible isomorphism; **not published in this form**). A *good model* (`IsGoodModel`) of `B`: `c` a closed subscheme of `ℙ^m_O`, `j : Spec B → c` over `O`, all stalks regular local rings, `j` an open immersion and scheme-theoretically dominant, special fibre connected of dimension `≤ 1`. All four expected true, none shown false. `Phase1StripHyp` now contains the four instead of `PivLevelCofinal` (`Phase1StripHyp.pivLevelCofinal`). **Proved (generic):** `exists_comp_evalRingHom` (a ring map from a finite product to a domain factors through one factor); `trivLevel`, `mkLevel` (levels `(C.B, ⊥)` with a model; **by construction**); `evAlg` (`R`-linearity of `ev_x` for trivial `A`; by construction), `exists_evAlg_comp` (points of the induced level), `levelHomInd` (map `(f ∘ ev_x, ψ ≫ inc_x)` into tfg's induced level; by construction); Step 1 `levelCofinal_of_dominated` (`LevelCofinal` from a countable nonempty set of good levels dominating all models of connected covers; uses of `galClassO` only: `B₁` connected, `j₁` over `O`, `X ≅ OrbGal.obj`); Step 2 `exists_dominated_of_classical` (`classicalLevels` from the four statements); `levelCofinal_of_classical`. **Not done:** Lean proofs of the four statements (no blow-ups, smooth compactifications or étale fundamental groups of curves over `p`-adic fields in the stack); the combination steps inside each statement (listed in the module docstring) are not formalised |
| `PivEtaleCountable`, `PivModelsCountable` at `V^bad` (WP-ETC) | `PivAbsGaloisTFG`: Jannsen–Wingberg 1982 (`p ≠ 2`), Diekert 1984 (`p = 2`), NSW Thm 7.5.14 **(verify)**; `SmoothCurvePi1TFG`: [SGA1] Exp. XIII Cor. 2.12 (not verbatim: needs the smooth compactification and tameness in characteristic 0) | **`PivEtaleCountable` proved** (PR #132, `PrimeStrip/PivEtaleCountable.lean`, `pivEtaleCountable_of_published`) from two new named debts: `PivAbsGaloisTFG D v` (`Gal(K̄_v/K_v)` topologically finitely generated) and `SmoothCurvePi1TFG` (independent of `D`: `π₁ᵉᵗ` of a smooth affine curve over an algebraically closed field of characteristic `0` is topologically finitely generated, at `Ω`-rational geometric points). Depends on `D` only through `K_v`, `E_v`, `(ℓ, M)`. **Proved (generic, std axioms):** `Genuine.isDomain_algebraicClosure_tensor` (geometric integrality of the model curves `(E, ℓ, M, false)`: `k̄ ⊗_k R` is a domain, from `Genuine.exists_mem_Hgp_restrict`'s field `k(Q_ℓ)` and infinite Galois theory); `topFG_of_exact` (extension of topologically finitely generated profinite groups); `connectedSpace_pullback_of_isDomain`, `toGaloisGroup_surjective_of_isDomain` (`Π_X → G_k` onto); `topFG_pi1_of_homotopyExact` (with pi1's proved homotopy exact sequence SGA1 IX.6.1); `exists_countable_iso_reps` (belyi's finiteness of bounded-degree objects); `exists_etaleCode`, `nonempty_algEquiv_of_iso`, `exists_countable_etaleCodes`; `ringKrullDim_tensor_of_isAlgebraic`. **`Phase1StripHyp` not changed** (WP-GALOI, #130, reworks it concurrently): the conjunct `PivEtaleCountable D v` can be replaced by the two inputs in a follow-up. **`PivModelsCountable` NOT reduced:** the published route (Liu 9.2.7: every model is dominated by iterated blow-ups of a fixed regular model at closed points; 9.2.2, 9.3.8: good models are contractions of those; countably many closed points over a finite residue field) needs blow-ups of `ModelCode` schemes, which neither Mathlib nor tfg provides; it stays a named debt, **not published in this form**, expected true |
| `DeltaXFinGenV` at `V^bad` (WP-DXF) | `SmoothCurvePi1TFG`: [SGA1] Exp. XIII Cor. 2.12 (not verbatim: needs the smooth compactification and tameness in characteristic 0; quoted from memory, SGA1 not in references/) | **`DeltaXFinGenV D v` proved** (PR #134, `MonoTheta/DeltaXFinGen.lean`, `deltaXFinGenV_of_published`) from WP-ETC's named `SmoothCurvePi1TFG` alone; **no new named statement**; debts.txt line `DeltaXFinGenV` removed. Depends on `D` only through `K_v` and `E_v` (the Galois data `DGXv D v = galoisData E_v 1 ⊥ false` of `X_v`). **Proved (generic, std axioms):** `piBcToDelta`, `piBcToDelta_surjective` (continuous surjection from the Galois model `Π(D_{k̄})` of curves-jacobian's base change `baseChange D` onto `Δ_U = deltaPi D`: restriction maps inertia elements to inertia elements, `resK₀_mem_S`, `ambientKernel_baseChange_le`; elements of `H` fixing `k̄` are automorphisms over `k̄(t)`); `topFG_deltaPi_of_etale` (pi1's proved SGA 1 V.8.2 comparison `GaloisData.equivPi1Spec : π₁ᵉᵗ(Spec R_{k̄}) ≃ₜ* Π(D_{k̄})`, needs `H ≤ H_L`, true for `X_v` by definition, `DGXv_H_le_HL`); `topFG_deltaPi_of_smoothCurvePi1TFG` (`R_{k̄}` a smooth domain of Krull dimension 1 over `k̄`: pi1's `smooth_R`, `ringKrullDim_R`; `k̄`-point by the Nullstellensatz; change of base point by pi1's `nonempty_fundamentalGroup_continuousMulEquiv`); `topFG_of_surjective`. **Honesty notes:** `Spec R_{k̄}` is the coordinate ring of the base-changed Galois data, not identified with the scheme `E_v ⊗ K̄_v ∖ {O}` (not needed: `SmoothCurvePi1TFG` is stated for all smooth affine curves); `Π(D_{k̄}) → Δ_U` is only proved surjective (it is an isomorphism, cf. curves-jacobian's `deltaXEquivPiBc` for the inertia at all places; not needed). Consumers `isClosed_thetaKernel_Xv`, `thetaCommTempV_of_top`, `etThCor219Cyc_thetaClassV_of_top` now take `SmoothCurvePi1TFG.{0}` instead of `DeltaXFinGenV D v`. `ThetaCommTempV` remains **reduced, not proved** (other inputs unchanged) |
| `TempDenseV` at `V^bad` (WP-TDV) | [SemiAnbd] §6, `references/semianbd.txt` l.3436–3446 (citing [André] §4.5) | **`TempDenseV D v` NOT proved outright; proved** (PR #135, `MonoTheta/TempDenseKer.lean`, `tempDenseV_of_tempEtaleDenseV`) **from the new named debt `TempEtaleDenseV D v`** (§3.1 row 30: dense range of tfg's comparison map `temperedToEtale` at `Vv D v`, published for André's group, model caveat, possibly false as formalised) and the pass-through #7 `PivCountable`, `PivGalSurj` (only through one change of base point `nonempty_fibreIso_V`); debts.txt line `TempDenseV` removed, line `TempEtaleDenseV` added. **Proved (generic Galois data, scheme case `H_L = H`, `O` a complete DVR, a base point `V' ≤ x.A` over a `k`-rational point `x`; std axioms):** `exists_decomp_fix` (for finite `S ⊆ Ω` a finite `T ⊆ k̄` such that every `g ∈ G_k` fixing `T` is the image of a Galois element of `D_{V'}` fixing `S`; iut's `DecompLift.exists_decomp_lift` for `F(S)/F`, tfg's `apply_mem_iff_of_le`); `exists_ker_mul_mem` (from `TempDenseAt` at `V'`: for `h₀ ∈ H` over `1 ∈ G_k`, an element of `Ker(augT)` with `tempToPi` in `Fix(S)·h₀`, by correcting an approximation with a Galois element); `denseRange_tempToDelta_of_tempDenseAt` (Krull topology: `krullTopology_mem_nhds_one_iff`, fixers of finite bases); `denseRange_tempToDelta_of_iso` (density of `Δ^tp` moves along `η : F_V ≅ F_{V'}`, `tempToPi_conjEquiv_symm`); `denseRange_tempToDelta_of_etale` (generic: dense range of `temperedToEtale` at `V` + rational point + `η` to some `V' ≤ x.A` ⟹ dense range of `tempToDelta` at `V`). At `Π_v`: **`tempDenseV_of_tempEtaleDenseV`**, **`tempDenseV_of_pivTempDense`** (the converse of WP-VLINE's `pivTempDense_of_tempDenseV`, which `TempDenseBasePoint.lean` had left open), `tempEtaleDenseV_of_tempDenseV` (converse; `augTemp_surjective`, `etaleToPi` a homeomorphism). So, given #7, `TempDenseV`, `PivTempDense` and `TempEtaleDenseV` are equivalent. **Inputs actually used:** `Π^tp` only through `tempToPi`, `augT`, `galoisToTempered` at `V'` and `FibreIso.conjEquiv η`; the rational point (`pivRatPoint`, the point at infinity of the model curve) only through its place and residue data. A reduction for tfg's model; **not** a proof of [SemiAnbd] §6 or [André] §4. **Remaining (precise):** `TempEtaleDenseV D v` (§3.1 row 30). Works for `galO` and `galOI` alike: no property of the Galois class is used here (it enters only through `nonempty_fibreIso_V`, i.e. through `PivGalSurj`). **Caveat:** the reduction uses `PivGalSurj`, which since WP-GALOI is `GalFibreSurjOI` (not proved, no refutation known); its galO form is refuted (WP-GFS2); `TempEtaleDenseV` is from the same source as `TempDenseV` ([SemiAnbd] §6) and no closer to a published statement |
| `TempEtaleDenseV` at `V^bad` (WP-TED) | [SemiAnbd] §6, `references/semianbd.txt` l.3436–3446 (citing [André] §4.5); not a claim of IUT I–III | **`TempEtaleDenseV D v` proved** (PR #140, `MonoTheta/TempEtaleDense.lean`) **from transitivity of `Π_v` on the fibres at `Vv D v` of the objects of a class `𝒢 ⊆ galO` with (dom)** (`tempEtaleDenseV_of_trans`, no named debt), hence from #7 `PivCountable`, `PivGalSurj` (`tempEtaleDenseV_of_piv`, `𝒢 = galOI`, (dom) `galoisLimitData_galOI_V`, transitivity `exists_fibreAut_app_eq_V`); `TempDenseV` from #7 alone (`tempDenseV_of_piv`). debts.txt line `TempEtaleDenseV` removed. **Proved (std axioms):** `denseRange_restrict_of_lift` (generic, formal: (dom) + transitivity of `FibreAut Φ` on the fibres of `𝒢` + a joint lift of every `τ ∈ FibreAut Ψ` ⟹ `FibreAut.restrict G e` has dense range; the argument of Mathlib's `toAut_surjective_isGalois_finite_family` without a Galois category); `CoverSurj` (the covering of the special fibre is surjective), `coverSurj_of_iso`, `coverSurj_orbGal` (tfg's normal form `OrbGal.obj`: `Ind_1^H Z̃ → ∐_S Z`, `Z` connected), **`coverSurj_galClassO`** (all of `galClassO`, so `galO` and `galOI ⊆ galO`); `exists_etale_lift` (generic Galois data, `H_L = H`: by pi1's `equivPi1` every `τ ∈ π₁ᵉᵗ` acts by `f ↦ σ ∘ f`, `σ ∈ H`; `[(s, p)] ↦ [(σ ∘ s, p')]` with `p'` from `CoverSurj` is a joint lift). **Inputs actually used:** of `Π_v` only its action on the fibres of `𝒢` and of the `etaleToTemp Y`; of `π₁ᵉᵗ` only `equivPi1`; of `𝒢` only (dom), transitivity, `𝒢 ⊆ galO`; #7 only through `exists_fibreAut_app_eq_V`. A statement about tfg's model; **not** a proof of [SemiAnbd] §6 or [André] §4.5. **Caveat:** #7 `PivGalSurj` is `GalFibreSurjOI` (PR #130): open, expected true, not shown false; its `galO` form `PivGalSurjO` is refuted (WP-GFS2) and not used here (transitivity on `galO` at `Vv` would imply surjectivity of the fibre maps). `tempEtaleDenseV_of_piv` takes `𝒢 = galOI` (`galClassOI_le`, `galoisLimitData_galOI_V`, `exists_fibreAut_app_eq_V`). WP-TDV's obstruction (no Galois object over `etaleToTemp Y` with surjective fibre map) is resolved by `coverSurj_galClassO` |
| conjunct `CanLift27ArithNonCM` of `Phase1Hyp` replaced (WP-HJ) | not an IUT claim: [CanLift] Prop 2.7 (`references/canlift.txt` l.572–577, `k` algebraically closed of characteristic 0), Prop 2.3 (i) (l.315–320, any `k`) | **The conjunct `AffOrbicurve.CanLift27ArithNonCM.{0}` is replaced by `Iut.Anabelian.CanLift27ArithNonCMAlgClosed`** (`Anabelian/CanLiftArithClosed.lean`; new debts.txt line). This is the same statement restricted to **algebraically closed** `k` of characteristic 0, as in [CanLift] Prop 2.7. pi1's statement implies it (`canLift27ArithNonCMAlgClosed_of_canLift27ArithNonCM`). The identification of the two non-CM [Take2] classes with `excJNonCM` is Sijsling's (Table 4), **(verify)**. **Proved** (`Anabelian/CoreAscent.lean`): `isCoreOf_hemi_baseChange`: if `(E ∖ 0)/±1` is the `k`-core of `E ∖ 0` (`k` of characteristic 0, in `Type`), the same holds over every algebraic extension `L/k`. This is [CanLift] Prop 2.3 (i) for this curve and this core. The proof has two steps. (a) Finite `k'/k`: restriction of scalars `res`, and the comparison morphisms `piX : res (E_{k'} ∖ 0) → E ∖ 0`, `piH : res ((E_{k'} ∖ 0)/±1) → (E ∖ 0)/±1`. Their ring maps are `a ↦ [1 ⊗ a]` into a component of `k' ⊗_k A` composed with orbicurve-cores' `iotaX`/`iotaH`. They are finite étale because they are formally unramified (base change of the separable `k → k'`; Mathlib `Ideal.ramificationIdx_eq_one`) and finite, and the multiplicities are compared via `iotaH` and `compMult`. The core property over `k` then gives `HemiRigid`, `HemiDescends` over `k'`. (b) Spreading out to finite subextensions `k(S) ⊆ L`: orbicurve-cores' argument of `hemiRigid_of_complex`/`hemiDescends_of_complex`, with the subfield `k(S)` in place of a subfield of `ℂ`. **Consumer:** `j_notMem_excJNonCM_of_isCoreOf` (proved). Over any `K` of characteristic 0, the core property and the new conjunct at `AlgebraicClosure K` give `j(E) ∉ excJNonCM`. `HodgeTheater.j_notMem_excJ` now takes the new conjunct and uses Def 3.1 (d) of `D` (`CKu_core`, via `isoPunctured`, `isoHemi`). **Inputs actually used** of `D`: `D.orb.CKu_core` and the covers `XKu_to_XK`, `XKu_to_CKu`. **Not proved:** the general direction "`k^sep`-arithmetic ⇒ `k`-arithmetic" for an arbitrary `k`-core, hence pi1's `CanLift27ArithNonCM` itself, which is expected true by [CanLift] Prop 2.3 (i). pi1's `Loc̄_k` objects are connected, not necessarily geometrically connected, as in [CanLift] Rem 2.1.1. It was flagged possibly false as formalised and is no longer used. The definition of initial Θ-data does not force `j ∉ excJNonCM` without this input. Def 3.1 (b) allows `V^bad` at `5` resp. `3`, where these `j` have negative valuation, so `jMod_ne`'s argument does not apply. |
| `DivFullV` at `V^bad` (WP-DFV) | not an IUT claim; classically [Silverman, AEC] Thm. III.4.10(c) with Cor. III.6.4(b) (AEC not in `references/`, numbering not checked against the book) | **`DivFullV D v` proved, no named hypothesis** (PR #152, `EtaleTheta/DivFull.lean`, `card_range_divCocHom`, `card_range_divFam`; `divFullV`, `MonoTheta/VertexLineLevels.lean`); debts.txt line removed. The range of `divHomV D v n : Δ_X →* E_v(Ω_v)`, `σ ↦ σ(Q_n) − Q_n`, is all of `E_v[n](Ω_v)`, hence has `n²` elements (`Iut.card_torsionBy_eq_sq'`, proved). Proof: geometric irreducibility of the Weierstrass polynomial over `k̄(X)` (Mathlib `irreducible_polynomial` + Gauss's lemma); for `T ∈ E[n]` the generic points `Q_n` and `Q_n + T` give isomorphic subfields `k̄(Q_n) ≅ k̄(Q_n + T)` of `Ω`; the isomorphism extends to an automorphism of `Ω` (`IsAlgClosure.equivOfEquiv`), which fixes `k̄` and `G = n Q_n`, hence lies in `Δ_X` with value `T`. Inputs actually used: `D, v` only through the curve `(Xv D v).E` over `K_v` (the statement is proved for any elliptic curve over a field of characteristic `0`). Consumers `lineLevelsV_of_div`, `vertexLineOpenV_of_div`, `thetaCommTempV_of_div`, `etThCor219Cyc_thetaClassV_of_div` no longer take it; their remaining unpublished input is `DivLineV` (possibly false as formalised). |
| `PivEtaleCountable` out of `Phase1StripHyp`; `PivModelsCountable` (WP-PMC, PR #151) | not IUT claims: `PivAbsGaloisTFG` (Jannsen–Wingberg, Invent. Math. 70 (1982), `p ≠ 2`; Diekert, J. reine angew. Math. 350 (1984), `p = 2`; NSW Thm 7.5.14 **(verify)**), `SmoothCurvePi1TFG` ([SGA1] Exp. XIII Cor. 2.12, **not verbatim**); for `PivModelsCountable`: [Liu] Thm. 9.2.7, Thm. 9.2.2, uniqueness of contractions (source not checked), Liu not in `references/`, numbering **(verify)** | **(A) done:** the conjunct `PivEtaleCountable D v` of `Phase1StripHyp` (`Input.lean`) is replaced by the two inputs that WP-ETC's proof `pivEtaleCountable_of_published` actually uses, `PivAbsGaloisTFG D v` (at each `v ∈ V^bad`) and `SmoothCurvePi1TFG.{0}` (independent of `D`, `v`); accessor `Phase1StripHyp.pivEtaleCountable` (proved, by that theorem), so `Phase1StripHyp.pivLevelCofinal` and all consumers are unchanged. debts.txt line `PivEtaleCountable` deleted (the Prop stays, proved); `PivAbsGaloisTFG`, `SmoothCurvePi1TFG` now reached by `thm311`. No new Lean proof: the change is a re-bundling of hypotheses plus the accessor. **(B) not done:** `PivModelsCountable` stays a conjunct, **not published in this form**, expected true, not shown false. Published route: (1) every good model `(c, j)` is reached from a fixed good model `X₀` by resolving `X₀ ⇢ c` with blow-ups at closed points ([Liu] 9.2.7); (2) `X_n → c` is a composition of blow-ups at closed points ([Liu] 9.2.2), so `c` is a contraction of a set of the finitely many components of the special fibre of `X_n`, unique up to isomorphism; (3) the special fibres have countably many closed points (finite residue field; `O_{K_v}` is uncountable, so counting equations of `c ⊆ ℙ^m_O` fails). **Needed for a formal reduction:** blow-ups of schemes at closed points with their universal property and projectivity over `O` (blow-ups of `ModelCode` schemes as `ModelCode` schemes), regular fibred surfaces, exceptional curves and contractions (none in Mathlib or tfg; Mathlib has `ReesAlgebra`, `Proj` of graded rings, `Scheme.RationalMap`), then (1), (2) and the uniqueness of contractions as named inputs stated for these objects, with verbatim quotes from [Liu] (book not available here); (3) is elementary. Recorded in the module docstring of `PrimeStrip/PivLevelCofinalModels.lean` |
| `PivModelsCountable` out of `Phase1StripHyp` (WP-PMC2, PR #154) | not IUT claims: [Stacks, Tag 0C5H] (Lemma 54.4.3), quoted verbatim in `PrimeStrip/BlowUpPoint.lean`; [Stacks, Tags 0806 (Lemma 31.33.5), 01OG (Def 31.33.1), 01WR, 01WS (Lemma 31.14.2), 0C4P (Lemma 29.44.14), 087S (Lemma 29.44.16), 01W8 (Def 29.44.1)], [Stacks, Tag 02NS]; quoted from the Stacks site 2026-12-31 | **done:** the conjunct `PivModelsCountable D v` (**not published in this form**) is removed from `Phase1StripHyp` and its definition (and the generic `GoodModelsCountable`) deleted. **Why it was needed:** only in Step 2 of `pivLevelCofinal_of_classical`, to pick a good model in a countable set dominating a given model. Counting models up to isomorphism is not needed: a countable family of good models dominating every model suffices. **Proved (WP-PMC2):** `exists_countable_dominating` (`PivLevelCofinalModels.lean`). Fix a good model `c₀` of dimension 2. Take the countable tree of its iterated blow-ups at closed points (`BlowUp.blowUpTree`); it is countable because the closed points of a `ModelCode` scheme over a local ring with countable residue field are countable (`BlowUp.ModelCode.countable_closedPoints`, proved). Dominate each node by a good model (`PivResolveIndet`). Every model is dominated by a node: Tag 0C5H, the uniqueness of blow-ups up to isomorphism, and lifting along blow-ups centred away from `U` (all formal from the universal property). Blow-ups are defined by their universal property (`BlowUp.IsBlowUpAt`: a final object as in Tag 0806, effective Cartier divisors as in Tag 01WS). The comparison with the Proj construction of Tag 01OG is not formalised (no relative Proj in Mathlib). **New named inputs** (debts.txt lines, conjuncts of `Phase1StripHyp`, independent of `D`, `v`): `ElimIndetBlowUp.{0}` (published, verbatim up to the reading of "agree" as equality on `b⁻¹(U)`, which is what the proof gives; **(verify)** if only rational-map equality is meant) and `PointBlowUpModel.{0}` (published lemmas, assembled, **not verbatim**: projectivity of the blow-up, composition, H-projectivity over an affine base, and the identification with tfg's `ModelCode`). **Strengthened:** `PivRegularModel` now also asks `topologicalKrullDim c = 2` (the hypothesis "dimension 2" of Tag 0C5H; a fibred surface has dimension 2, [Liu] Def 8.3.1 **(verify)**). Still assembled, not verbatim, as before. Unchanged: `PivResolveIndet`. No longer needed: [Liu] Thm 9.2.2 and the uniqueness of contractions. Accessors: `Phase1StripHyp.pivLevelCofinal` (new arguments), `Phase1StripHyp.steinGaloisFibreTrans` (re-indexed); consumers unchanged. After WP-PMC2 every conjunct of `Phase1StripHyp` is published, verbatim or assembled. None is "not published in this form". |
| `TempAutExtends` (automorphisms of `π₁^{tp}(X̲_v)` extend along `tempToEtale`), WP-TAE | not an IUT claim: [AbsTopI] §4 before Prop. 4.10 (`references/abstop1.txt` l.3228–3241: "the profinite completion of `π₁^{tp}(X)` […] is naturally isomorphic to the usual étale fundamental group `π₁(X)`", `X` a hyperbolic orbicurve over an MLF, citing [André] §4; also [SemiAnbd] §6, `references/semianbd.txt` l.3438–3447) | **Reduced; one new named debt `TempFinIndexOpen`** (PR #172; `Anabelian/ProfiniteCompletionExtend.lean`, `Anabelian/TempProfCompletion.lean`, `MonoTheta/TempAutExtendsV.lean`). **Proved (no hypotheses):** `IsProfiniteCompletionMap.exists_extend`: for `f : T →* E`, `E` a profinite group, `f` continuous with dense range and every open finite-index subgroup of `T` containing some `f⁻¹(U)`, `U ⊆ E` open, every `σ : T ≃ₜ* T` extends to `σ' : E ≃ₜ* E` with `f ∘ σ = σ' ∘ f` (`f ∘ σ` factors through `f(T)`, is continuous at `1` there, extends uniformly to the complete `E`; the extension of `σ⁻¹` is the inverse). **Proved from hypotheses:** `Orbicurve.tempAutExtends_of_denseRange` / `PrimeStrip.tempAutExtends_of_denseRange`: `TempAutExtends X` for **every** model orbicurve `X` from `DenseRange X.tempToEtale` and `TempFinIndexOpen X`; `Orbicurve.denseRange_tempToEtale_iff` (char. `0`: density of `X.tempToEtale` = density of tfg's `temperedToEtale` of `Genuine.orbifold X.E X.level X.M pm`, proved). **New debt `TempFinIndexOpen X`**: every open finite-index subgroup of `X.temperedPi1` contains `tempToEtale⁻¹(U)`, `U` open in `X.genuinePi1` (the injectivity half of the quoted sentence). Model caveat: published for André's group; tfg's group is identified with tfg's André group (`temperedEquivAndre`), compatibility of that with `tempToEtale` not formalised; the mathematical content (finite-degree tempered coverings are finite étale) is not in tfg. Believed true in char. `0`; junk outside. **Inputs actually used:** only `X.temperedPi1`, `X.genuinePi1`, `X.tempToEtale` with their topologies. **At `X̲_v` (proved from named debts):** `MonoTheta.tempAutExtends_Xv : TempFinIndexOpen (Xv D v) → PivCountable D v → PivGalSurj D v → TempAutExtends (Xv D v)` (density of `(Xv D v).tempToEtale` from `TempEtaleDenseV D v` = WP-TED's `tempEtaleDenseV_of_piv`, via `Orbicurve.denseRange_tempToEtale_of_galois`). So `TempAutExtends` is no longer an independent input: it is replaced by `TempFinIndexOpen` (published, model caveat) next to the standing `PivCountable`, `PivGalSurj`. **Remaining:** `TempFinIndexOpen` itself (finite tempered coverings in tfg's model are finite étale: not in tfg); density at curves other than `X̲_v` (not needed by thm311). **Uniform form:** `NonVacuity.modelTempAutExtends_of_modelTempProfCompletion` (proved, `NonVacuity/ModelTempProfCompletion.lean`): WP-NV's `ModelTempAutExtends` follows from the new line `ModelTempProfCompletion` (density + `TempFinIndexOpen` for every model curve with split multiplicative reduction over a `K_w`; both halves of the [AbsTopI] §4 sentence, model caveat, believed true), i.e. the "not verbatim, possibly false" input is replaced by a verbatim published input with the same formal risk (the model caveat). `ModelTempProfCompletion` is wired into `exists_phase1Hyp'` by WP-NVW (#174). |
| `TempFinIndexOpen` (open finite-index subgroups of tfg's `π₁^{tp}` contain `tempToEtale⁻¹(U)`), WP-TFI | not an IUT claim: [AbsTopI] §4 before Prop. 4.10 (`references/abstop1.txt` l.3228–3241, "the profinite completion of `π₁^{tp}(X)` […] is naturally isomorphic to the usual étale fundamental group `π₁(X)`", citing [André] §4), injectivity half | **Not proved outright. The model caveat is narrowed: the compatibility of `temperedEquivAndre` with the comparison maps is proved, and the published statement is now stated for André's group** (PR #175; `Anabelian/AndreProfCompletion.lean`, `NonVacuity/ModelAndreProfCompletion.lean`, `MonoTheta/TempAutExtendsV.lean`). **Proved (generic, tfg's `[Spec R / A]` over `(K, O)`):** `IsAndreComparison φ` (definition: `φ : andreGroup → π₁ᵉᵗ` is restriction to finite étale coverings: for every semistable tempered covering `W`, finite étale `Y` and morphism `m : W ⟶ etaleToTemp Y`, `φ β` acts on the fibre of `Y` at the image of `w` by the image of `β w`). `isAndreComparison_andreToEtaleOf`: for an identification `E` that restricts automorphisms to the semistable coverings, `temperedToEtale ∘ E⁻¹` has this property (naturality of fibre-functor automorphisms). `isAndreRestriction_andreEquiv'`: tfg's Theorem A isomorphism restricts automorphisms (by construction, `rfl`). `eq_of_isAndreComparison`: at most one map has this property, because every tempered covering receives a fibre-bijective morphism from a semistable one (`exists_semistable_bijective`, proved from tfg's `andreInput`: W10 `strongA` plus pull-back). **Model orbicurves (char. `0`, complete DVR, perfect residue field, mixed characteristic):** `Orbicurve.andreToEtale hp X : X.andrePi1 →* X.genuinePi1` (definition `tempToEtale ∘ temperedEquivAndre⁻¹`), proved to be restriction to finite étale coverings and unique with that property (`isAndreComparison_andreToEtale`, `eq_andreToEtale_of_isAndreComparison`). It is therefore André's natural map in tfg's model of André's category. **New named debt `AndreFinIndexOpen hp X`** (the published injectivity half, for André's group and André's map). **Proved from it:** `Orbicurve.tempFinIndexOpen_of_andre : AndreFinIndexOpen hp X → TempFinIndexOpen X`, `denseRange_andreToEtale_iff`, `tempAutExtends_of_andre`. At `X̲_v`: `MonoTheta.tempAutExtends_Xv_of_andre : AndreFinIndexOpen (Xv D v) → PivCountable D v → PivGalSurj D v → TempAutExtends (Xv D v)`. Uniform: `NonVacuity.modelTempProfCompletion_of_modelAndreProfCompletion` (new line `ModelAndreProfCompletion`: both halves for André's group, all model curves with split multiplicative reduction over a `K_w`). **Inputs actually used:** tfg's `temperedToEtale`, `etaleToTempFibreIso`, `andreEquiv'` (only that it restricts automorphisms), `andreInput` (for uniqueness only). **Not proved, and why:** that tempered coverings of finite degree are finite étale, the mathematical content of the published statement ([André] III; Lütkebohmert's Riemann existence theorem, via finite topological coverings of the skeleton). In tfg's model this is the statement that, for every level and every finite-index subgroup of the deck group `π₁` of the dual graph (tfg's `stageGroupO_extension`: `1 → deck → Π_U → SemilinearAut(B)ᵒᵖ → 1`), a finite étale level dominates the corresponding finite cover of the special fibre. That is an algebraisation theorem (formal GAGA along the nodal special fibre), and tfg, which works without formal or rigid geometry, has none. **Remaining model caveat of `AndreFinIndexOpen`:** `andreGroup` (tempered coverings through semistable models, André III.2.1.5) is André's Berkovich-étale definition, which is cited in tfg's Blueprint and not formalised. Believed true. `TempFinIndexOpen` stays as a statement; it is now proved from `AndreFinIndexOpen`. **Equivalence:** `AndreFinIndexOpen hp X ↔ TempFinIndexOpen X` is proved (`andreFinIndexOpen_iff`), by transport along the homeomorphic isomorphism `temperedEquivAndre`, since `andreToEtale := tempToEtale ∘ temperedEquivAndre⁻¹`; likewise `ModelAndreProfCompletion ↔ ModelTempProfCompletion` (`modelAndreProfCompletion_iff`). The swap changes no logical strength; it only rephrases the input for André's group. Any reduction of the "false as formalised" risk comes from the proved compatibility and applies equally to `TempFinIndexOpen` and `ModelTempProfCompletion`. **By construction:** `andreToEtale` being restriction to finite étale coverings follows from the definitions (tfg's `temperedToEtale` is `FibreAut.restrict` along `etaleToTemp`; `andreEquiv'` is restriction, `rfl`) plus naturality; the only non-definitional content is uniqueness (`eq_of_isAndreComparison`, via tfg's `andreInput`). |
| WP-NV (PR #96; PR #171, 2027-01-01): non-vacuity of `thm311` | not an IUT claim | `Nonempty InitialThetaData.{0}` **proved** (PR #96, `NonVacuity/ThetaData.lean`). **PR #171:** `phase1Hyp_of_published : … → ∀ D, Phase1Hyp D` and `exists_phase1Hyp : … → ∃ D, Phase1Hyp D` (`NonVacuity/Phase1Hyp.lean`). There are twelve hypotheses, none mentions `D`, none is proved. Six are the `D`-independent conjuncts of `Phase1Hyp`. The other six are the new §3.1 rows 31–35, each the `D`-independent form of a `D`-dependent conjunct: `hEl` and `PivAbsGaloisTFG`, `PivRegularModel`, `PivResolveIndet` are **instances by definition**. `DeltaCharacteristic` is obtained by instantiation plus the existing `deltaCharacteristic_of_deltaCharacteristicEt`. No paper statement is proved. Remaining vacuity risk: `ModelTempAutExtends` (possibly false as formalised only via the model caveat; since WP-NVW `exists_phase1Hyp'` takes `ModelTempProfCompletion`, which implies it), `ModelRegularModel`, `ModelResolveIndet`, `SmoothCurvePi1TFG`, `PointBlowUpModel` (not verbatim; since WP-RMV the input is the equivalent `PointBlowUpHProj`), `CanLift27ArithNonCMAlgClosed` ((verify)). See `Plans/NonVacuity.md` §7 |
| WP-RMV (PR #173, 2027-01-01): `ModelRegularModel`, `ModelResolveIndet`, `PointBlowUpModel` | not IUT claims. Verbatim Stacks statements, fetched 2027-01-01 and quoted in `PrimeStrip/BlowUpHProj.lean`: [Stacks, Tags 01OG, 0806, 02NS (Lemma 31.33.13), 01W9 (29.44.3), 0C4P (29.44.14), 087S (29.44.16), 01PS, 01W8 (Def 29.44.1), 01NF (Def 27.13.2)]. Sources of the model statements: [Stacks, Tags 0C2W (Prop 55.8.6), 0C2V, 0C2U, 0BGP (Lipman), 0C5P (Lemma 54.16.11), 02JU (dimension formula), 0C5H, 0AGR, 0AGQ, 0805, 02OS] (`Plans/NonVacuity.md` §7.3) | **Not proved: none of the three.** Mathlib has no relative `Proj` (blow-up construction), `𝐏(ℰ)`, ample sheaves, Segre embedding, smooth compactification of curves or resolution, so option (a) fails. **Done instead (option (b), with proved bridges):** tfg's `ModelCode` is removed from all three inputs of `exists_phase1Hyp`. It is **proved** that `ModelCode` schemes are exactly the H-projective `O`-schemes up to isomorphism over `Spec O` (`exists_modelCode_of_isHProjOver`, `isHProjOver_toSpec`; H-projective = [Stacks, Tag 01W8] with `𝐏ⁿ_O` read as `Proj O[T₀…Tₙ]`, the base-change identification of Tag 01NF not formalised). It is also **proved** that blow-ups transport along isomorphisms of the source (`IsBlowUpAt.iso_comp_source`) and good models along isomorphisms over `Spec O` (`IsGoodModelH.comp_iso`). New `PointBlowUpHProj` (no `ModelCode`) is **proved equivalent** to `PointBlowUpModel` and replaces it as input of `exists_phase1Hyp`. `PointBlowUpModel` stays a conjunct of `Phase1StripHyp` and is derived. `ModelRegularModel`, `ModelResolveIndet` now state `RegularModelExistsH`, `ResolveIndeterminacyH`, **proved equivalent** to the `ModelCode` forms (`regularModelExists_iff`, `resolveIndeterminacy_iff`). `Phase1Hyp` unchanged; no input weaker or stronger. **Remaining:** `PointBlowUpHProj` is an assembly of five verbatim statements (all tagged now; the former untagged 'Lemma 31.33.13' is Tag 02NS), **not verbatim** (EGA-projective cannot be stated in Mathlib). `ModelRegularModel`, `ModelResolveIndet` are assembled, **not verbatim**: the identification of a good model with a regular proper model of the smooth compactification `C_B` (Stacks §0C2R) is not formalised. The WP-PMC2 (verify) on the dimension-2 clause is discharged on paper: the clause follows from the others by the dimension formula (Tag 02JU), not formalised. A Stacks route for `ModelResolveIndet` via Tag 0C5H is sketched in NonVacuity §7.3, not attempted. Debts: new line `PointBlowUpHProj` 16; `PointBlowUpModel` 22 → 28 (bridges, docstrings) |
| (dv) of IUT III Thm. 2.2 (ii) / Thm. 3.11 (iii)(c): evaluation sections of the genuine `Π_v` at the zero-labelled evaluation points (WP-DV) | IUT III Thm. 2.2 (ii) (dv) (`references/iut3.txt` l.3756–3758: "the splittings `∞Ψ⊥_env(†D>)_v ↠ ∞Ψ_env(†D>)^μ_v` [cf. (av)] by means of restriction to zero-labeled evaluation points [cf. [IUTchII], Proposition 3.1, (i)]"); IUT II Cor. 2.8 (iii) (`references/iut2.txt` l.4920–4935) | **Not a debt; no new named hypothesis; `Phase1Hyp` unchanged** (WP-DV, PR #177; `EtaleTheta/TempPlaceSection.lean`, `MonoTheta/EvalSectionPl.lean` generic, `Kummer/Thm311iiicDv.lean`). New conjunct `Kummer.Thm311iiicDvV hv hY` of the `V^bad` part of `Thm311iii` (the last), proved by `Kummer.thm311iiicDvV` from `h.1.pivCountable`, `h.1.pivGalSurj`. **(1) Evaluation points identified:** the points `u₀` of MR14's Tate model with `u₀^{2(j+1)} = i` (`evalPoint s i 0 = i`, WP-B2a), rational over a finite `K'/K_v` (WP-PSI5), and the places `A₀` of `Ωq` over them (`LiesOverExt`) at which the theta class has value `Θ̈(i)` (`thetaSys_evalPlaces`). **(2) Sections (proved):** `tempPlaceSection` (generic): the descent of `galA : D_A → Π^tp` to the **image** of `D_A → G_k` when the point is not rational (the inertia dies in `Π^tp`, WP-B2c's `ker_decompToGk_le`, which does not use rationality); `exists_evalSecPl`: moved to the fixed base point `Vv D v` along an adapted change of base point (WP-PSI4), a **homomorphism** `s : Fix(T) →* Π^tp_Ÿ̲ ⊆ Π_v` with `augV ∘ s = incl` over an open subgroup `Fix(T) ⊆ G_{K_v}`, whose values are moved evaluation elements over `A₀` (`MovedEvalAtPl`; WP-PSI5's `exists_decomp_tauPl` gained the conjunct that the lift preserves the place). **(3) Splitting (proved, at level `j + 1`):** along `s`, the normalised theta `θ° = ∞θ_env·kumV(Θ̈(i))^{−1}` restricts to `1` (content: MR14's evaluation at the place, moved to `Vv D v`, WP-PSI3/5's `thetaClassPull_movedEvalPl`); `kumV a` restricts to the Kummer cocycle of `a` (**formal**, `augV ∘ s = incl`); every `x ∈ ⟨θ°⟩·∞Ψ^μ_env` is `kumV(a)·θ°^k`, `a ∈ μ(K_v)` (WP-GAP2), **uniquely** (proved from WP-F2's `thetaGeomNontriv` and WP-KUMINJ's `kumV_injective`), with the same restriction along `s` as `kumV(a)`: the splitting `⟨θ°⟩·∞Ψ^μ_env ↠ ∞Ψ^μ_env` is computed by restriction to the zero-labelled evaluation section. **By definition:** `θ°` (division by `κ(Θ̈(i))`; the paper's normalisation "of standard type", [EtTh] Def. 1.9, is up to `±1`). **Inputs actually used:** those of WP-iii3's `infPsiEnv`; the place `A₀` only through `K ⊆ A₀`, `FinResidues`, `LiesOverExt` (for the integrality of the coordinate of `X̲_v`) and its class value; the choices of `i`, `K'`, `u₀`, `A₀`, `V' ≤ A₀`, the adapted change of base point and `T` (existential). **What it is not:** one section for all levels (the adapted change of base point depends on `j`; no passage to the limit over `N`, so no decomposition group of a point of `Ÿ̲`); all of `G_{K_v}` (only `Fix(T) ⊆ G_{K'}`, `T` not explicit); the independence of the choices (the "arbitrary `Δ^±_v`-conjugate" of IUT II Cor. 2.8 (ii)); `θ° ∈ ∞Ψ_env` (`Θ̈(i) ∈ O^×_{K_v}` not proved; WP-iii3's `infPsiPerp` uses the unnormalised `∞θ_env`, whose zero-labelled restriction is `κ(Θ̈(i))`, not torsion); the restriction at one level does not determine `a` (only its level-`(j+1)` Kummer character on `Fix(T)`); the inversion automorphism `ι`, `ℚ_{≥0}`-exponents, all open `J`. |
| (dv) beyond one finite level (WP-DV2): `Θ̈(√−1)` a unit, one section for finite sets of levels, geometric conjugates | IUT III Thm. 2.2 (ii) (dv) (`references/iut3.txt` l.3756–3758); [EtTh] Def. 1.9 (ii) (`references/etth.txt` l.1527–1531: "the unique value `∈ O^×_K` [cf. the value at `√−1` of the series representation of `Θ̈` given in Proposition 1.4; Proposition 1.4, (ii)]"); IUT II Cor. 2.8 (ii) ("arbitrary `Δ^±_v`-conjugate") | **Not a debt; no new named hypothesis; `Phase1Hyp` unchanged** (WP-DV2, PR #178; `EtaleTheta/ThetaUnitValue.lean`, `Kummer/Thm311iiicDv2.lean`). New conjunct `Kummer.Thm311iiicDv2V hv hY` of the `V^bad` part of `Thm311iii` (after `Thm311iiicDvV`, which is kept), proved by `Kummer.thm311iiicDv2V` from `h.1.pivCountable`, `h.1.pivGalSurj`. **(D) proved:** `‖θ(1)‖ = 1` and `‖Θ̈(i)‖ = 1` (`norm_theta_one`, `norm_etaleTheta_sqrtNeg`; inputs: complete ultrametric `K`, `‖2‖ = 1`, `i² = −1` only: `θ(1) = ∑ q^{n(n+1)/2} = 2 + R`, `‖R‖ ≤ ‖q‖`), hence `kumV(Θ̈(i))⁻¹ ∈ M^×_TM`, `θ° ∈ ∞Ψ_env`, `⟨θ°⟩·∞Ψ^μ_env ⊆ ∞Ψ_env`; `θ° ∈ lim_N` (from WP-iii2's `infTheta_mem_infPsiLim` and `kumHom_mem_limSub`). **(A) partial, proved:** `DvLevelsV`: for every finite set `F` of levels one homomorphic section `Fix(T) →* Π_Ÿ̲` of `augV` along which `θ°` restricts to `1` at every `m ∈ F` (WP-DV's section at level `∏ F`; `clsEvalTriv_clsTr`: evaluation commutes with `μ_n ↠ μ_m`, **by construction**; `triv_of_dvd` from `transition_surjective`). **(B) partial, proved:** `DvConjV`: conjugating a section by `δ ∈ Π_Ÿ̲` with `augV δ = 1` gives a section with the same restriction of `θ°` (`cocycle_conj`, generic, for MR14's cocycles `isCocycle_thetaCocV`; the Kummer part is **formal**). **What it is not:** the limit over `N` (WP-DV's adapted change of base point fixes a finite set growing with the level, so no section for all `N` is produced; the section and `Fix(T)` depend on `F`); `Δ^±_v`-conjugacy (elements of `Δ_X̲` outside `Π_Ÿ̲` move the theta class; `±` is `ι`, not formalised); the independence of the choices (place `A₀`, base point, change of base point, `T`) — not shown conjugate; (C) all of `G_{K_v}` — untouched. |

**Rule for Phase I.** A new named hypothesis is allowed only if it is a row of §3.1, i.e. it has a citation
outside IUT I–IV and is stated about genuine objects. Anything else must be proved.

---

## 4. (d) Work packages (dependency order; each one agent, about 1–3 days, a few hundred to about 2000 lines)

`∥` marks packages that can run in parallel with everything above them that they do not depend on.

### Stage 0 (done in this PR)
- **WP-0** `Main.lean` skeleton: the groupoid of `D⊢`-strips, `Input`, `coricProc`, `etalePicture`, `Ind2`,
  `Pending` (deleted by WP-RAW), `thm311_i`, the proved pieces of (ii), `Phase1StripHyp`.

### Stage 1 (all start now, in parallel; A1, A2, H1, S started by orchestra on 2026-12-21)
- **WP-A1** ∥ *Mono-analytic log-shells of a `D⊢`-strip at `V^non`.*
  - The functor `DVdashStrip D ⥤ Type` that sends a strip to `∏_v I(G_v)`, with its `Ism`-action.
  - Route: `D⊢_v ≌ B(G_v)⁰` → outer class of `G_v` (`Theater/OuterHom.lean` `OrbitEquivRecon`,
    `orbitEquivRecon_profinite`) → `Reconstruction/Local` (`G^ab ≅ O^×` × Ẑ, log-shell constants) →
    `I(G_v)`.
  - Kummer identification with `ι(𝓘_{K_v})` at the tautological strip.
  - Size: 1–2 k lines. Uses #16 at most.
  - *Status (PR #43, `Iut/Multiradial/LogShell/`):* done, no hypotheses (#16 not needed).
    `logShellFunctor D` (`I` in `𝒪^×(G)⊗ℚ`) and `logShellFunctor' D` (`I` in `k∼(G)`); Kummer onto
    `ι(𝓘_{K_v})` at the tautological strip. The `Ism`-action is the natural subgroup `IsmOn` of
    permutations, from `Ism(G_v)` built from `G_v` (`IsmG`), compared with the field-side `Ism`.
    A *fixed* `IsmV` cannot act naturally, because it does not commute with `Aut(G_v)`.
    Not done: the composite `IsmG G_v ≅ IsmV D v` as one theorem (both steps are proved), and
    `LogShellV ≅ LogShellV'`.
- **WP-A2** ∥ *Archimedean log-shells from `TM^⊢`* (`Arc.lean` `TMVdash`): the closed unit disc / radius-π
  region and its `ℤ/2`-action. About 0.5–1 k lines.
  - **Status (PR #45, 2026-12-22): done.** `PrimeStrip/ArcLogShell.lean`, about 650 lines, no hypotheses, no debts;
    #15 (`AbsTopIIICor27`) was not needed.
    - Construction: the closed `π`-disc in `ℝ × log(C^×)`, where `log(C^×)` is the one-parameter subgroups of
      the units with the intrinsic norm.
    - Proved: on the model it is the closed disc of radius `π` in `ℂ`, and the involution is complex
      conjugation; `TM^⊢`-automorphisms act through `ℤ/2`.
    - Functor `arcLogShellFunctor D v : DVdashStrip D ⥤ Type`, `ℤ/2`-equivariant. The groupoid instance moved
      to `PrimeStrip/VdashGroupoid.lean`.
- **WP-H1** ∥ *Object-level D-Θ^{±ell}NF-Hodge theater.*
  - `DHT D` with `D^⊚`, `D^⊚±`, the capsules of D-strips, `φ^NF_⋇ := phiNFStarEps`, `φ^Θell := phiEllCsp`,
    and the labels `labCuspCirc` (`Theater/*.lean`).
  - Isomorphisms; `DHT.ofThetaData D`.
  - Hypotheses `hEl`, `hDGC` (#1–#3, #11); `hS` is derived from `hDGC` (row 4), and `hj` is a condition on
    `D` (§3.2), not a theorem.
  - 1.5–2.5 k lines. Removes shell #9 for the D-part.
  - *Status (PR #44, 2026-12-22):* `Theater/Pull.lean`, `Theater/DHT.lean`: `DHT D` with both bridges at
    `V^non`, `DHT.Iso`, `ofThetaData`, `nonempty_iso`, cusp labels. Equivariance of the bridges:
    `phiNF_equivariant` (with `hEl`, `hS`, `hDGC`, `hj`; an equality for some action, built as the
    transport of `actStar`) and `phiEll_equivariant` (unconditional; an equality for the explicit
    transport of `actEll` along the `E` of `isEll`, via `actEll_comp`, `phiEllT_comp`). Remaining: `V^arc`, the D-Θ^±-bridge, the gluing `†D_J`/`†D_T`
    (Prop 6.7), chart independence and automorphism groups (Prop 6.6 (iii)); the F-part is WP-H2.
- **WP-B0** ∥ *Genuine mono-theta environment of `Π_v`* at `v ∈ V^bad`. **Continues PR #40** (MR15 Layer B),
  do not start fresh.
  - PR #40 adds `EtaleTheta/Env/Genuine.lean`: `monoThetaEnv`, `monoThetaEnvTemp` and the debt
    `TempThetaAutLift` (the content of [EtTh] Cor 2.18 (ii), scoped to the class `x`). Its environment is
    the model setting transported along an iso `P ≅ Π_X`, i.e. *true by construction*: nothing is
    reconstructed from `P`, and the class `x` is an input. WP-B0 builds on it and must make the
    environment depend on `Piv D v` genuinely.
  - `envD D v : MonoThetaEnv` built from `Piv D v`, i.e. from `Π^tp_Y[μ_N]` (`EtaleTheta/TemperedCovering`,
    `TemperedDouble`, `ThetaTemperedClass`).
  - Introduce `EtThCor218`, `EtThCor219` (#13) as named `Prop`s about `envD D v`.
  - 1.5–2 k lines. Removes the parameters `T`, `Θ`, `aug` of `MonoTheta/Env.lean` at the genuine instance.
  - **May need splitting** (multi-session: #40 alone already carries a new debt, `TempThetaAutLift`).
  - *Status (2026-12-22, branch `wp-b0-genuine-env`): split; **WP-B0a done**, WP-B0b open.*
    `Iut/Multiradial/MonoTheta/Genuine.lean`. The theta setting is built from the genuine `Piv D v`
    alone: `augV : Π_v → G_{K_v}` (through the canonical `pivEquivTemp`), `μ_N` with the cyclotomic
    character, all continuous Kummer cocycles, `Π^tp_Y̲ = Ker χ_v`, `Π^tp_Ÿ̲ = Ker (χ_v, ε_v)` (the
    characters of `PrimeStrip/PivTate.lean`); the side conditions are proved. `envDTemp hv N x` is
    `MonoTheta/Env.lean`'s `envD` at this setting (`rfl`), so `G`, `aug`, `ψ`, `Kum`, `PY`, `PYdd`
    (and `T`, `Θ`, which only concern `envF`) are no longer parameters. `envD hv N x` is the
    environment of `Π_v` itself (transport along `pivEquivTemp`, no *chosen* isomorphism, unlike
    `monoThetaEnvTemp` of PR #40). New Phase I debts (#13): `EtThCor218i` (Cor 2.18 (i): `Π_Y̲`,
    `Π_Ÿ̲` characteristic; no class), `EtThCor218 hv N x` (Cor 2.18 (iv)), `EtThCor219 hv N x`
    (Cor 2.19 (i) cyclotomic + (iii) constant multiple rigidity in the class-level form
    `ThetaAutLift`), with the helper `EtThCor219Cyc`. Proved: functoriality `exists_iso_envD` from
    `EtThCor218`; `EtThCor218` from `EtThCor219` + `TempSlim Π^tp_Y̲` (formerly `FISlim`, P-PiYFIOpen); the cyclotomic part from the
    hypotheses of MR15's `cyclotomicRigidity_env` (`etThCor219Cyc_of`, a reduction to the undischarged hypotheses of `cyclotomicRigidity_env`; `hx13` is WP-B0b).
    **Still an input (by construction): the theta class** `x ∈ H¹(Π^tp_Ÿ̲, μ_N)`. The debts are
    stated per class and are intended only for the theta class mod `N`.
  - **WP-B0b** (next): construct the class `x` for the genuine `Π_v`, so that `envD D v N` has no
    argument left. Steps:
    1. compare `X̲_v` (Galois data `DGv D v` over `K_v`, coordinates of `Genuine.galoisData`) with
       the Tate curve `E_{q_v} ∖ {O}` of MR14 (`ThetaTemperedClass.lean`, `DX t`, `tateDataX`) via
       the Tate structure `D.localData.tateX v hv` (`C • E_v = E_{q_v}`): an isomorphism of the
       function fields extended to `Ω`, giving `Π^tp_{X̲_v} ⊆ Π^tp_{X_v} ≅ Π^tp_X` (open, index `l`)
       compatible with `χ`, `ε` and the augmentations;
    2. transport the theta system of `exists_thetaClassTemp` (levels `Ÿ'_{N_j}`; C1 =
       `LevelsDominated` is proved for it, `levelsDominated_tate`) and its `l`-th root (`Env/ThetaLTors.lean`: `rootClass`, the splitting
       cocycle `cX`, obligation 13) to `Π^tp_Ÿ̲`; define `thetaClassV D v N`;
    3. `envD D v N := envD hv N (thetaClassV D v N)`, restate `EtThCor218/219` without `x`, and
       add Cor 2.19 (ii) (`discreteRigidity` for the system over `N`, `Env/Tower.lean`) to
       `EtThCor219`; discharge `hx13` from MR14's Prop 1.3 (`exists_thetaClassTemp_prop13`);
    4. **open check (verify):** the `Δ_Θ` of `X̲_v` itself (used by `thetaLV`) equals [EtTh]'s
       `l·Δ_Θ` of `X_v`; `EtThCor219`/`EtThCor219Cyc` are about `thetaLV`, so a wrong identification
       would make the debt about the wrong subgroup (**settled 2026-12-23: it does not; fixed**, see
       the status below);
    5. overlap: for the theta class, `ThetaAutLift` is essentially [EtTh] Thm 1.6(iii) = debt #14
       `EtThThm16` (WP-B1); derive the class part of `EtThCor219` from it, do not double-count. **Done in WP-B0d (PR #92)**, see the WP-B0d status below.
    The comparison in step 1 is the hard part (two presentations of the same curve); about
    1–1.5 k lines.
  - *Status (2026-12-23, PR #55, branch `wp-b0b-theta-class`): step 4 done; step 5 only partly (the
    debts #13 are consolidated, but the class part of `EtThCor219` is not derived from `EtThThm16`);
    steps 1–3 (the class itself) open.*
    - **Step 4 settled (the "(verify)" was negative).** [EtTh] (l.2318–2335, Prop 2.12) takes the
      `Θ`-quotient of the coverings by `Ker(Δ_X ↠ Δ_X^Θ)` of the once-punctured `X = X_v`; the
      theta quotient of `Δ_X̲` itself, used by WP-B0a, is a different object (`X̲_v` has `ℓ` cusps:
      `[Δ_X̲, Δ_X̲]/[Δ_X̲, [Δ_X̲, Δ_X̲]] ≅ ∧² Ẑ^{ℓ+1}`, not a cyclotome). New generic file
      `EtaleTheta/Env/ThetaCover.lean`: `Π_X̲ → Π_X` for a cover of Galois data (`coverPiMap`),
      `l·Δ_Θ := [Δ_X̲^Θ, Δ_X̲^Θ]`, and the preimages in `Π^tp_X̲` of `l·Δ_Θ`, `Δ_Θ` and
      `Ker(Δ_X ↠ Δ_X^Θ)`. `thetaLV`, `thetaKV` (now in `MonoTheta/GenuineRigidity.lean`) are
      computed through `X_v = Genuine.galoisData E_v 1 ⊥ false` (`DGv_H_le`); the WP-B0a subgroups
      are contained in them (`intrinsicThetaLV_le_thetaLV`, `intrinsicThetaKV_le_thetaKV`).
    - **Model caveat found (affects steps 2, 3 and #13).** `Π_v` is the tempered group of the record
      model `X̲_v = (E_v, ℓ, μ_ℓ-graph line, false)`, i.e. [EtTh]'s curve of type `(1, ℤ/ℓℤ)`
      (`IsThetaRootModel` is the weakened definition, §3.2), **not** the curve `X̿_v` of type
      `(1, (ℤ/ℓℤ)^Θ)` that IUT I Def 3.1 (e) uses (`Π_v := Π^tp_{X̿_v}`; `X̿_v` is not of the record
      form `(E/M) ∖ (E[ℓ]/M)`). Since the `ℤ`-covering `Y → X_v` factors through `X̲_v` (on the
      genuine tempered groups this is `ThetaRootTempV`, stated by WP-ITR and **proved** by WP-TRF, `thetaRootTempV`, §3.2),
      `Ker χ_v`, `Ker (χ_v, ε_v)` are [EtTh]'s `Π_Y`, `Π_Ÿ` of `X_v`, the class to be inserted is
      `η̈^Θ` mod `N` itself (no `ℓ`-th root, no splitting cocycle `cX`). **Corrected (review of
      b3b1526):** the cyclotome is still `l·Δ_Θ`, not `Δ_Θ`: the ambient group is `Π_v = Π^tp_X̲`,
      and the commutators of `Δ_X̲` seen by MR15's algorithm (`taut`) map into
      `[Δ_X̲^Θ, Δ_X̲^Θ] = l·Δ_Θ` ([EtTh] Prop 2.12 (i) for `X̿ ⊆ X̲` gives `⊇`, the Weil pairing gives `⊆`,
      Rem 2.12.1 explains why it must be `l·Δ_Θ` and not `Δ_Θ`); the case `l = 1` holds only on `Π_X`. With
      `thetaLV = Π_Ÿ ∩ (preimage of Δ_Θ)` (b3b1526) `EtThCor219Cyc`, hence `EtThCor219`, was
      **false** for every `x` (a cusp-inertia generator lies in it, maps to a generator of `Δ_Θ`;
      counterexample `M = envD`, `f = refl`, `t = algSection l`). Now
      `thetaLV = Π_Ÿ ∩ (preimage of l·Δ_Θ)` (`coverThetaSubTemp`, [EtTh]'s `Π|_{(l·Δ_Θ)}`), and
      `EtThCor219Cyc` is expected true for the theta class (argument in its docstring).
      **Deviation from IUT I Def 3.1 (e):** inserting `η̈^Θ` instead of its `ℓ`-th root
      (`rootClass`, `Env/ThetaLTors.lean`) gives a pairing `l·Δ_Θ ⊗ ℤ/N → μ_N` that is `l` times
      an isomorphism (degenerate for `ℓ ∣ N`); this simplifies step 2 (no `l`-th root) but means
      that the environment is that of IUT II Prop 1.1 only up to this model change.
    - **Step 5, consolidation part done.** The only debt is `EtThCor219` (with the helper
      `EtThCor219Cyc`). `EtThCor218i` (Cor 2.18 (i)) is proved from its class-level conjunct
      (`etThCor218i_of_etThCor219`; true by construction, a projection of the `ThetaAutLift`
      conjunct), `EtThCor218` (Cor 2.18 (iv)) from it and `TempSlim Π^tp_Y̲` (formerly `FISlim`,
      P-PiYFIOpen) (`etThCor218_of_etThCor219`); their debt lines are deleted. (Since WP-B0d these
      are `etThCor218i_of_thetaAutLift`, `etThCor218_of_thetaAutLift` with the class-level hypothesis
      `hA`, and `EtThCor219` is deleted; see below.)
    - **Open (steps 1–3).** The class is not constructed. Obstacle: MR14's class lives in
      `Ω = FFClosure (curveE E_q)`, `Π_v` in `Genuine.Ω E_v`, and tempered-fundamental-groups has no
      transport of `temperedPi1` along an isomorphism of `(R, Ω, V)`. Two routes: (a) build that
      transport in tfg (then transport `thetaClassTemp`); (b) étale-level: transport only the
      *levels* `L_j` and *units* `η_j` of `exists_thetaClassTemp` along a field isomorphism
      `Ω_v ≃ FFClosure (curveE E_q)` (the generic point of `E_v`, pushed by the Tate variable change
      `C`, embeds `K_v(E_q)` in `Ω_v`; `IsAlgClosure.equiv`), take the Kummer classes in `Ω_v`
      directly, and reuse the generic part of `ThetaTemperedClass.lean` for the Galois data of
      `X_v`; this needs `Π^tp_{X̲_v} → Π^tp_{X_v}` (tempered map of the cover) and the comparison of
      `Ker (χ_v, ε_v)` with `piYddotX`. Cor 2.19 (ii), `hx13` (MR14 Prop 1.3 through
      `coverThetaKernelTemp`) and the restatement of `EtThCor219` without `x` follow the class.
    - **Build cost.** `MonoTheta/GenuineRigidity.lean` takes about 50 min in CI (as the debt section
      of WP-B0a's `Genuine.lean` did; `Genuine.lean` itself now builds in about 7 min). The time is
      spent writing the `.olean` (`lake env lean` without `-o` takes about 1 min), on the theorems
      whose statements involve `envD`/`envDIso`. The pure restatement `cyclotomicRigidity_envD`
      (= `h.1`) was dropped for this reason.
  - *Status (2026-12-25, PR #73, branch `wp-b0c`): **WP-B0c** (steps 1–3 by route (a)): the class is
    constructed, conditional on **one compatibility** `ThetaYddCompatV` (flagged at the time; proved
    since by WP-YDD, `thetaYddCompatV`); `hx13` is proved for it. Merged with main
    `ef324c0` (#64, #75, #76, #79) on 2026-12-25; still open: the theta-system independence of the
    class, the `EtThCor219` hypotheses other than `hx13`, and the WP-B2a evaluation sections at `Π_v`.*
    - **Generic transport (route (a), proved, no hypotheses).** `EtaleTheta/TemperedTransport.lean`
      (tfg's `temperedPi1` along a change of geometric point / coordinate ring), `GaloisDataTransport.lean`
      (`tempPiEquiv`), `TateCoordChange.lean` (`omegaEquiv hC : Ω(E) ≃ₐ[K] K(Ē')^alg` along the Tate
      variable change, `tempPiXEquiv : Π^tp_X ≅ Π^tp_{X'}`), `TemperedActsBy.lean` (action on étale
      fibres), `ThetaClassTransport.lean` (`ι : Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}`, `tempToPi_iota`,
      `muMap_iota_smul`, `classOfIotaP`).
    - **Chosen theta system** (`ThetaClassPull.lean`): `thetaSysL`, `thetaSysEta`, `thetaSysC1`,
      `thetaSys_kerTheta`, `thetaSys_L0` are `Classical.choose` of `exists_thetaSys` (the conclusions of
      MR14's `exists_thetaClassTemp_thetaKernel` plus `L 0 ≤ K(E_q[2])`, same proof); the chosen system is
      known to satisfy only these conclusions. MR14 proves existence, not uniqueness; independence of the class from the choice ([EtTh] Thm 1.6-type
      rigidity) is **not** proved. *(Superseded by WP-RIG, PR #110: `exists_thetaSys` now also contains
      `ThetaSysExplicit`, and every system satisfying it is the chosen one, `eq_thetaSys_of_explicit`;
      see the §3.2 row "independence of the chosen theta system".)* The class also depends on the non-canonical isomorphism
      `omegaEquiv hC : Ω(E_v) ≃ₐ[K_v] K_v(Ē_q)^alg` (chosen by `IsAlgClosure.equiv`, pinned down only
      on `K(E)`); independence from it is likewise **not** proved.
    - **Compatibility (proved, WP-YDD)** `ThetaYddCompat` (generic) / `ThetaYddCompatV hv` (at `D`, `v`):
      `ι(Π^tp_Ÿ̲) ⊆ Π^tp_Ÿ` (MR14's `piYddotX` of the chosen system and `tateDataX`). An identification
      of two kinds of subgroup (an inclusion); expected true by (a) naturality of tfg's graph character
      `TateObject.character` along the cover and along `tempPiXEquiv` (tfg does not provide it) and (b)
      `Π^tp_Y ∩ Ker ε_v = Π^tp_Y ∩ Π^tp_Ẍ ⊆ Π^tp_{L 0}` (`L 0` lies in the `[2]`-covering field, `thetaSys_L0`; the image of
      `Π^tp_Y` in `E[2]` is `⟨−1⟩`, Weil pairing with `q^{1/2}`), **proved** (WP-YDD, `thetaYddCompatV`); no longer a debt.
    - **The class** `thetaClassV hv h N : H¹(Π^tp_Ÿ̲, μ_N)` (`MonoTheta/ThetaClassV.lean`), `h :
      ThetaYddCompatV hv`; `envDTheta hv h N := envD hv N (thetaClassV hv h N)`, and WP-B1's / WP-B2b's
      `thetaMonoidTheta`, `valueProfileTheta`, `gaussMonoidTheta` at it are **by definition**
      (instantiations; the evaluation sections of WP-B2a at the genuine `Π_v` are still inputs). The class
      depends on `D` only through `K_v`, `E_v`, the model `X̲_v`, the Tate structure
      `D.localData.tateX v hv`, `s_v = q_v^{1/2}`, the base point `Vv`, and on the chosen system.
    - **`hx13` proved** (`ThetaClassPullKer.lean`: `iota_mem_thetaKernelTemp`,
      `repCocycle_thetaClassPull_eq_one`; at `D`: `hx13_thetaClassV`): `ι` maps `thetaKV`'s `Kθ` (through
      `X_v`) into MR14's `Kθ` (lift to `[[Δ, Δ], Δ]` at the `H` level, action on étale fibres,
      conjugation by the `K`-isomorphism `omegaEquiv` preserves `Δ`), and MR14's Prop 1.3 for the chosen
      system gives the vanishing. So `etThCor219Cyc_thetaClassV` reduces `EtThCor219Cyc` at the theta
      class to the remaining hypotheses of `cyclotomicRigidity_env` in published form (`TempSlimPiX`,
      `G_{K_v}` center-free, surjectivity, `hLgen`; via `etThCor219Cyc_of_tempSlimPiX`).
    - **Not done:** proof of `ThetaYddCompatV`; Cor 2.19 (ii); the evaluation points at the genuine
      `Π_v`. (Deriving the `ThetaAutLift` conjunct from `EtThThm16`: done in WP-B0d, below.)
  - *Status WP-B0d (2026-12-25, PR #92, branch `wp-b0d`): step 5 done.* `EtThCor219` is **deleted**;
    the remaining debt #13 is `EtThCor219Cyc` ([EtTh] Cor 2.19 (i)). The class-level conjunct
    (Cor 2.19 (iii)) is **derived** at the theta class:
    `thetaAutLift_thetaClassV hv N hY h h24 h16 : ThetaAutLift … (repCocycle (thetaClassV hv N h))`
    (`MonoTheta/ThetaClassVAutLift.lean`) from
    - `h16 : EtThThm16V hv N` — debt #14 `EtThThm16` at the data of `v` (same statement, via the
      generic `EtThThm16Pull`): Thm 1.6 for MR14's class of the **chosen** theta system on
      `Π^tp_Ÿ ⊆ Π^tp_{E_q ∖ O}`, i.e. the curve `X_v` of type `(1, 1)`; `K_v` is finite over `ℚ_p`;
    - `h24 : EtThProp24V D v` — new debt line `EtThProp24` (**published**, [EtTh] Prop 2.4): every
      automorphism of `Π^tp_X̲_v` extends along the cover map to `Π^tp_{X_v}`;
    - `hY : ThetaYCompatV hv` — new identification (flagged at the time; proved since, `thetaYCompatV`)
      `ι⁻¹(Π^tp_Y) = Π^tp_Y̲`, `ι⁻¹(Π^tp_Ÿ) = Π^tp_Ÿ̲` (§3.2; implies `ThetaYddCompatV`).

    The variance (Thm 1.6 for `X_v`, Cor 2.19 for `X̲_v`) is bridged by `h24` and `hY`; the class is
    used only through its definition `thetaClassV = ContH1.map ι muMap (thetaClassTemp …)`. Proved
    (no hypothesis): `Env.thetaAutLift_pull` (pull-back of `ThetaAutLift` along a map of theta
    settings), `Env.thetaAutLift_of_cohomologous`, `Env.cohomologous_repCocycle_map`, and at the Tate
    comparison `gkEquivOf` (`G_k` along `omegaEquiv`, Krull-homeomorphism), `augT_iota`,
    `muEquiv_psiMu`, `mem_contCocycles_iff_transport`, `exists_extend_iota`. Consequences at the
    theta class: `etThCor218i_thetaClassV`, `etThCor218_thetaClassV` (with `TempSlimPiX`). This is
    **not** a proof of Cor 2.19 (iii): `EtThThm16`, `EtThProp24`, `ThetaYCompat` are not discharged.
    Prop 2.6 is not needed (it concerns the dotted curves).
  - *Status WP-CYC (2026-12-26, PR #102, branch `wp-cyc`).* Debt #13 `EtThCor219Cyc` ([EtTh]
    Cor 2.19 (i)) is **reduced, not proved**, at the theta class: `etThCor219Cyc_thetaClassV_of h hPX hA hB hC`
    (`MonoTheta/GenuineCyc.lean`) with `h : ThetaYddCompatV hv` (proved by `thetaYddCompatV`), `hPX : TempSlimPiX` (#8),
    `hA : TempAugSurjV D v` (#24, published), `hB : TempChiGeomV hv` (#25, not verbatim published) and
    `hC : ThetaCommGenV hv` (§3.2, flagged, possibly false as formalised). Proved (no hypothesis):
    `gkv_center_free` (`hG`; curves-jacobian's `isSlim_galoisGroup_padic`); `exists_mem_ker_aug_eq`,
    `hsurj_of` (`hsurj` from #24, #25); `closure_comm_sup_eq_of_coverCommGen`, `hLgen_of` (`hLgen` from
    `ThetaCommGenV`; group theory, `EtaleTheta/Env/ThetaCoverGen.lean`). Inputs: `Π_v` only through
    `TempPiv D v`, `augTemp`, `chiTemp`, `epsTemp` and the cover `X̲_v → X_v`. Not done: proofs of
    #24, #25, `ThetaCommGenV` (they need the structure of tfg's tempered group: André's exact
    sequence, the dual graph over `K̄`, `Δ_X^{ab} ≅ Ẑ(1)²` with the Weil pairing); Cor 2.19 (ii);
    the multiradial form (IUT II Cor 1.10 / III Thm 2.2) of cyclotomic rigidity for the environments
    of `D` (not attempted).
  - *Status WP-CYC2 (2026-12-28, PR #111, branch `wp-cyc2`).* `etThCor219Cyc_thetaClassV_of h hPX hc hs hT hB`:
    the inputs `hA : TempAugSurjV` and `hC : ThetaCommGenV` of WP-CYC are gone. **`hsurj` proved** from
    `hc : PivCountable D v`, `hs : PivGalSurj D v` (#7, already Phase I debts; `hsurj_of_piv`), and
    `TempAugSurjV` (#24) **discharged** (`augTemp_surjective`, same inputs): at a base point `V'` over the
    rational point `pivRatPoint` the Galois elements of `V'` surject onto `G_{K_v}` and lie in `Ker χ`
    (tfg's `Kummer.exists_mem_ker_character_piToGk_eq`); the change of base point `Vv D v ≅ V'`
    (`nonempty_fibreIso_V`) conjugates `augT` and fixes `χ` (`tempToPi_conjEquiv_symm`,
    `character_conjEquiv_symm`). Generic: `augT_surjective_of_iso`,
    `exists_mem_ker_character_augT_eq_of_iso` (any Galois data over a complete discretely valued field
    of char 0, a rational point, an iso of fibre functors). `TempChiGeomV` (#25) was **not proved** at WP-CYC2 (proved since
    WP-CYC3, see below). **`hLgen`**: `ThetaCommGenV` replaced by the weaker `hT : ThetaCommTempV D v` (§3.2, adapted
    from [EtTh] Prop 2.12 (i), possibly false as formalised) together with `hB : TempChiGeomV hv`
    (`thetaCommGenV_of`, proved, group theory: `map_commutator_le_closure_of_isClassTwo`,
    `coverCommGen_of_coverCommTemp`). `EtThCor219Cyc` itself is still a debt.
  - *Status WP-CYC3 (2026-12-28, PR #116, branch `wp-cyc3`).* the consumer is now
    `etThCor219Cyc_thetaClassV_of h hPX hc hs hT`, with neither `TempChiGeomV` nor `TateLoopV` as a
    hypothesis (the first step of WP-CYC3 had replaced `hB : TempChiGeomV hv` by `hL : TateLoopV hv`,
    §3.1 row 26; the second step dropped `hL` again). **`TempChiGeomV` proved** from
    `PivCountable`, `PivGalSurj`, `TateLoopV` (`tempChiGeomV_of`; debts.txt line removed). New proved
    statements: `PrimeStrip.GaloisLimit.exists_compatibleTo_eq`, `exists_fibreAut_app_eq` (transitivity of
    `Aut Φ` on the fibres of the Galois objects; `PrimeStrip/FibreIso.lean`, whose chain now takes its
    starting point as an argument), `exists_deckCharacter_eq_of_loop` and its converse
    `exists_loop_of_deckCharacter_eq` (formal), at `v`: `galoisLimitData_galO_V` (no debt),
    `exists_fibreAut_app_eq_V` (from #7), `exists_chiTemp_eq_one` (from #7 and `TateLoopV`),
    `tateLoopV_of_chiTemp_eq_one` (no debt). Inputs at `v`: the Galois data `DGv D v`, the base point
    `Vv D v`, the Tate data `tateDataV hv`. **Second step:** tfg's Theorem B at `v` is proved with no
    named hypothesis (`PrimeStrip.exists_chiTemp_ne_one`, `PrimeStrip/PivTateB.lean`: `tateDataV` is
    good Tate data, `b₆ = a₆(q)/q` a unit by `‖a₆(q) + q‖ ≤ ‖q‖²`, `tateDisc ≠ 0` from `Δ(C • E_v) ≠ 0`,
    `x'` transcendental); with the normalised character `χ_v/n` (same kernel, value `1`;
    `exists_normChar_geom`) this gives **`ThetaCommGenV` from `ThetaCommTempV`, `PivCountable`,
    `PivGalSurj`** (`thetaCommGenV_of_piv`), which is why `hL` is no longer needed:
    `TempChiGeomV` and `TateLoopV` have no consumer. **`ThetaCommTempV` not proved**; analysis in its docstring
    (main missing input: `Δ_X` free profinite of rank `2`, i.e. `Δ_X^Θ` a Heisenberg group with the Weil
    pairing as commutator; then the image of `Δ^tp_X̲` in Tate coordinates and the continuity of the
    pairing (Nikolov–Segal)).
  - *Status WP-TCT (2026-12-28, PR #120, branch `wp-tct`).* **`ThetaCommTempV` reduced, not proved**:
    `thetaCommTempV_of_top hNS hfg hd hP hc hs` (`MonoTheta/ThetaCommTempV.lean`) from the published §3.1 rows 27
    (`NikolovSegalLCSClosed`), 28 (`DeltaXFinGenV`; **WP-DXF, PR #134: proved** from `SmoothCurvePi1TFG`, so the
    reduction now takes `hC : SmoothCurvePi1TFG.{0}` instead of `hfg`), 29 (`TempDenseV`), the Phase I debts #7 and the flagged
    `TempVertexLineV` (§3.2). Generic proof `coverCommTemp_of_top` (`EtaleTheta/Env/ThetaCommTop.lean`; topology and
    class 2: `commutator_le_of_subset_closure`, `isClosed_map_commutator_of_vertexLine`,
    `isClosed_thetaKernel_deltaPi`). Consumer `etThCor219Cyc_thetaClassV_of_top`. Inputs actually used at `v`: tfg's
    `temperedPi1` of `DGv D v` at `Vv D v`, `augTemp`, `chiTemp hv`, the Galois data `DGXv D v` of `X_v` and the cover maps.
  - *Status WP-VLINE (2026-12-29, PR #124, branch `wp-vline`).* (B) **`PivTempDense` no longer a debt**: proved from
    #29 `TempDenseV`, #7 (`pivTempDense_of_tempDenseV`, `MonoTheta/TempDenseBasePoint.lean`; consumer
    `thetaGaussRecovered_holds_of_tempDenseV`); debts.txt line removed. (A) **`TempVertexLineV` not proved**; the compact
    candidate `vertexGal η` (moved geometric decomposition group of a base point) is constructed and proved compact and
    inside the images of `Δ^tp_X̲` and `Δ^tp_Y̲`; `TempVertexLineV` follows from the new, stronger, unpublished
    `TempVertexGalV` (commutativity + covering; no consumer). §3.2 row `CoverVertexLine`.
  - *Status WP-TVL (2026-12-30, PR #141, branch `wp-tvl`).* **`TempVertexLineV` NOT proved** (nor `TempVertexGalV`).
    The chain's input is replaced by the new named debt `TempCommRelClosedV` (generic `CoverCommRelClosed`:
    the image `W` of `[Δ^tp_X̲, Δ^tp_X̲]` is closed in `Z' = [Δ_X^Θ, Δ_X^Θ]`; no published source, possibly false as
    formalised): `thetaCommTempV_of_relClosed` (`TempDenseV` + `TempCommRelClosedV ⇒ ThetaCommTempV`, proved; topology
    only, no Nikolov–Segal, no `SmoothCurvePi1TFG`), consumer `etThCor219Cyc_thetaClassV_of_relClosed`;
    `tempCommRelClosedV_of_vertexLine` (WP-TCT's inputs imply it, proved); new sufficient condition `TempVertexOpenV`
    (generic `CoverVertexOpen η δ`: `U ∩ Z' ⊆ {⁅p, δ̄⁆ | p ∈ vertexGal η}` for a neighbourhood `U` of `1`; no published
    source, possibly false, no consumer; `tempCommRelClosedV_of_vertexOpen`, proved), which unlike `TempVertexGalV`
    asks nothing about the elements of `Δ^tp_Y̲`. `MonoTheta/TempCommRel.lean`. §3.2 row `CoverVertexLine`.
    `TempCommRelClosedV` is weaker than the old input bundle, **not weaker than `ThetaCommTempV`**: given
    `TempDenseV` it is `ThetaCommTempV` plus the closedness of `l·Δ_Θ` in `Z'` (`tempCommRelClosedV_iff`,
    `coverCommRelClosed_iff`, `coverCommRelClosed_of_coverCommTemp`, proved; `W ≤ l·Δ_Θ` always). Nikolov–Segal and
    finite generation drop out only because this closedness is assumed; the genuinely new content is
    `TempVertexOpenV` (no consumer).
  - *Status WP-TVO (2026-12-30, PR #144, branch `wp-tvo`).* **`TempVertexOpenV` NOT proved**; reduced
    (`tempVertexOpenV_of_abOpen`, proved) to `NikolovSegalLCSClosed` (published), the new `DeltaXTwoGenEtV` (published,
    [SGA1] XIII 2.12, modulo a non-formalised identification of the curve) and the new abelian `VertexAbOpenV` (no
    published source, possibly false as formalised): the commutator-level part (class 2, procyclicity of `Z'`, the pairing
    `p ↦ ⁅p, δ̄⁆`) is proved (`EtaleTheta/ThetaQuotientOpen.lean`). `thetaCommTempV_of_abOpen`,
    `etThCor219Cyc_thetaClassV_of_abOpen` (`MonoTheta/TempVertexOpen.lean`). Remaining: `VertexAbOpenV` (Tate line of
    `Δ_X^{ab}`, a base point over the Gauss point, Kummer computation there). §3.2 row `CoverVertexLine`.
  - *Status WP-VAO (2026-12-31, branch `wp-vao`).* **`VertexAbOpenV` NOT proved**; its **graph half is proved** and
    it is reduced (`vertexAbOpenV_of_lineOpen`, proved, `MonoTheta/VertexAbOpen.lean`) to #7 and the new **line half**
    `VertexLineOpenV` (no published source, possibly false as formalised; no `δ`): some `p ∈ vertexGal η` generates
    with `[Δ_X^Θ, Δ_X^Θ]` a closed subgroup relatively open in `lineSub Π^tp_Y̲` (the closure of the image of
    `Δ^tp_Y̲` with the commutators; mathematically the Tate line `Ẑ(1)` of `Δ_X^{ab}`, not formalised). Proved: the
    image of `Δ_X̲` in `Δ_X^Θ` is open (`isOpen_coverDeltaTheta`); `δ̄` (normalised graph character `1`) and the line
    generate an open subgroup (`isOpen_closure_zpowers_sup_lineSub`, by `TempDenseV`); the combination in compact
    groups (`isOpen_closure_pair_of_line`). `thetaCommTempV_of_lineOpen`, `etThCor219Cyc_thetaClassV_of_lineOpen`.
    Remaining: `VertexLineOpenV` (Tate line of `Δ_X^{ab}` for the punctured curve, procyclicity of the image of
    `Δ^tp_Y̲` modulo commutators, a base point over the Gauss point, Kummer computation there).
  - *Status WP-VLO (2026-12-31, PR #149, branch `wp-vlo`).* **`VertexLineOpenV` NOT proved outright**; it is
    reduced (`vertexLineOpenV_of_levels`, proved, `MonoTheta/VertexLineLevels.lean`) to `DeltaXTwoGenEtV` (published
    modulo a non-formalised identification) and the new **finite-level** named statement `LineLevelsV` (generic
    `CoverLineLevels`; no published source in this form, possibly false as formalised): some `h` in the geometric
    decomposition group of some `V'` such that at cofinal levels `n` a character `ρ : Δ_X → E_v(Ω_v)` with open kernel,
    `n`-torsion values and at least `n²` values maps the image of `Δ^tp_Y̲` into `⟨ρ(p̃)⟩` (`p̃` = `h` moved along `η`).
    Proved: the group theory `mem_topologicalClosure_of_levels` (compact `Q`, open subgroups a basis at `1`, two
    topological generators: then `y ∈ closure(⟨p⟩[Q,Q])`; a two-generated abelian group of exponent dividing `n` has at
    most `n²` elements, `index_le_sq_of_closure_pair`), `exists_openSubgroup_deltaPi` (Krull topology), and in fact the
    stronger `lineSub Π^tp_Y̲ ≤ closure(⟨p⟩[Δ_X^Θ, Δ_X^Θ])`. Chain: `thetaCommTempV_of_levels`,
    `etThCor219Cyc_thetaClassV_of_levels`. Instance of `ρ` (constructed in the second step below, `divHomV D v n`, on
    the genuine `Δ_X`; open kernel and `n`-torsion values proved there): the `[n]`-division cocycle
    `σ ↦ σQ_n − Q_n`; classical ingredients: `[n]` finite étale with geometric Galois group `E[n]` of order `n²`
    ([Silverman, AEC] Cor. III.5.4 (verify), Thm. III.4.10(c), Cor. III.6.4(b); not in `references/`), the `n²` values
    **proved** for `divHomV` by WP-DFV (`divFullV`, no named hypothesis); unpublished ingredient: the image of `Δ^tp_Y̲` lies in the
    cyclic group generated by the value at a decomposition element over the Gauss point (expected from MR14's proved
    `zM` plus the factorisation `[n] = (E_{q^n} → E_q) ∘ (E_q → E_{q^n})` and Kummer theory at the Gauss point; none
    formalised). `LineLevelsV` is a sufficient condition, not shown equivalent to `VertexLineOpenV`.
    **Second step (constructed and proved, `EtaleTheta/DivCocycle.lean`, no named hypothesis):** the `[n]`-division
    homomorphisms `divCocHom`/`divFam : Δ_X →* E(Ω)`, `σ ↦ σ(Q_n) − Q_n` (`Q_n = Genuine.divSys`): well defined on `Π_X`
    (the closed normal subgroup generated by the inertia at places centered on `X` fixes `Q_n`, by WP-CEV's
    `mem_HL_cover_of_inertia`, and `E[n]`), homomorphisms on `Δ_X`, open kernels, `n`-torsion values. Hence
    (`lineLevelsV_of_div`, `vertexLineOpenV_of_div`, `thetaCommTempV_of_div`, `etThCor219Cyc_thetaClassV_of_div`)
    `VertexLineOpenV` follows from `DeltaXTwoGenEtV`, **`DivFullV`** (`divHomV D v n` has `≥ n²` values; was a named
    classical input, [Silverman, AEC] III.4.10(c), III.6.4(b); **proved by WP-DFV**, see below) and the unpublished
    **`DivLineV`** (generic `CoverDivLine`; possibly false as formalised) — the only input without a published source.
  - *Status WP-DFV (2026-12-31, PR #152, branch `wp-dfv`).* **`DivFullV` proved, no named hypothesis**
    (`EtaleTheta/DivFull.lean`; `divFullV`, `MonoTheta/VertexLineLevels.lean`; debts.txt line removed). For an elliptic
    curve `E` over a field `K` of characteristic `0` and `n > 0`, every `T ∈ E[n](Ω)` is a value `σ(Q_n) − Q_n` of
    `divCocHom E n` at some `σ ∈ Δ_X`: the Weierstrass polynomial is irreducible over `k̄(X)` (Mathlib's
    `irreducible_polynomial` and Gauss's lemma), so the generic points `Q_n = (u, v)` and `Q_n + T = (u', v')` (`u`,
    `u'` transcendental over `k̄`, else `x(G)` would be algebraic) give `k̄(u, v) ≅ k̄(u', v')`, which extends to `Ω`
    (`IsAlgClosure.equivOfEquiv`; `Ω` is algebraic over every subfield containing `u, v`, as it contains `x(G)`); the
    extension fixes `x(G)` and `y(G)` (`n(Q_n + T) = G`) and `k̄`, so lies in `H_X` with trivial image in `G_K`.
    `#E[n](Ω) = n²` is the stack's proved `Iut.card_torsionBy_eq_sq'`. The `DivFullV` argument is dropped from
    `lineLevelsV_of_div`, `vertexLineOpenV_of_div`, `thetaCommTempV_of_div`, `etThCor219Cyc_thetaClassV_of_div`.
    Inputs actually used: `divHomV D v` depends on `D, v` only through the curve `(Xv D v).E` over `K_v` (generic
    statement `card_range_divFam` at `E = (Xv D v).E`). §3.2 row WP-DFV.
  - *Status WP-DLV (2026-12-31, branch `wp-dlv`).* **`DivLineV` NOT proved, NOT disproved; replaced by the equivalent
    per-level `DivLineAtV`** (`MonoTheta/DivLineLevel.lean`, `divLineV_iff_at`, proved): "one `h` for all levels" is
    equivalent to "for every level `n > 0` some `h`" for a compatible family with open kernels (`coverDivLine_iff_forall_at`:
    the good sets are unions of cosets of open subgroups of the compact `geomDecomp O V'`, nested along `n = (k+1)!` by
    compatibility; `exists_forall_levels`), and `divHomV` is compatible (`divFam_compat`, from `m • Q_{mn} = Q_n` of
    `Genuine.divSys`). Per level it says exactly that `ρ_n(Ȳ) = ⟨ρ_n(p̃)⟩` for some `h` (`coverDivLineAt_ker_iff`, as
    `p̃ ∈ Ȳ`), in particular `ρ_n(Ȳ)` is cyclic (`isCyclic_of_coverDivLineAt`). Truth analysis (module docstring; not
    formalised): `Π^tp_Y̲ = Ker χ_v` is the kernel of tfg's `ℤ`-covering of the special fibre (line + conic) of the model
    `y² + xy = x³ + s²b₄x + s²b₆`, i.e. the `q^ℤ`-covering of the Tate uniformisation, so `ρ_n(Ȳ) ⊆ μ_n`; for `V'` over a
    type-II point of the skeleton the image of the geometric decomposition group is `μ_n` (residue extension
    `k̄(ū^{1/n})/k̄(ū)` of degree `n`, stabiliser `μ_n`); conjugation by `transportPi η` preserves `μ_n`. Hence expected
    TRUE; the remaining doubt is the tfg model caveat. Not formalised: Tate uniformisation of `E(Ω_v)`, valuations over
    type-II points, the decomposition-group computation. Consumers `lineLevelsV_of_divAt`, `vertexLineOpenV_of_divAt`,
    `thetaCommTempV_of_divAt`, `etThCor219Cyc_thetaClassV_of_divAt`. §3.2 row WP-DLV.
  - *Status WP-DLA (2026-12-31, PR #155, branch `wp-dla`).* **`DivLineAtV` NOT proved outright; split into a proved half
    (A) and a named half (B)** (`MonoTheta/DivLineSplit.lean`). (A) `ybar_subset_lineGroupV` (proved, no named
    hypothesis): for every `j`, `Ȳ` lies in `lineGroupV hv j`, the elements of `Δ_X` with a lift fixing
    `K_v(E_{q_v^{N_j}})`, `N_j = 2(j+1)` (MR14's proved `zM j`; the generic `CoordChange.lift_fix_levelQN` in
    `EtaleTheta/ThetaYLevelFix.lean` is the first half of `thetaYddCompat_of`, generalised to every `j`). (B) `DivLineGenV` (named, no
    published source, possibly false as formalised): the decomposition group of some `V'` reaches a generator of
    `ρ_{N_j}(lineGroupV hv j)` for every `j`. Proved reductions: `divLineAtV_of_gen`, `divLineV_of_gen`, `vertexLineOpenV_of_gen`,
    `thetaCommTempV_of_gen`, `etThCor219Cyc_thetaClassV_of_gen`. Inputs actually used by (A): of `D`
    only `E_v`, its Tate structure and `s_v`, and of `Ȳ` only `χ_v = 1`. Not formalised: `ρ_N(lineGroupV) = μ_N`
    (classical isogeny Galois theory) and the decomposition group at a Gauss point. §3.2 row WP-DLA.
  - *Status WP-DLG (2026-12-31, PR #157, branch `wp-dlg`).* **`DivLineGenV` NOT proved outright; its half (1) is
    PROVED as a cardinality bound and the rest is the named `DivLineOrdV`** (`MonoTheta/DivLineOrd.lean`).
    (1) `encard_lineGroupV_le` (no named hypothesis): `#ρ_{N_j}(lineGroupV hv j) ≤ N_j`, by field degrees
    (`EtaleTheta/MulByNDegree.lean`, `LevelQNDegree.lean`, `LineGroupCount.lean`). (2) `DivLineOrdV` (named, no published
    source, possibly false as formalised): some moved geometric decomposition element `p̃` with `orderOf ρ_{N_j}(p̃) ≥ N_j`
    for every `j`. `divLineGenV_of_ord`: since `p̃ ∈ lineGroupV hv j` (a subgroup), `⟨ρ(p̃)⟩ ⊆ ρ(lineGroupV hv j)`, and
    the cardinalities force equality. Inputs actually used by (1): of `D` only `E_v`, its Tate structure and `s_v`; of an
    element of `lineGroupV hv j` only that some geometric lift fixes `K_v(E_{q^N})` after `omegaEquiv`. Not formalised:
    the image is the line `μ_N` (only `≤ N` elements is proved), and anything about decomposition groups at Gauss
    points. Consumers `*_of_ord`. §3.2 row WP-DLG.
  - *Status WP-DLO (2026-12-31, branch `wp-dlo`).* **`DivLineOrdV` NOT proved outright; reduced to the named
    `DecompOrdV`** (`MonoTheta/DivLineDecomp.lean`), a statement about one valuation ring `V'` of `Ω_v` and the Galois
    action on the division points `Q_N`, with no tempered group and no change of base point. Proved: the conjugation by
    the transport element `c` of `η` does not change the order (`divCoc_conj`, `orderOf_divFam_vertexDelta`, generic);
    `divLineOrdV_of_decomp` from `PivCountable`, `PivGalSurj` (only for the existence of some `η`, `nonempty_fibreIso_V`).
    Not formalised: valuations of `Ω_v` over a Gauss point and their decomposition groups; the fundamental inequality for
    valuations. §3.2 row WP-DLO.
  - *Status WP-DOV (2027-01-01, branch `wp-dov`, PR #161).* **`DecompOrdV` PROVED** (`decompOrdV`,
    `MonoTheta/DecompOrdGauss.lean`; `EtaleTheta/GaussTate.lean`, `GaussPoint*.lean`, `TorsionIntegral.lean`,
    `Util/GaussGroupAlgebra.lean`, `Util/GaussField.lean`, `Util/SpectralClosure.lean`), no named hypothesis: a valuation
    ring of `Ω_v` over the Gauss point of the Tate curve (via the Gauss field `C` and the Tate parametrisation at a
    generic unit `w`) and automorphisms `h_N` (from `w^r ↦ χ_N(r) w^r`) in its geometric decomposition group with
    `h_N(Q_N) − Q_N` of order `N`. Hence `DivLineOrdV` follows from `PivCountable`, `PivGalSurj` alone (`divLineOrdV`),
    and the cyclotomic-rigidity chain (`thetaCommTempV_of_pi`, `etThCor219Cyc_thetaClassV_of_pi`) has no unpublished
    input left from WP-DLG/WP-DLO; the remaining inputs are `NikolovSegalLCSClosed`, `DeltaXTwoGenEtV`, `PivCountable`,
    `PivGalSurj` (and `TempSlimPiX` for the theta class). Debt line `DecompOrdV` deleted. §3.2 row WP-DOV.
  - *Status WP-TDV (2026-12-29, PR #135, branch `wp-tdv`).* **`TempDenseV` not proved outright; no longer a debt**:
    proved from the new §3.1 row 30 `TempEtaleDenseV` (dense range of tfg's `temperedToEtale` at `Vv D v`; published for
    André's group, model caveat, possibly false as formalised) and #7 (`tempDenseV_of_tempEtaleDenseV`,
    `MonoTheta/TempDenseKer.lean`), and from `PivTempDense` and #7 (`tempDenseV_of_pivTempDense`). The geometric (kernel)
    part is proved with Galois elements of a base point over a rational point. §3.2 row WP-TDV.
  - *Status WP-TED (2026-12-30, PR #140, branch `wp-ted`).* **`TempEtaleDenseV` proved; no longer a debt**: from
    transitivity of `Π_v` on the fibres at `Vv D v` of a dominating subclass of `galO` (`tempEtaleDenseV_of_trans`), hence
    from #7 (`tempEtaleDenseV_of_piv`, `tempDenseV_of_piv`, `MonoTheta/TempEtaleDense.lean`); the coverings of tfg's
    Galois objects are surjective (`coverSurj_galClassO`) and `π₁ᵉᵗ` acts by Galois elements (`equivPi1`). Vacuous on main
    if #7 (`galO` form) is false (WP-GFS2); intended instance `galOI` (PR #130). §3.2 row WP-TED.
- **WP-S** ∥ *Phase I switch for MR9* (§5): introduce `AbsTopIIICor110h D v := FieldLiftEtAlg D v` (#12) with a
  debts.txt line. Derive `ResInputs`, `vdashRes`, `PFixedLift` and `TauLift` from it plus #5, #7, #8
  (`TempAutExtends`). About 300 lines, mostly re-wiring existing reductions.
  *Status (PR #42):* done with one deviation. `PFixedLift` (all `v`) and `TauLift` (`v ∉ V^bad`) follow from #12;
  `TauLift` at `V^bad` is **not** a consequence of assumption #12 and `resInputs_phase1` takes it as an explicit
  hypothesis (IUT I Ex 3.2 (vi)(f), IUT-internal), to be proved in WP-B1/WP-H2.

### Stage 2
- **WP-A3** (after A1, A2) *Tensor packets and the raw output (a).* For a procession `P`, the `j`-th capsule
  gives `⊗_{t ≤ j} ⊕_v I(P_{j,t,v})`. The (Ind2)-action, the volume from `Concrete/LocalConstruct/Volume`
  `componentVol`, and the functor `Input D ⥤ Type`. 1–2 k lines.
  - *Status (PR #50, branch `wp-a3-tensor-packets`, 2026-12-22): done at `V^non`, no hypotheses, no
    debts.* Files `Iut/Multiradial/LogShell/{Packet,PadicLinear,KummerAction,TensorFrame,TensorPacket}.lean`.
    - **Factors.** `capsuleShells D : Input D ⥤ Type`, `P ↦ ∏_{j,t,v} 𝓘(P_{j,t,v})` at all places
      (WP-A1 at `V^non`, WP-A2 at `V^arc`; label permutations included).
    - **(Ind2).** `Ind2At P`: independent copies of `Ism(P_{j,t,v})` (`IsmOn`) and `ℤ/2`, one for
      every component. They are transported along isomorphisms, and the transport of log-shells is
      equivariant (`capsuleShells_map_smul`). *By construction* at `V^non`: `IsmFull.map` / `ismOnMap`
      is defined as conjugation by the transport of log-shells, so the equivariance is
      `coe_ismOnMap_apply` + `Shell.map_symm_map`. The real inputs are `IsmOn.permCongr_mem` (WP-A1:
      the conjugate stays in `Ism`) and, at `V^arc`, `arcLogShellFunctor_map_smul` (WP-A2).
    - **Packets.** `tensorPacketFunctor D : Input D ⥤ Type`, `P ↦ ∏_{j,p} ⊗_{ℚ_p, t ≤ j} ⊕_{v ∣ p} K_v`,
      read on `P` through the identifications `P_{j,t,v} ≌ B(G_v)⁰`. `Aut(G_v)` acts on `K_v`
      through the Kummer identification `𝒪^×(G_v) ⊗ ℚ ≅ K_v` (`kvAct`). This action is `ℚ_p`-linear
      because it preserves the log-shell (`PadicLinear.lean`); it is not induced by `Aut(K_v)` in
      general.
    - **Bijectivity.** `TensorPacket.modelEquiv` shows that reading through any identifications is a
      bijection with the model packet.
    - **Volumes.** `packetVol` is `componentVol` of the concrete packet `⊗_t K_{c t}`. It is
      independent of the identifications (`packetVol_eq`, the invariance of IUT III Prop 3.9 (i) under
      all of `Aut(G_v)`) and natural in isomorphisms of processions (`packetVol_map`).
    - **The fixed `Ind2 D` of `Main.lean` cannot act naturally.** `IsmV` does not commute with
      `Aut(G_v)`, and isomorphisms of processions permute the labels. WP-RAW must adapt `RawOutput`
      to the input-dependent `Ind2At P` (module docstring of `Packet.lean`).
    - **Not done.**
      - The action of `Ism(P_{j,t,v})` on the packets: `IsmOn` lives in `k∼ = ℚ ⊗ O^{×μ}`, so it needs
        the comparison `monoShell' ≅ monoLogShell` left open by WP-A1.
      - Archimedean packets.
      - The weighted sum over the summands `c` (`processionVol`).
- **WP-H2** (after H1, S) *Θ^{±ell}NF-Hodge theater with F-strips.* `HT D` over `DHT D`; Kummer through
  `kummerLift`; Cor 5.6 (i) from `ThetaHT.isoToD_bijective`; prove `Cor53iv` (§3.2) with #9, #10 (and with
  `CuspDecompFix` first restricted to places `W` over the origin of `E`, since it is false for arbitrary `W`
  (`not_cuspDecompFix_tateGalDeck_top`), and only then proved, §3.2; `ActCompat` is discharged). Prove that the procession of the HT's `D⊢`-strips is
  isomorphic to `coricProc` (§2). 1.5–2.5 k. **May need splitting** (proving Cor 5.3 (iv) at `V^bad` is
  multi-session on its own).
  - *Status (PR #52, `Theater/HT.lean`, 2026-12-22): first half done (WP-H2a).*
    - `TempSlotModel` now takes tempered data at `v ∈ V^bad` only. `tempSlotV D` is the slot at the
      genuine `tempFrobV`, so `ThetaHT` no longer needs an abstract slot at the genuine instance.
      `thetaHTOfThetaData D` is the Θ-HT built from `D`.
    - `HT D` contains a Θ-HT, the capsules `†F_T`, `†F_J` of `F`-prime-strips, `†D^⊚`, `†D^⊚±`, and the
      Θ^ell-bridge (Def 6.11 (ii)) and only the D-part of the NF-bridge (Def 5.5 (i)) *(superseded by the WP-H2b status below)*. The bridges are `D`-bridges on the associated
      `D`-strips (`HT.toDHT`); `HT.ofThetaData D` has the model bridges of `DHT.ofThetaData D`.
    - `HT.Iso` (§0 classes) and `DHT.IsoClass`, through `PolyMor.pullCls`.
    - **`HT.isoToD_bijective`** (Cor 5.6 (i) together with Cor 6.12 (i); for the NF-bridge only its D-part, so not Cor 5.6 (ii); *superseded by the WP-H2b status below*) from `ResInputs` (whose
      Kummer surjectivity is `kummerLift`) and `Cor53iv` for `tempSlotV`. `HT.isoToD_bijective_phase1`
      gives the same from `AbsTopIIICor110h` via `resInputs_phase1_all`. `HT.nonempty_iso`: any two `HT`s
      are isomorphic (same inputs).
    - `Cor53iv` for `tempSlotV` is reduced (`cor53iv_tempSlotV`) to `AutRigid` and `TempAutLift` of
      `tempFrobV`. It is **not proved**.
  - *Remaining (WP-H2b):*
    - **P-Cor53iv (PR #67): the next item cannot be done for the present model.** `AutRigid(tempFrobV)` is
      false given a trivial centre of `Π_v` (`not_autRigid_tempFrobV_of_center`; §3.2 `Cor53iv` row).
      First a model of `F_v` that sees `Π_v` faithfully is needed. *(Done by WP-H2d: `tempFrobVF`.)*
      The item below is kept for the record:
    - Prove `AutRigid(tempFrobV)` (via `tempSlot_cor53iv_of_fixes`: `FixesRat`, `CuspCompat`, `DivGen`,
      with `CuspDecompFix` — reduced in `EllTateCusp.lean`, §3.2; its statement must first be restricted to places `W` over the origin of `E`, because it is false for arbitrary `W` (`not_cuspDecompFix_tateGalDeck_top`), and only then proved — and `ActCompat`, discharged:
      `actCompat_tempFrobV`) and `TempAutLift` (#9, #10), i.e. `Cor53iv`.
    - `TauLift` at `V^bad` (IUT I Ex 3.2 (vi)(f): `q̲_v` up to `μ_{2l}` from the étale theta function,
      [EtTh] Cor 2.8). It needs WP-B1's theta classes, so it stays an input of `resInputs_phase1_all`.
    - The global part of the NF-bridge (Def 5.5 (i)): `F^⊚`, `F^⊛`, `⇢` and the lift `ψ^NF` of the
      `D-NF`-bridge (Cor 5.6 (ii) content). `HT` has only the D-part. Owner: WP-H2b / WP-C. *(Superseded: the global part is done in WP-H2b, `ψ^NF` is in WP-H2c.)*
    - The Θ-bridge `†F_J → †HT^Θ` and the Θ^±-bridge `†F_T → †F_≻` (Def 5.5 (ii), 6.11 (i)), and the
      gluings (Cor 5.6 (iii), 6.12 (ii), Prop 6.7). These need the `D`-Θ- and `D`-Θ^±-bridges, which
      are missing in `DHT` (WP-H1 remainder). Until then `theta` and the capsules of an `HT` are not
      linked, and `HT.isoToD_bijective` is a product statement.
    - The procession of the HT's `D⊢`-strips and its comparison with `coricProc`. This needs an
      object-level `D ↦ D⊢` for prime-strips (only the model functor `PrimeStrip.toVdash` exists).
      Owner: WP-H2b or WP-Λ.
  - *Status WP-H2b (PR #57, branch `wp-h2b-ht`, 2026-12-23): the NF-bridge part done; the rest
    is split off as WP-H2c (below).* `Theater/NFBridge.lean`: the global part `‡F^⊚ ⇢ ‡F^⊛` of the
    NF-bridge (Def 5.5 (i) (b), (c)), built from `D`: `fStarFrob D` (`F^⊛` over `†D^⊛`),
    `fCircFrob D` (`F^⊛|D^⊚`, monoids pulled back along `circToStar`, i.e. along
    `π₁(C̲_K) ↪ π₁(C_K) ↪ π₁(C_{F_mod})`), `restrictStar`, `FCircCat`/`FStarCat`/`NFArrow`/`NFGlobal`,
    `NFGlobal.Iso`, `nonempty_iso` (no hypotheses), `NFGlobal.Iso.toD_bijective` from the new
    IUT-internal debt `Cor53i` (Cor 5.3 (i) for the models, §3.2). Ex 5.1 (i): every `D^⊚`-iso has a
    unique compatible `D^⊛`-iso (`exists_starIso` from `hEl`, `hS`, `hDGC`, `hj`; `starIso_unique`
    without inputs, via the new `Theater/MapRigid.lean`), so `NFGlobal.Iso.toDcirc_bijective`:
    `Isom(F^⊚ ⇢ F^⊛) ≅ Isom(D^⊚)`. `HT` records `NFGlobal` (`HT.Dcirc` = base category of `†F^⊚`),
    `HT.Iso` an `NFGlobal.Iso`; `HT.isoToD_bijective` (Cor 5.6 (i), 6.12 (i) and the NF-bridge part
    of 5.6 (ii) for the data recorded) takes `Cor53i`, `hEl`, `hS`, `hDGC`, `hj` in addition.
    Deviation: Cor 5.6 (ii) is covered for isomorphisms compatible with `⇢` on the base categories
    only (not with `‡F^⊚ ≅ ‡F^⊛|‡D^⊚`), and without `ψ^NF`. The uniqueness of `‡D^⊛` is IUT I
    Ex 5.1 (i) together with (iii).
- **WP-H2c** (after WP-H2b; multi-session) *Rest of the Θ^{±ell}NF-Hodge theater.*
  - Frobenioid-level compatibility of isomorphisms with `⇢` (the `res` functors): the lifts given by
    `Cor53i` must be compatible with `‡F^⊚ ≅ ‡F^⊛|‡D^⊚`. Then `HT.isoToD_bijective` covers Cor 5.6 (ii)
    for isomorphisms compatible with `⇢` on the Frobenioids, not only on the base categories.
  - *(Superseded by the correction below, WP-H2c.)* Prove `Cor53i`. Through `modelFrob_autRigid` with `π_c = id`, `π_n = 0`, the injectivity reduces
    to `FixesRat` (the Kummer step, IUT I Ex 5.1 (v): `M^⊛(†D^⊚) ≅ †M^⊛`), `DivGen` (finite class
    groups) and torsion-freeness. The surjectivity needs automorphisms of the model Frobenioids
    over `isoFunctor α` (for `F^⊚`: from `piCKu_aut_eq_conj`).
  - `ψ^NF : ‡F_J → ‡F^⊚` (Def 5.5 (i) (d)); it needs the localisations `‡F^⊚|δ` (Ex 5.4 (iv)).
  - Cor 5.3 (iv) for `tempFrobV` (`AutRigid`: `FixesRat`, `CuspCompat`, `DivGen`; `TempAutLift`)
    and `TauLift` at `V^bad` (needs WP-B1). P-Cor53iv: `AutRigid` (so Cor 5.3 (iv)) is **false** for
    the model `tempFrobV`, given a trivial centre of `Π_v` (§3.2); a faithful model of `F_v` is needed.
    *(WP-H2d: the faithful model `tempFrobVF`, `AutRigid` reduced to the divisor part and two Kummer
    inputs.)*
  - The Θ- and Θ^±-bridges and the gluings (Cor 5.6 (iii), 6.12 (ii), Prop 6.7). They need the
    genuine evaluation sections `G_v → Π_v` at `V^bad` (IUT I Ex 4.4 (i)) for the model `D-Θ`-bridge.
  - The procession of the HT's `D⊢`-strips vs `coricProc`. It needs the `|T|`-capsule (Prop 6.7, 6.9)
    and `D ↦ D⊢` at `V^arc` (`DStripNon.toVdash` exists at `V^non` only).
  - *Status WP-H2c (PR #58, branch `wp-h2c-ht`, 2026-12-23): first part done — `Cor53i` is proved
    (`cor53i_of_cmod`), so it is no longer a debt.*
    - Proved without named hypotheses: the rigidity half of `Cor53i`.
    - Proved from the named classical inputs of `piCKu_aut_eq_conj`: the lifting half for `F^⊚`.
    - Proved from `hEl`, `hDGC`, `hj` and the new named classical input `CmodSemiAbsConj` (§3.1
      #19): the lifting half for `F^⊛` (`fStarFrob_autLift`).
    - IUT-internal debts left by this package: none new. `Cor53iLiftStar` is gone.
    - **Proved, no named hypotheses** (`fStarFrob_autRigid`, `fCircFrob_autRigid`,
      `Theater/NFBridge.lean`): every automorphism of `F^⊛`, resp. `F^⊚`, over the identity of the
      base is 2-isomorphic to the identity. So `F ↦ D` is injective on isomorphism classes; this
      is IUT I Cor 5.3 (i), injectivity. Both are instances of `galModel_autRigid`
      (`PrimeStrip/GalModelRigid.lean`), which applies to any model Frobenioid over `B(Γ)⁰` with the
      monoids of [FrdI] Ex 6.3 pulled back along a functor to `B(Gal(F̄/F))⁰` induced by a
      continuous `Γ → Gal(F̄/F)`.
    - **Proof** (not IUT I's proof, which uses Ex 5.1 (v) and [AbsTopIII] Thm 1.9). An automorphism
      over the identity induces natural automorphisms `ψ_A` of the rational functions
      (`PrimeStrip/ModelAutPsi.lean`).
      - The `ψ_A` glue to a `Gal(F̄/K₀)`-equivariant multiplicative `ψ : F̄ → F̄`.
      - `Frobenioid/NFKummerRigid.lean` (Kummer step, valuation step, `⋂_m L^{×m} = 1` by
        Dirichlet's unit theorem) gives `ψ = id`. Integrality comes from the effective cone,
        `ArithDiv.isIntegral_of_divG`.
      - The divisor step, `Frobenioid/ArithDivRigid.lean`, uses the effective cones and Mathlib's
        weak approximation at the archimedean places.
      - All inputs are Mathlib theorems.
    - **Correction to the plan above:** `DivGen` with `π_c = id`, `π_n = 0` is false for these
      models (the archimedean coordinates of `Φ^gp` are real), so `modelFrob_autRigid` is not used.
    - **Lifting for `F^⊚`** (`fCircFrob_autLift`). Automorphisms of `π₁(C̲_K)` are conjugations
      by `π₁(C_{F_mod})` (`piCKu_aut_eq_conj`, with its named classical inputs). The model is
      transported along `y ↦ g y` on the fields (`GalModel.liftIso`,
      `PrimeStrip/GalModelLift.lean`, via `FrobCat.Iso.ofTransport`).
    - **Lifting for `F^⊛`** (`fStarFrob_autLift`). A self-equivalence of `†D^⊛` is `α_*` for
      `α ∈ Aut(π₁(C_{F_mod}))`. Every such `α` is inner (`piCmod_aut_inner`,
      `HodgeTheater/DStarCmodAut.lean`), so `α_* ≅ id` lifts to the identity of `F^⊛`
      (`fStarFrob_autLift_of_inner`). The inner-ness has three steps:
      - `α` preserves `Δ_{C_{F_mod}}` (`cmodStrictSemiAbs`, proved from `hEl` as `ckStrictSemiAbs`);
      - `α` acts on `Gal(F̄/F_mod)` by an inner automorphism (`CmodSemiAbsConj`, **named input**);
      - `piCmod_selfComm` (from `hDGC`, `hj`) applied to `id` and `α`.
    - **About `CmodSemiAbsConj`** (§3.1 #19, debts.txt). It follows from [AbsTopIII] §5
      (`Aut(X) ≅ Out(Π_X)` compatibly with `Out(G_F)`, by the functoriality of Thm 1.9) for
      `X = C_{F_mod}`, together with the field of moduli of `C_F` being `F_mod`. That last step is
      elementary but **not stated verbatim in the papers**. IUT I proves Cor 5.3 (i) from the same
      Thm 1.9, through Ex 5.1 (v). The repository's proof of the `C_K` analogue (`ckSemiAbsConj`)
      does not carry over: it needs `α(Π_{X_K}) = Π_{X_K}`, which uses `E_K[ℓ] ⊆ E(K)`. Over
      `F_mod`, `α` may move `Π_{X_{F_mod}}` to the `π₁` of a quadratic twist. To prove it one would
      need: the functoriality of Thm 1.9 for isomorphisms between a curve and its twist (the
      generic `gkIso_eq_conj` allows two curves, but `σ(j) = j`, `nfConstEquiv_fix_j`, is proved
      for automorphisms only), and an identification of the twisted subgroup with the `π₁` of the
      twisted curve.
    - Consumers: `NFGlobal.Iso.toD_bijective`, `toDcirc_bijective`, `HT.isoToD_bijective`
      (`_phase1`, `nonempty_iso`) now take `CmodSemiAbsConj` in place of `Cor53iLiftStar`.
    - **Not started:** `ψ^NF`; Cor 5.3 (iv) for `tempFrobV`; the Θ-/Θ^±-bridges and the gluings;
      the procession of the HT's `D⊢`-strips vs `coricProc` (all as listed above).
  - *Status WP-H2c part 2 (branch `wp-h2c2-ht`, 2026-12-24): in progress.* Order of work:
    (1) Frobenioid-level compatibility of `NFGlobal.Iso` with `⇢` (the `res` functors);
    (2) `ψ^NF` and the localisations `F^⊚|δ`; (3) the Θ-/Θ^±-bridges and the gluings;
    (4) the `D⊢`-procession vs `coricProc`. The status is updated at the end of the package.
    - **(1) done.** `NFGlobal.Iso` now requires compatibility with `⇢` on the base categories **and**
      on the functors `‡F^⊚ ⥤ ‡F^⊛` (`NFArrow.IsoCompat`, `Theater/NFBridge.lean`). The bijectivity
      statements are in `Theater/NFBridgeLift.lean`: `NFGlobal.Iso.toDcirc_bijective`, `toD_bijective`
      (IUT I Cor 5.3 (i) with Ex 5.1 (i)), and through them `HT.isoToD_bijective(_phase1)`,
      `HT.nonempty_iso`. The base-only caveat is removed from their docstrings.
      - Injectivity: no named inputs (`NFGlobal.Iso.ext_of_toD` from `fCircFrob_autRigid`,
        `fStarFrob_autRigid`; `starIso_unique`).
      - Surjectivity: `NFGlobal.exists_iso_lift`, from `hEl`, `hS`, `hDGC`, `hj` (through
        `piCKu_aut_eq_conj`). The lifts are constructions: `liftCirc`, `liftStar` (`y ↦ g y` on the
        fields), with squares `restrictLiftSq` (from the generic `GalModel.liftIsoComapSq`,
        `PrimeStrip/GalModelLiftComap.lean`) and `circToStarLiftSq`.
      - **`CmodSemiAbsConj` (#19) is no longer an input** of these theorems. Only the automorphisms
        of `F^⊛` over conjugations `(conj γ)_*` are needed, and `liftStar` constructs them. #19 remains
        the input of `fStarFrob_autLift` / `cor53i_of_cmod`: every self-equivalence of `†D^⊛` lifts.
      - Not required: the two natural isomorphisms of `IsoCompat` (bases, Frobenioids) are not asked
        to be compatible with each other through the projections `‡F ⥤ ‡D`.
      - `HT.isoToD_bijective` still takes `Cor53iv` for `tempSlotV`. After the merge of WP-H2d (#69)
        the slot is `tempFrobVF`; `Cor53iv` there is reduced to inputs that are not proved and possibly
        false (`cor53iv_tempSlotV_of_kummer`, `CuspDivFixed`).
    - **(4) done, with deviations.** `PrimeStrip/ArcMonoAn.lean`: the archimedean
      mono-analyticisation on objects (IUT I Def 4.1 (iv), Ex 3.4 (ii)).
      - `TMVdash.ofEllSp S p` is `(O^▷(A_{S,p}), (0, 1])`, built from the CAF `A_{S,p} = Ell.EllField S.A p`
        (MR10). The absolute value and the ray do not depend on the identification `A_{S,p} ≅ ℂ`
        (`mem_cafOrhdSub_iff`, `mem_cafRaySub_iff`).
      - `DArcComp.toVdash` uses a chosen point `p`. `DStrip.toVdash` is the full `†D ↦ †D^⊢` (with
        `DStripNon.toVdash` at `V^non`).
      - `Theater/HTProc.lean`: `HT.vdashProc h A`, the procession of the `D⊢`-strips of the
        components `†F_t` of `†F_T` (Prop 6.9 (ii)).
      - `HT.nonempty_vdashProc_hom`: it is isomorphic to `coricProc D n`. **This holds by
        construction:** every `D⊢`-strip is isomorphic to the tautological one. It is not a proof of
        the label statements of Prop 6.9.
      - Deviations: without the `Θ^±`-bridge, the capsule `†D_|T|` of Def 6.4 (i) is not available, so
        the component labelled `t` is `†F_t` for the chart representative `t ∈ T`. Functoriality in
        isomorphisms of `HT`s is not proved. `D ↦ D⊢` at `V^arc` is defined on objects only.
    - **(2) not done; blocker.** `ψ^NF` needs `†F^⊚|δ` (Ex 5.4 (iv)): at a nonarchimedean
      `δ`-valuation, the `p_v`-adic Frobenioid of `Π_v ↷ O^▷` restricted from `F^⊚`. That is the
      completion of the fixed fields `F̄^U` at the places above `v`, together with the decomposition
      embedding `Π_v → π₁(C̲_K)` (`piToCK`, which exists). At the archimedean places it is [AbsTopIII]
      Cor 2.8, 2.9. Neither the completion step nor its identification with `C_v` (`cvFrob`,
      `\bar{ℚ}_p^×`) is formalised. Defining `†F^⊚|δ` as the tautological `F`-strip would be a stand-in.
    - **(3) not done; blockers.** (a) The `D-Θ^±`-bridge (Def 6.4 (i)) needs `Aut_+(†D_v)`, i.e. the
      sign `Aut(†D_v) ↠ {±1}` from the `±`-label classes of cusps of `†D_v` (Def 6.1 (iii)). Local
      cusps of `Π_v` are not formalised; the cusp files `Theater/Cusp*.lean` treat the global
      orbicurves. (b) The `D-Θ`-bridge (Def 4.6 (ii), Ex 4.4 (i)) needs the evaluation sections
      `G_v → Π_v` at `V^bad` for the genuine `Π_v`; WP-B2a has them only for MR14's Tate curve.
      The gluings (Cor 5.6 (iii), 6.12 (ii), Prop 6.7) need both. None of this depends on `V^bad`
      Frobenioid rigidity (#67, WP-H2d).
- **WP-H2e** (after WP-H2c part 2) *`Θ^±`- and `Θ`-bridges and the gluings* (IUT I Def 4.6, 6.1 (iii),
  6.4, 6.11; Cor 5.6 (iii), 6.12 (ii), Prop 6.7).
  - *Status (2026-12-25, PR #75, branch `wp-h2e`): partly done.* All at `v ∈ V^non`, objects level.
    New files: `Theater/{PlusAut,LocalPmLabel,ThetaPmBridge,ThetaBridge}.lean`,
    `PrimeStrip/XvTorsion.lean`. No new named debt; no `sorry`/axiom. Lesson: compiling these files
    locally needs the elaboration to stay generic (the first version of `LocalPmLabel`, which
    composed `pi1EquivC` at the concrete `Π_v`, exhausted 12 GB); now each file builds in seconds.
    - **Blocker (a), done in the following form.** `Theater/PlusAut.lean` (generic group theory):
      `Aut_+` / `Aut_±` for a group with decomposition groups over labels in an abelian group `Q`
      (automorphisms acting on labels by `z ↦ z + b` resp. `z ↦ ±z + b`), inner automorphisms positive
      (`DecConj`), the sign with kernel `Aut_+` under separation `Sep`, pull-back of `DecConj`/`Sep`
      along homomorphisms. `Theater/LocalPmLabel.lean`: the instance at the genuine `Π_v` with the
      cuspidal places of `X̲_v` and the preimages of the cuspidal decomposition groups of `π₁(X̲_v)`
      (`decV`; tempered-to-étale at `V^bad`). Proved: `DecConj` at all `v`, `Sep` ([AbsTopI] Lemma
      4.5 (v)) at `V^good` (`sepV_of_good`), hence the sign `signV` with kernel `autPlusV` there
      (its input `∃ z ∈ Q, 2 z ≠ 0` is proved: `exists_two_smul_ne_zero_Xv`, `|Q| = ℓ` odd).
      At `V^bad`, `Sep` only under an unproved density hypothesis (`sepV_of_dense`, no consumer).
      `PrimeStrip/XvTorsion.lean`: `|E(K_v)[ℓ]| = ℓ²` (`card_torsion_Xv`). **Deviations:** labels
      are read off the Galois model of `Π_v`, not group-theoretically from an abstract `†D_v`; that
      every automorphism lies in `Aut_±` is not proved; `Aut_+` allows translations of the labels
      (the model `X̲_v` has automorphisms translating the cusps); at `V^bad` the repository's `Π_v` is
      the tempered group of `X̲_v`, not of `X̲̲_v`.
    - **`D-Θ^±`-bridges, done (model level, by transport).** `Theater/ThetaPmBridge.lean`: signed
      `+`-full poly-automorphisms of `B(P)⁰` (members are isomorphisms; signs multiply;
      `Aut_+ ∘ signed = signed = signed ∘ Aut_+`), at `D_v`; the model `φ^Θ±` (Ex 6.2 (i)) and
      Ex 6.2 (ii), (iii) compatibilities (`negOne_compat`, `signed_compat`; nonemptiness of the
      negative poly-automorphism is not proved); `DPmBridge` (Def 6.4 (i)) with isomorphisms,
      `ofThetaData`, `nonempty_iso`; `DPmEllHT` (Def 6.4 (iii), with `phiEllT` of `DHT`), `toPmBridge`,
      `ofThetaData`, `nonempty_iso`. The `nonempty_iso`s hold by construction (every bridge is a
      transport of the model); not proofs of Cor 6.12 / Prop 6.6.
    - **`D-Θ`-bridges and Prop 6.7: done at `V^good`, `V^bad` blocked by (b).**
      `Theater/ThetaBridge.lean`: `PolyMor.pull_full`; the model `φ^Θ` (Ex 4.4) with the `V^bad`
      part a function of an input family `sec` of homomorphisms `G_v → Π_v`; `DThetaBridge`
      (Def 4.6 (ii)); `DThetaBridge.phi_good` (at `V^good` every constituent is the full
      poly-isomorphism, choice-free); `DPmBridge.toTheta` (Prop 6.7) with `toTheta_phi_good` and
      `phi_subset_toTheta_good` (the `+`-full constituents lie in the full ones). At `V^bad`,
      `toTheta` depends on isomorphisms chosen from `isPm` and on `sec`.
    - **Not done.** (b) genuine evaluation sections `G_v → Π_v` at `V^bad` (needs a change of base
      point for the tempered `Π_v`, cf. `PrimeStrip/PivBadH3.lean`, and the evaluation points on
      `X̲_v` of `D`, which WP-B2a has only on MR14's Tate curve); the gluing of the `D-Θ`-bridge with
      the `D-NF`-bridge of `DHT` (Cor 5.6 (iii), 6.12 (ii); `†D_J` is still independent of `†D_T`);
      the identification `†D_≻ = †D_0` of Prop 6.7, well-definedness/functoriality of `toTheta`;
      replacing `full` by `Aut_+` in the model `φ^Θell` (Ex 6.3 (i)); the `F`-level bridges of `HT`.
- **WP-H2d** (after P-Cor53iv) *A faithful tempered Frobenioid at `V^bad`.*
  - *Status (2026-12-24, PR #69, branch `wp-h2d-faithful-tempfrob`): (1) done, (2) reduced, (3) done.*
    Design note: `Plans/WPH2dFaithfulTempFrob.md`.
    - (1) `tempFrobVF hv` replaces `tempFrobV` in `tempSlotV`; the `TempSlot` interface is unchanged.
      It is built from the action of `Π_v` on the function field of all finite étale coverings of
      `X̲_v`, with divisors on the cusps (§3.2 `Cor53iv` row: construction, inputs used, deviations).
      Faithful given the new §3.1 row #20 `TempToEtInjV`.
    - (2) `AutRigid(tempFrobVF)` ⇐ `CuspDivFixed` + `KummerGeomV` + `ConstNoDivV`. The Kummer step,
      `ons` and `roots` are proved. Not done: the divisor part; `geom` and `nodiv`.
    - (3) `cor53iv_tempSlotV_of_kummer`, `HT.isoToD_bijective_phase1` take the reduced inputs.
      PR #67's refutation is kept for the old model (`tempSlotDeck`).
    - New files: `Frobenioid/Tempered/{FieldFrob,FieldKummer,PoleOrder,GaloisFieldPrimes,GaloisKummerRoots}.lean`
      and `Multiradial/PrimeStrip/{ModelAutKummer,FieldAutRigid,FaithfulTempFrob}.lean`.
    - Next: `geom` (a unit of a covering whose Kummer covering is geometric, plus the density of
      `Π^tp` in `π₁^et`); `nodiv` (open images in `G_{K_v}`, `⋂_N (L^×)^N = 1`). For `CuspDivFixed`:
      classify the positive natural automorphisms of `PrimeDiv.divMonoid` (permutations and
      rescalings of the primes), then use the decomposition groups of the cusps (commensurable
      terminality, [AbsAnab] Lemma 1.3.7) or orders of suitable units. `TempAutLift` for `tempFrobVF`
      needs automorphisms of `Π_v` to come from automorphisms of `M_v` ([AbsTopIII] Thm 1.9 / the
      semi-absolute Grothendieck conjecture).
- **WP-H2f** (after WP-H2c part 2) *The localisations `F^⊚|δ` and `ψ^NF`* (IUT I Ex 5.4 (iv), (v),
  Def 5.5 (i) (d)).
  - *Status (2026-12-25, PR #76, branch `wp-h2f`): `V^non` done (the equivariant embedding exists,
    `decompEmbExists`, proved); `V^arc` not done; nonemptiness of `ψ^NF` not proved.*
  - **Generic, proved, no named hypotheses** (`Theater/LocalCompletion.lean`). For an intermediate
    field `L` of `\bar{ℚ}_p/ℚ_p`, the restriction `resQbar : G_L → Gal(\bar{ℚ}/ℚ)` is continuous and
    injective (density of `\bar{ℚ}`). `adjoin_qbar_inter_fixedField`: `L(\bar{ℚ} ∩ \bar{ℚ}_p^H) = \bar{ℚ}_p^H`
    for **every** subgroup `H ≤ G_L` (infinite Galois theory of `\bar{ℚ}/ℚ` and of `\bar{ℚ}_p/L`,
    compactness of `G_L`). For an embedding `ι : F̄ ↪ \bar{ℚ}_p` equivariant for `ρ : Π → Aut(F̄)` and
    `π : Π → G_L`: `locField_eq_fixedField`, `L(ι(F̄^{ρ(U)})) = \bar{ℚ}_p^{π(U)}`, i.e. **the completion
    of the fixed field of `ρ(U)` is the fixed field of `π(U)`**. The completion is defined as the
    compositum `L · ι(F̄^{ρ(U)})`; that it is the topological closure is not formalised.
  - **Instantiation** (`Theater/FCircLoc.lean`). `decompGal D v : Π_v → π₁(C̲_K) → π₁(C_{F_mod}) ↠
    Gal(F̄/F_mod)`; `LocEmb D v` = equivariant embeddings for `decompGal D v` and `piToG D v`.
    `fCircLocFrob D v ι` = the Galois model Frobenioid over `D_v` of the `Π_v`-module `L_v(ι(F̄))^×`.
    It depends on `F^⊚` only through the `π₁(C̲_K)`-module `F̄` from which `fCircFrob D` is built,
    plus `Π_v → G_v`, `L_v` and `ι`. `fCircLoc_level`: its level `Π_v/U` is the completion of
    `F̄^{ρ(U)}` (proved). `fCircLocIso : F^⊚|_v ≅ C_v` (proved, from `L_v(ι(F̄)) = \bar{ℚ}_p`; not a
    definitional equality). `fCircLocNon D ι : FStripNon D`. `V^bad` uses the same construction
    (`C_v` is the base-field hull); it does not use `tempFrobVF` or #67/#69.
  - **`ψ^NF`** (`Theater/NFBridgePsi.lean`): `HT.psiNF A ι j E`, the classes of isomorphisms
    `‡F_j|_{V^non} ≅ F^⊚|δ|_{V^non}` whose `D`-parts, composed with `φ_v = phiNFDot D v` and
    `E : ‡D^⊚ ≌ D^⊚` (the choice of `δ`), lie in `A.phiNF j v`. Derived data, not a field of `HT`.
    `psiNF_liesOver` holds **by definition**. `psiNF_toD_injective` (uniqueness) and
    `exists_psiNF_of_toD`, `psiNF_toD_bijOn` (existence of lifts of the `D`-classes lying over
    `φ^NF`) come from Cor 5.3 (ii) (`FStripNon.isoClassToD_bijective`, inputs `DeltaCharacteristic`,
    H3, `PivCountable`).
  - **Done (`Theater/DecompEmb.lean`).** (a) `decompEmbExists`: an equivariant `ι` exists (§3.2;
    formerly the unproved `DecompEmbExists`); it was a
    compatibility of the repository's `π₁` maps on the fields of constants.
  - **Not done.** (b) `V^arc`: IUT I uses
    [AbsTopIII] Cor 2.8, 2.9; the archimedean `D_v` is the fixed `E_{Λ₀}` (caveat H5). (c) Nonemptiness
    of `ψ^NF_j` (needs composition lemmas for `GalMor`; for labels `j ≠ 1`, `E` must be twisted by an
    element of `Aut(D^⊚)` with `χ = j`) — **done in WP-H2g**. (d) Compatibility of `HT.Iso` with
    `ψ^NF` — **done in WP-H2g**. (e) Other
    `δ`-valuations (the fibre of `V^{±un} → V_mod`).
- **WP-H2g** (after WP-H2f) *`ψ^NF` nonempty, `HT.Iso` compatibility, `V^arc`* (IUT I Ex 5.4 (iv),
  (v), Def 5.5 (i) (d), Cor 5.6).
  - *Status (2026-12-25, PR #80, branch `wp-h2g`): (1) and (2) done (proved, no new debt); (3) `V^arc`
    not done (blocked by H5, see below; WP-ARC lifts H5 at the level of the model but the localisation at
    `V^arc` is still missing, see §4 WP-ARC); (4) not done.*
  - **(1) `ψ^NF_j` nonempty** (`Theater/NFBridgePsiIso.lean`). `HT.liesOverNF_twist`: for `(f, E')`
    from `HT.isNF` and `γ ∈ N(π₁(C̲_K))` with `χ(γ) = j`, put `E = twistE E' γ = E' ⋙ (conj γ)⁻¹_*`.
    Then **every** class `‡D_j|_{V^non} ≅ D(F^⊚|δ)|_{V^non}` lies over `‡φ^NF_j`. Proof: the
    transported `φ_v` is the composite `α ∘ φ_v ∘ id ∘ γ` (`α ∈ Aut(D_v)`, `id ∈ Aut_ϵ`, `χ(γ) = j`),
    an element of the model `φ^NF_⋇` at `j`. This uses the composition lemmas `isComp_mk_of_eq`
    and `mk_mem_full_comp` (generic). Hence `HT.psiNF_twist_eq_univ`: `ψ^NF_j(E)` = all classes
    (the *full* poly-isomorphism of IUT I Ex 5.4 (iv)). `HT.psiNF_twist_nonempty` (every constituent
    is isomorphic to `C_v`). `HT.exists_psiNF_eq_univ_one`: for label `1`, with no named
    hypotheses, for **every** `HT`. `HT.exists_psiNF_nonempty`: for every `j` and every `HT`,
    from the inputs `hEl`, `hS`, `hDGC`, `hj` of `chi_surjective`. `HT.ofThetaData_psiNF_eq_univ`:
    the model. **Honest reading:** `LiesOverNF` (an inclusion) constrains only `E`. Proved:
    for every `E`, `ψ^NF_j(E)` is empty or everything (`HT.psiNF_eq_empty_or_univ`). The reason is
    that `‡φ^NF_j` is stable under pre-composition with `Aut(‡D_{j,v})` (`HT.phiNF_pullCls_left_subset`,
    from `phiNFStarEps_pull_left`). The uniqueness of WP-H2f (`psiNF_toD_injective`) is about
    classes inside this full poly-isomorphism. That the other `E` give the empty set is not
    proved.
  - **(2) `HT.Iso` and `ψ^NF`.** `HT.liesOverNF_iso`, `HT.Iso.mem_psiNF_iff`, `HT.Iso.psiNF_bijOn`:
    for `x : A.Iso h B` and a representative `e` of `x.nf.Fcirc.toD`, pre-composition with
    `x.FJ j` maps `B.psiNF ι j E` bijectively onto `A.psiNF ι j (e ⋙ E)`. Proved from
    `x.compat_NF` (generic `PolyMor.pullCls_trans`, `PolyMor.pullCls_subset_iff`). So the
    `ψ^NF`-compatibility of Def 5.5 (i) follows from the `D`-compatibility (as in Cor 5.6), and
    `HT.Iso` needs no `ψ^NF`-field.
  - **(3) `V^arc`: not done; blocked by H5.** IUT I Ex 5.4 (iv) (iut1.txt l.9077–9082) builds
    `F^⊚|_v` at archimedean `v` "by applying the functorial algorithm for reconstructing the
    corresponding Aut-holomorphic orbispace at v given in [AbsTopIII], Corollaries 2.8, 2.9". An
    archimedean `F`-constituent (`FArcComp`) must be isomorphic to `fArcModel = (C_v, E_{Λ₀}, κ_v)`.
    Its `D`-part is the fixed torus `E_{Λ₀}` (caveat H5), not `E_v(ℂ)`. A localisation of `F^⊚`
    along a complex embedding of `F̄` produces data attached to `E_v(ℂ)`. It can be compared with
    an `FArcComp` only through an isomorphism `E_v(ℂ) ≅ E_{Λ₀}` of Aut-holomorphic spaces, which
    exists only if `j(E_v) = 1728`. Putting the tautological archimedean constituent in its place
    would be a stand-in. So `V^arc` needs H5 resolved first (the period lattice of `E_v`, MR10
    side). It does not need a new §3.1 input.
  - **(4) "lies over" as equality: not done.** Ex 5.4 (iv) says a poly-morphism `‡F → †F^⊚` "may
    be thought of as 'lying over' an induced poly-morphism `‡D → †D^⊚`". It "is fixed by […]
    post-composition with automorphisms `∈ Aut_ϵ(†F^⊚)`" (l.9115–9119). So the induced
    poly-morphism of the full poly-isomorphism is the `Aut(D_v)`-orbit of `φ_v`, saturated by
    `Aut_ϵ(D^⊚)`. Proving that this saturation equals `φ^NF_j` (and not only lies in it) needs
    `act_j ∘ Aut_ϵ ⊆ Aut_ϵ ∘ act_j` and a description of the induced poly-morphism. Not formalised.
- **WP-B1** (after B0) *Theta monoids* (IUT II Prop 3.1, 3.3, 3.4; III Prop 2.1): Kummer classes of the
  étale theta function in `envD`; `EtThThm16` (#14). 1.5–2 k.
  - *Status (2026-12-23, PR #61, branch `wp-b1-theta-monoids`; partly done, no new debt besides #14):*
    `EtaleTheta/Env/ThetaMonoid.lean` (generic, finite level `N`, model environment): the theta cocycles
    read off from datum (c) (`envThetaCocycles`; for `modelEnv … η` they are the class of `η`,
    `mem_envThetaCocycles_iff`), `Ψ_env = U · θ^ℕ` as a monoid of cocycles (`thetaMonoid`,
    `mem_thetaMonoid_iff`), independence of unit multiples (`thetaMonoid_mul_kummer`), the conjugation action of
    `Π_X` (`map_conjCoc_thetaMonoid`), and the transition maps for a change of coefficients `μ_{N'} ↠ μ_N`
    (`map_thetaMonoid_le`, `…_of_cohomologous`). `U` is an input there.
    `Multiradial/MonoTheta/ThetaMonoid.lean` (genuine, at `envD hv N x`): the unit/constant Kummer cocycles of
    `O^×_{K_v}`, `O^▷_{K_v}` (`unitKummerV`, `constKummerV`; generic `kummerCocycleK`, `unitKummerGens` for any
    field `k ⊆ k̄ ⊆ Ω`, evaluated at `K_v`), proved to be continuous `psiMu`-cocycles (`unitKummerV_le`) and
    compatible with `μ_n ↠ μ_m` (`transition_kummerCocycleK`); `thetaMonoidV hv N x` (uses `envD hv N x` only
    through datum (c)); `mem_thetaMonoidV_iff` (`Ψ_env = U · x^ℕ` modulo coboundaries);
    `thetaMonoidV_eq_of_cohomologous`; `map_conjCoc_thetaMonoidV` (IUT II Prop 3.1(i) "natural conjugation
    action by `Π_X`" at `envD`); `map_transition_thetaMonoidV` (`μ_n ↠ μ_m` maps `Ψ_env(envD n x)` into
    `Ψ_env(envD m x')` when `x'` is the reduction of `x`, compatibility an input). All of these are finite-level
    theorems about the model's datum (c), proved for every input class `x`: **the genuine theta class of `Π_v`
    is not constructed (WP-B0b), so nothing here is yet about the étale theta function of `X̲_v`.**
    `EtaleTheta/Env/EtThThm16.lean`: debt #14 `EtThThm16` about MR14's `thetaClassTemp` (for `X = E_q ∖ {O}`,
    not `X̲_v` of `D`; transporting it to `Π_v` needs WP-B0b's comparison), and `tempThetaAutLift_of_etThThm16`
    (PR #40's `TempThetaAutLift` ⇐ #14 + `TempSlim Π^tp_Y`, and ⇐ #14 + the published `TempSlimPiX` by `tempThetaAutLift_of_etThThm16_of_tempSlimPiX`; formerly `FISlim`, deleted by P-PiYFIOpen). **Not done:** the limit over `N` and `lim_J` (the
    `ℕ`-grading and the splittings up to torsion of Prop 3.1(i)), `ι`, `∞Ψ_env`; Prop 3.1(ii) "naturally
    isomorphic to `O^▷`" (not injective at a finite level); IUT II Prop 3.3, 3.4 (Frobenioid-theoretic theta
    monoids, the Kummer isomorphism; they need the theta function on the genuine `tempFrobV`); IUT III Prop 2.1;
    `TauLift` at `V^bad`, which does not follow from these files (it needs the evaluation of the theta function
    on `tempFrobV`, [EtTh] Cor 2.8; it stays an input, WP-H2b).
- **WP-C** ∥ (after H1; probably can start now, since `DCircCat D` and `recFunctionField` exist) *Global
  data (c).* **First** settle whether `Input` must include `n,∘D^⊚` (§1, (verify)); this must be done
  before WP-RAW. `M_MOD`, `M_mod` from `n,∘D^⊚` via `recFunctionField`
  (`Reconstruction/Thm19`), `F^⊩_mod`, `Prime ≅ V`; Prop 3.7; Prop 3.10 transported from `LogLink/Global.lean`.
  1.5–2 k.
  - **Status (WP-C, PR #47, branch `wp-c-global-data`):** partly done (without WP-H1). The
  deliverables "via `recFunctionField`", `F^⊩_mod` and `Prime ≅ V` on an abstract `D^⊚` are **open**;
  they are the follow-up package **WP-C2** (§4). Files in
    `Iut/Multiradial/Global/`:
    - `DCirc.lean`: the groupoid of `D^⊚`s.
    - `Contracted.lean`: `HShell`, a contracted product over a group `N` acting through `N →* Aut(G)`.
    - `Mod.lean`: `M^⊛_mod(†D^⊚)` (IUT I Ex 5.1 (i), (iii)) as a functor `DCircCat D ⥤ Type`. It is
      the `π₁(C_{F_mod})`-invariants of `F̄^×`, read through `†D^⊚ ≌ B(π₁(C̲_K))⁰` over
      `N(π₁(C̲_K))`. `Mmod.proj_map` holds by construction (model invariant set, trivial `N`-action); it is not a
      proof of the coricity of IUT I Ex 5.1 (v) / Thm 3.11 (iii)(d) for the reconstructed `F_mod`.
      `≅ F_mod^×` holds under `hEl`, `hDGC`, `hS`, `hj`.
    - `NumberField.lean`: `M^⊛_MOD(†D^⊚) ⊆ ∏_{V^non} K_v` (the same set for every `A`, by construction; not a proof
      of Prop 3.10 (i)); Prop 3.10 (ii)
      for it (transported from `LogLink/Global.lean`); Prop 3.7 (i) `F^⊛_mod ≌ F^⊛_MOD` over `†D^⊛`.
    - The `Input` question is answered in §1: no change.
    - **Not done:**
      - the reconstruction algorithms are not applied to an abstract `π₁` (transport of structure,
        as in WP-A1);
      - `F^⊩_mod`, `Prime ≅ V` and `F^⊛_MOD` are not yet read on an abstract `D^⊚` (the model versions
        exist: `FRlfGlobal.ofGlobalFrobenioid`, `FRlfGlobal.prime`, `TorsorFrob`);
      - the `V^arc` components of `M_MOD`;
      - the embedding of `M_MOD` into `∏ I^ℚ(P_v)`, which belongs to WP-A3/RAW.
- **WP-C2** (same dependencies as WP-C) *Global data (c), reconstruction on an abstract `D^⊚`.* The
  open part of WP-C: `M_mod`, `M_MOD` from an abstract `n,∘D^⊚` via `recFunctionField`
  (`Reconstruction/Thm19`), `F^⊩_mod` and `Prime ≅ V` and `F^⊛_MOD` read on an abstract `D^⊚`, and
  the actual coricity of `F_mod^×` (IUT I Ex 5.1 (v), III Thm 3.11 (iii)(d), Prop 3.10 (i)) for the
  reconstructed `F_mod`; also the `V^arc` components of `M_MOD`. 1–1.5 k. WP-RAW depends on WP-C2.
  - *Status (WP-C2, PR #53, branch `wp-c2-reconstructed-fmod`, 2026-12-23):* partly done; no new
    debts (hDGC +7, hEl +6 pass-through). Files `Iut/Multiradial/Global/{InnerH1,KummerMod,KummerMMOD}.lean`.
    - **Done.** The étale-like `M^⊛_mod(†D^⊚)` of IUT I Ex 5.1 (v), as Kummer classes of
      `F_mod^×` in `H¹(π₁(†D^⊛), Ẑ(1))` (`π₁(†D^⊛) = π₁(C_{F_mod})`), read on an abstract `D^⊚`
      (`MmodEt`, `MmodKum`, functors of `DCircCat D`). `N(π₁(C̲_K))` acts on `H¹` by the cohomological
      transport of the inner automorphisms of the pair `π₁(C_{F_mod}) ↷ Ẑ(1)`.
      **Transport invariance, by construction:** `kumFmod_map` (cf. IUT I Ex 5.1 (v), III Thm 3.11
      (iii)(d) at the level of `D^⊚`s) holds by construction of the transport (`HShell.map` leaves
      the datum unchanged; `HMod D` is the model's `H¹`), as `Mmod.proj_map`. Proved content:
      the Kummer reading is independent of the identification (`ContH1.conjSMul_eq`, inner
      automorphisms act trivially, makes `projH` well defined). Coricity for a `π₁(†D^⊛)`
      reconstructed from the abstract `D^⊚` is NOT proved (not done). `kumFmodEquiv : MmodKum A ≃ F_mod^×` and
      `aut_trivial` use the Phase I inputs of `exists_normCK_eq` (every automorphism of `π₁(C̲_K)`
      extends to an inner automorphism of `π₁(†D^⊛)`). The Kummer map is injective with no
      hypothesis (number field, inflation along a surjection). `Mmod.toKum` compares with WP-C's
      `Mmod`, naturally in `A`.
    - `M^⊛_MOD` with the **`V^arc` components** (`embArc` into `Karc D w = K_v`), `MMODk_map` (proved
      through the transport and `kumFmod_map`), and Prop 3.10 (ii) at all places (`nonInterference`).
    - **Not done.** The *subset* of Kummer classes is the model's (the image of `kummerZHat` of
      `F_mod ⊆ F̄`). Its group-theoretic characterisation ([AbsTopIII] Thm 1.9 (d), (e), i.e.
      `recFunctionField` applied to an abstract `π₁`) is not formalised. `recFunctionField` is
      built from a Galois model of the curve, not from a profinite group, so it cannot be applied to
      an abstract `D^⊚` as it is. Also not done: the field structure on `MmodKum A ∪ {0}`,
      `F^⊩_mod` and `Prime ≅ V` read on an abstract `D^⊚`, and `π₁(†D^⊛)` reconstructed from
      `π₁(†D^⊚)` (the model `piCmod` is used, with `dStar_reconstruct` as its characterisation).
    - **Main fixes made in this PR** (so that `.orchestra/validation.sh` passes): prose `constant`
      reworded (`audit_trust.sh` rejects the word), the duplicate `CatIsom` groupoid laws of
      `HodgeTheater/TempSlotModel.lean` removed (`audit_axioms.sh` manifest), and the six WP-H2
      Prop fields allowlisted as `def` (shell lint).
- **WP-C3** (after WP-C2; recorded by the review of PR #53) *Genuine coricity of the global data (c).*
  Reconstruct `π₁(†D^⊛)` and its `H¹(−, Ẑ(1))` from the *abstract* `D^⊚` (not from the model
  `piCmod`), so that the Kummer reading `kumFmod` and the coricity of IUT I, Ex 5.1 (v) / IUT III,
  Thm 3.11 (iii)(d) are theorems about the transport induced by an isomorphism of `D^⊚`s (today
  `kumFmod_map` holds by construction of `HShell.map`). Route: [AbsTopIII] Thm 1.9 / Cor 1.10 style
  group-theoretic reconstruction; Phase I inputs only from §3.1.
  - *Status (PR #59, branch `wp-c3-genuine-coricity`, 2026-12-23): partial.* Files
    `Global/AutStar.lean`, `Global/KummerOpen.lean`.
    **Done (proved):** `π₁(†D^⊛) := Aut(Π)`, the continuous automorphisms of `Π = π₁(C̲_K)`
    (`AutStar`, group theory only), with the congruence topology (`congrBasis`; Hausdorff for `Π`
    profinite; `N(π₁(C̲_K)) ≅ Aut(π₁(C̲_K))` is a homeomorphism, `continuous_autStarHom` with no
    hypothesis, so `H¹` is continuous cohomology of a profinite group); `Π` represents `π₁(†D^⊚)` with an identification
    `A ≌ B(Π)⁰`, as in IUT I §0 (l.1854–1863, "up to inner automorphism"). The automorphism
    `σ = sigmaOfIds eA eB a` of `Π` induced by `a : A ⟶ B` is computed from `a` and *arbitrary*
    identifications `eA`, `eB` by `orbitEquivRecon_profinite` ([Mzk2] Prop 3.2, proved). The
    transport on `H¹(Aut(Π), Ẑ(1))` is the map of cocycles induced by `(Aut(σ), σ·)`; it is the
    identity for every choice (`transportIds_eq`, `transport_eq`, from `ContH1.conjSMul_eq`). That
    `Aut(σ)` is conjugation by `σ ∈ Aut(Π)` holds **by definition** of `Aut` (`autCongr_self`),
    so the extension of automorphisms of `π₁(†D^⊚)` to inner automorphisms of `π₁(†D^⊛)` is by
    construction in this model of `π₁(†D^⊛)`, not an anabelian theorem. Kummer map
    `F_mod^× ↪ H¹(Aut(Π), Ẑ(1))` injective for any action through a continuous
    `pr : Aut(Π) → Gal(F̄/F_mod)` with open image (`kummerStar_injective`, via `kummerQ_injective_of_isOpen`: open image ⇒ finite
    fixed field ⇒ number field ⇒ Kummer-faithful). Transport invariance of the Kummer reading
    `kumFmodStar_transport` (at the level of `D^⊚`s; not the paper's coricity, see the caveats below), generic in `pr`, no
    named hypothesis. **Caveats (by construction, review of PR #59):** these hold with `σ_a`
    replaced by *any* element of `Aut(Π)` (content: `ContH1.conjSMul_eq`; `sigmaOfIds` enters no
    proof), and the coefficient leg `σ·` on the model `Ẑ(1)` is a choice fixing the `Ẑ^×`
    indeterminacy that the paper removes by cyclotomic rigidity (IUT I Ex 5.1 (v); [AbsTopIII]
    Thm 1.9). Coricity in the paper's sense also needs the cyclotome reconstruction: **not done**. Phase I instance `prStar` via
    `Aut(Π) ≅ N(π₁(C̲_K)) ⊆ π₁(C_{F_mod})` (`autStarEquiv`; surjectivity is
    `Theater.exists_normCK_eq`: `hEl`, `hDGC`, `hS` (derived), `hj`); `isOpen_range_prStar`;
    `resStar_kummerMod` compares with WP-C2's classes. Debts: pass-through only (hDGC +22, hEl +21),
    no new debt.
    **Not done:** (1) `Π` from the category `A` alone, without a given identification (e.g. as
    `Aut` of a fibre functor); (2) the full `π₁(C_{F_mod})`: `Aut(π₁(C̲_K)) ≅ N(π₁(C̲_K))` is only
    an open subgroup of it (needs `π₁(C_K)` from `π₁(C̲_K)`, then `piCmodAutEquiv`); (3) the
    direct limit over open subgroups of `π₁(†D^⊛)` (only `H¹` of the whole group); (4) the cyclotome `μ^Θ_Ẑ(π₁(†D^⊚))` ([AbsTopIII] Thm 1.9 (b)) — the coefficients are the model
    `Ẑ(1)` of `F̄`, with the action through `prStar` (model data via Phase I); (5) the
    group-theoretic characterisation of the *set* of Kummer classes ([AbsTopIII] Thm 1.9 (d), (e));
    `MmodStar` is the image of the model Kummer map. WP-C2's `kumFmod_map` remains
    by construction; this package adds the parallel reading `kumFmodStar` with a proved
    transport invariance.
- **WP-C4** (after WP-C3, PR #59) *Cyclotomic rigidity for the global data (c).* WP-C3 left two
  points that hold by construction: (a) its transport invariance holds for any `σ ∈ Aut(Π)` (the content
  is `ContH1.conjSMul_eq`), and (b) the coefficient leg `σ·` on the model `Ẑ(1)` is *chosen*. This fixes
  the `Ẑ^×` indeterminacy that IUT I Ex 5.1 (v) removes by the unique isomorphism of cyclotomes
  `μ^Θ_Ẑ(π₁(†D^⊚)) ≅ μ_Ẑ(†M^⊛)`. Task: derive the leg from cyclotomic rigidity and restate the
  transport with the derived leg.
  - *Status (PR #68, branch `wp-c4-cyclotome`, 2026-12-24): the uniqueness half of cyclotomic rigidity
    is proved, and the coefficient leg is derived from it, generically. The Phase I instance at
    `Aut(π₁(C̲_K))` waited for #59 and is done in WP-C5 (PR #79). No new debts, no named hypotheses.* File
    `Iut/Multiradial/Global/CycloRigid.lean` (imports only main). Setting: `K` of characteristic `0`,
    `Ω` an algebraic closure, `pr : Q → Gal(Ω/K)` continuous with **open image**, `Ẑ(1)` with `Q`
    acting through `pr`, `κ = kummerQ`, and `w : K^× → ℤ` with an element of valuation `1`
    (`O^▷ = {w ≥ 0}`; for a number field, `primeVal v` at any prime `v`).
    - **Proved (adaptation to `K^×` with one valuation of the paper's `Q_{>0} ∩ Ẑ^× = {1}` argument, IUT I Ex 5.1 (v)):**
      `eq_of_map_kummerQ_mem`. A continuous `Q`-equivariant automorphism `χ` of `Ẑ(1)` such that
      `χ_*κ(f) ∈ κ(O^▷)` for some `f` with `w(f) = 1` is the identity. Proof level by level:
      `χ|μ_n = (·)^{λ_n}` (`exists_proj_map_eq_zpow`), a fixed `n`-th root of `f^{λ_n}/g`
      (`exists_fixed_root`), the norm from the finite fixed field of `pr(Q)`
      (`exists_pow_eq_pow_of_fixed`), then level `nd`, and bijectivity with `w(g) ≥ 0`.
    - `rigidIso_unique`: for **any** topological `Q`-module `Λ` (a cyclotome) and any
      `S ⊆ H¹(Q, Λ)`, there is at most one equivariant `ψ : Λ ≅ Ẑ(1)` with `ψ_*(S) = κ(O^▷)`. This is
      the uniqueness of IUT I Ex 5.1 (v), stated for an arbitrary `Λ`.
    - **The derived leg.** `Leg τ` is the set of `τ`-semilinear automorphisms of `Ẑ(1)` (a subtype),
      `legMap` the induced map on `H¹` (by definition `ContH1.map` along `(τ⁻¹, ψ)`), and
      `IsKummerCompatible` the condition `legMap ψ (κ(O^▷)) = κ(O^▷)`. `legs_unique`
      (`legs_unique_numberField`) says there is at most one Kummer-compatible leg over any `τ`.
      `compatibleLegs_conj` says that over `conj γ` the compatible legs are exactly
      `{pr(γ)·}`. So WP-C3's leg is the only leg allowed by Kummer theory; it is no longer a choice.
    - `legMap_eq_of_isKummerCompatible`: every Kummer-compatible leg over an inner `τ` induces the
      identity on `H¹`. *Honest scope:* as in WP-C3, this invariance holds for every inner `τ`; its
      content is still `ContH1.conjSMul_eq` (inner automorphisms act trivially). What is new is that
      the coefficient leg is derived (unique by the rigidity theorem), not chosen.
      `legMap_smulLeg` holds by unfolding.
    - **Not done.** (i) **The cyclotome is not reconstructed group-theoretically from `π₁(C̲_K)`.**
      The coefficients are still the model `Ẑ(1)` with the action through `pr` (`prStar` at the
      Phase I instance: model data through `hEl`, `hS`, `hDGC`, `hj`). `μ^Θ_Ẑ(Π) = M_X` exists only in
      Galois models of curves (`Thm19/CycloIso.lean`, `CycloBridge.lean` `cycloIso Φ`); for the
      genuine `π₁(C̲_K)` it needs `Δ_X` and the cusps reconstructed from `Π`. (ii) The *existence* of
      the rigidity isomorphism for a group-theoretic `Λ` is [AbsTopIII] Thm 1.9 (b), (d). It is not
      assumed, because nothing consumes it yet, so there is no §3.1 row. (iii) The Kummer subset
      `κ(O^▷)` is the model's ([AbsTopIII] Thm 1.9 (d), (e) not formalised). (iv) The comparison of
      `cycloIso Φ` (the `M_X` route) with the Kummer-compatible leg is not done. (v) The Phase I
      instance (`Q = Aut(π₁(C̲_K))`, `pr = prStar`, `τ = conj σ_a`): done in WP-C5 (PR #79).
- **WP-C5** (after WP-C3, WP-C4) *The Phase I instance of WP-C4, and the limit form.* Connect WP-C3
  and WP-C4: the coefficient leg of WP-C3's transport is the unique Kummer-compatible leg at the
  Phase I instance; the `w(f) ≥ 1` variant of the rigidity theorem and the limit form with the
  Kummer classes of `F̄^×`, if feasible.
  - *Status (PR #79, branch `wp-c5`, 2026-12-25). No new debts, no named hypotheses (hDGC, hEl +14
    each, pass-through in the `*_phase1` instances).*
    - **Phase I instance** (new `Iut/Multiradial/Global/CycloRigidStar.lean`). `conjStar a = conj σ_a`
      and `legStar a = σ_a·` are definitions. They depend on `a` only through `σ_a = sigmaOf a`, i.e. a
      representative equivalence and the chosen identifications `chosenId`. `transport_eq_legMap`
      (WP-C3's transport is `legMap (legStar a)`) holds **by unfolding**. **Proved** (from WP-C4's
      rigidity theorem): `compatibleLegsStar` (at any prime `v` of `F_mod`, the legs over `conj σ_a`
      preserving `κ(O^▷_v)` are exactly `{σ_a·}`) and `compatibleLegsAllStar` (compatibility at all
      primes; `F_mod` has a prime, `nonempty_heightOneSpectrum`). Consequences:
      `transport_eq_legMap_of_compatible` (every compatible leg induces the transport) and
      `kumFmodStar_legMap` (`kumFmodStar_transport` with the derived leg). Phase I instances at
      `prStar`: `compatibleLegsStar_phase1`, `compatibleLegsAllStar_phase1`,
      `kumFmodStar_legMap_phase1` (model data through `hEl`, `hS`, `hDGC`, `hj`).
    - **Rigidity with `w(f) ≥ 1`** (`CycloRigid.lean`): `eq_of_map_kummerQ_mem_of_pos`. From
      `χ_*κ(f) = κ(g)`, `w(f) ≥ 1`, `w(g) ≥ 0`: `n ∣ λ_{nd} w(f) − w(g)` for all `n`, hence
      `w(f) ∣ w(g)` and `χ = (·)^{w(g)/w(f)}`, and bijectivity gives `χ = id`, `w(g) = w(f)`
      (`eq_one_of_proj_map_eq_zpow`; "`λ ∈ Q_{≥0} ∩ Ẑ^× = {1}`"). `eq_of_map_kummerQ_mem` is now
      its case `w(f) = 1`.
    - **Limit form, partially.** `resQ_kummerQ`, `eq_of_map_resQ_kummerQ`: the Kummer classes of
      `K^×` restricted to a subgroup `H` with `pr(H)` open (a specialisation).
      `eq_of_map_kummerQ_ext`: the Kummer classes of `L^×` for any field `L` of characteristic `0`
      with `H → Gal(Ω/L)` continuous with open image and `H` acting on `Ẑ(1)` through `ι : H → Q`.
      `χ` is read on `Ẑ(1)_L` through the canonical identification `zHatOneTransfer`
      (`Ẑ(1)_K = Ẑ(1)_L`, reindexing, by definition). **Not done:** the instance at
      `L = ` the fixed field of `pr(H)` for open `H ≤ Q`. It needs `pr|_H : H → Gal(Ω/L)` continuous
      with open image (`IntermediateField.fixingSubgroupEquiv` as a homeomorphism; not in Mathlib).
      So the paper's statement over the direct limit `lim→_H` is not one theorem here.
    - **Honest scope.** This is **not coricity in the paper's sense** (IUT I Ex 5.1 (v); IUT III
      Thm 3.11 (iii)(d)). The cyclotome is not reconstructed group-theoretically: the coefficients
      are the model `Ẑ(1)` with the action through `prStar`, and the Kummer subset `κ(O^▷_v)` is
      the model's. The transport invariance holds for every inner automorphism (content:
      `ContH1.conjSMul_eq`). What WP-C5 removes is only the *choice* of the coefficient leg, relative
      to the model Kummer classes.
- **WP-L** ∥ (after H2) *Log-links depending on the strip*: `logLink P` built from the Kummer data of `P`;
  `V^arc` via #15; Prop 1.2 (i)–(ix) re-proved for genuine `P` (most proofs transfer from
  `Multiradial/LogLink/Prop12.lean`). 1–1.5 k.
  - *Status (PR #54, branch `wp-l-loglinks`, based on WP-H2a / PR #52, 2026-12-23): first step done.
    No hypotheses, no new debts; CI green.*
    - **`logLink P` is built over the `D`-strip of `P`.** It depends on `P` only through its
      `D`-prime-strip plus the *chosen* identifications (`kummerIdNon`, `kummerIdArc`, `Classical.choice`);
      `†C_v`, `†κ_v` are used only through the existence of an isomorphism.
      At `v ∈ V^non`, `log(†F)_v` is `log(C_v)` (the model Frobenioid of
      `k∼^×`) rebuilt over the base `†D_v` of `†F_v` (`PrimeStrip/Rebase.lean`: `FrobCat.rebase`, the model
      Frobenioid of `Φ ∘ E`, `B ∘ E` for an equivalence `E : †D_v ≌ D_v`), along the base part of the Kummer
      identification `kummerIdNon : †F_v ≅ C_v`. At `v ∈ V^arc`, `log(†F)_v = (C_v, †D_v, κ_log)`
      (`LogLink/ArcFrob.lean`), `κ_log` reading `O^▷(C_v) ≅ O^▷_ℂ` in `A_{†D_v}` through
      the chosen `kummerIdArc : †D_v ≅ E_{Λ₀}` (not from `†κ_v`); `logArcIso` proves it is isomorphic to `F_v`.
    - **Prop 1.2 (i)**: `logLink_toD` (`log(†F)` and `†F` have the same `D`-prime-strip, by `rfl`: true by
      construction, the construction copies the `D`-strip of `P`; likewise `logFrobOf_D`, `logLink_arc_S`),
      `LogLinkHom.toD`, `logLinkKummerNon_D` (the Kummer iso of `log(†F)_v` lies over that of `†F_v`),
      `logIter_toD` (the whole vertical line has the `D`-prime-strip of `P`).
      **IUT III Def 1.1 (ii)**: `logLink_arc_kummerRead` (Kummer structure of `log(†F)_v`, `v ∈ V^arc`, up to
      `Gal(ℂ/ℝ)`). The `Gal(ℂ/ℝ)` ambiguity of `κ_log` comes from the *chosen* `T` (`kummerIdArc`); it is
      **not** the indeterminacy of IUT III Prop 1.2 (vii) (mono-analytic `k∼ ⊂ (†G_v)`,
      `{±1}`-poly-isomorphisms).
      **Kummer part of (vii)**: `logLink_prop12_vii_kummer`. (ii)–(vi), (viii), (ix) remain model-level: `P` is a dummy
      argument of `logLinkField`, `logLinkUnits`, `logLinkShell`; they are field-level statements in `k∼`,
      the model's field, not statements about `log(†F)` as constructed.
    - **#15 `AbsTopIIICor27` was not needed**: the field `A_{†D_v}` and its `Gal(ℂ/ℝ)`-indeterminacy are
      already proved (MR10, `Ell.EllField`, `Ell.ellEquiv_trans_eq`).
    - **Not done.**
      - The Kummer identifications are *chosen* (a constituent records only that `†F_v ≅ C_v` exists). That
        another choice gives `log(†F_v)` isomorphic over the identity of `†D_v` needs `KummerLift` for
        `log(C_v)` (Cor 5.3 (ii)); not proved.
      - The field `k∼` is not extracted from the monoid `O^▷(†C_v)` of the category `†C_v`; it is the model
        field read through the Kummer identification. So the field-level statements, `logIterSet` and
        `logColumnKv` still do not depend on `P`.
      - Functoriality of `logLink` in isomorphisms `P ≅ Q` (a lift over the given `D`-strip isomorphism)
        needs the same `KummerLift`; not done.
      - The archimedean log map on the universal covering of the units of `A_{†D_v}` is only available
        through readings `ψ` (`Complex.log ∘ kummerRead`).
      - Prop 1.2 (ii)–(ix) for `log(†F)` as constructed are still open (see above: model-level only).
      - `κ_log` at `V^arc` does not use `†κ_v`; it is built from the chosen `T`.
      - WP-H2b is not needed by this step.

### Stage 3
- **WP-B2** (after B1, H2) *Gaussian monoids and evaluation* (IUT II §2, Cor 3.5, 3.6, Prop 4.2, 4.4, Cor 4.5–4.8),
  including `Ψ_cns`. The values `q^{j²}` are *derived*, so `gaussGen` becomes a theorem. 2 k. **May need
  splitting** into evaluation points (§2) and the monoids (§3–4).
  - *Status (WP-B2a, evaluation points and Gaussian values, PR #65, 2026-12-23): first half done
    for MR14's tempered theta class of the Tate curve; not yet at the genuine `Π_v`.* No new debt.
    (`LevelsDominated` is no longer a debt since P-LevelsDominated #62: C1 is the binder `hC1` of
    MR14's system, proved by `levelsDominated_tate`; before #62 this PR passed it through, 55 → 59.)
    - `EtaleTheta/Env/Evaluation.lean` (generic, model theta setting): evaluation `η ↦ η ∘ s` along
      sections of the augmentation; cocycle and class level; cochains `κ ∘ aug` pulled back from `G` evaluate to `κ`;
      change of label by conjugation with a geometric element. *Formal* (unfolding), the skeleton of
      IUT II Cor. 2.5(ii), not a proof of it.
    - `EtaleTheta/ThetaEvalPoints.lean`: the evaluation points `s^a·i` (IUT II Cor. 2.4(ii)(c));
      `evalTate_psiN_ne_zero` (`ψ_m(u) ≠ 0` if `u^m ∉ q^ℤ`, from elliptic-curves'
      `ψ_m(P) = 0 ⟺ m•P = 0` and tate-curves-theta's `tatePointHom`), which lets MR14's
      `exists_thetaClassTemp_points` reach the evaluation points (they are torsion points of the
      level); **`exists_thetaClassTemp_evalPoints`**: for every `K`-point `u` of a level over
      the evaluation point labelled `a`, MR14's rational point `x` lies over `u` (residues of `x` =
      values at `u`, part of the statement) and MR14's class restricted to the decomposition group
      of `x` is the Kummer class of `s^{−a²}·Θ̈(i)` — IUT II Cor. 2.5(ii) + Rem. 2.5.1(i) for this class.
    - `ThetaLink/GaussEval.lean`: at a bad place of `D` (with `√−1 ∈ F`, odd residue
      characteristic), `thetaClassAtEvalPoints_badPlace` + `evalValue_eq_gaussGen`: the evaluated class at the label `j + 1`
      is the Kummer class of `(gaussGen D v j)^{−ℓ}·Θ̈(i)`; `isValueProfile_iff_evalFactor`. So the
      `ℓ`-th powers of `q_v^{j²}` are derived; `q_v^{j²}` itself only up to `μ_ℓ` (elementary root
      extraction; the `l`-th root class of `X̿_v` is not evaluated). `gaussGen` remains a `def`.
    - **Open (WP-B2a remainder / WP-B2b):** transport to the genuine `Π_v` and instantiation at
      `envD` (after #55, #61); group-theoretic reconstruction of the evaluation points from `Π_v`
      (IUT II Prop. 2.2(i), Cor. 2.4 via [SemiAnbd] Thm 6.8(iii)); the decomposition group of the
      point of `Ÿ` itself (here: an open subgroup, at a rational point of a finite level; vacuous
      over `K` if `K` lacks the root); the `l`-th root; Cor. 3.5/3.6 (Gaussian monoids).
  - *Status (WP-B2c, genuine evaluation sections and Gaussian values at `Π_v`, PR #88, branch `wp-b2c`,
    2026-12-25): partly done. No new named debt (pass-through only, debts.txt note).* Files:
    - **Generic** `EtaleTheta/TempPointSection.lean`: `galA_eq_one_of_inertia` (the inertia of a place
      over a rational point dies in `Π^tp`: it is trivial in `Π_U`, hence acts trivially on étale fibres,
      and tempered fibres are geometric points of finite étale covers), `tempPointSection : G_k →* Π^tp`
      at a base point `V ≤ A` (descent of tfg's `galA`), a continuous section of `augT` whose values
      are the Galois elements `galA σ`, `σ ∈ D_A`.
    - **Generic** `EtaleTheta/IotaGalois.lean`: the transports of `TemperedTransport.lean`,
      `GaloisDataTransport.lean` and the cover map send `galoisToTempered τ` to
      `galoisToTempered (φτφ⁻¹)`; hence `iota_galoisToTempered`.
    - `EtaleTheta/ThetaClassPull.lean`: `exists_thetaSys` now also contains MR14's point conjunct
      (same proof as `exists_thetaClassTemp_points`), with projections `thetaSys_points`,
      `thetaSys_transitions`: the **chosen** system (that of `thetaClassV`) satisfies [EtTh] Prop 1.4
      (iii) at Tate points.
    - **Generic** `EtaleTheta/ThetaClassPullEval.lean`: `classOfIotaP_galois` (MR14's `ClassAtPoint` at
      `φ(V)` transports to the pulled-back class on Galois elements of `D_V`); `thetaSys_evalPoints`
      (WP-B2a's theorem for the chosen system); `thetaClassPull_evalPoint`, `thetaClassFull_evalPoint`
      (there is a rational point `x` of the level with `LiesOverEval x`, i.e. over the evaluation
      point labelled `a`, kept as a conjunct; the pulled-back class at a base point over `x` is the
      Kummer class of `s^{−a²}·Θ̈(i)`); `thetaClassFull` on `ι⁻¹(Π^tp_Ÿ)` (no compatibility
      hypothesis), `thetaClassPull_eq_res`, `thetaYddCompat_iff_le`.
    - **At `D`** `MonoTheta/EvalSectionV.lean` (instances of the generic results above at the data of
      `D`): `evalSecAt` (the section of a `K_v`-rational point `x` of `X̲_v` at a base point `V' ≤ x.A`,
      assuming the coordinate `t` integral at `x`), `evalSecV` (moved to `Vv` along an input fibre
      isomorphism `η`; proved continuous and a section of `augTemp`, `augTemp_evalSecV`),
      `nonempty_fibreIso_V` (from `PivCountable`, `PivGalSurj`), `exists_evalSecV` (via the generic
      `moveSection`, `augT_moveSection`, `exists_section_of_ratPoint`); `thetaClassAtV`
      (theta class at any base point, hypothesis-free), `thetaYddCompatV_iff_le` (by definition),
      `thetaClassV_eq_res` and `thetaClassV_evalPoint` (both take `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`)
      explicitly; the latter has the form `∃ x, LiesOverEval x ∧ (φ(Vv) ≤ x.A → …)` with
      `φ(Vv) ≤ x.A` unproved, so it is weak: possibly vacuous beyond the point `x`),
      `thetaClassAtV_evalPoint` (Gaussian values at base points over `x`, `LiesOverEval x` kept as
      a conjunct, no flagged hypothesis).
    - **Not done.** (a) That a `K_v`-rational point of `X̲_v` lies over an evaluation point (needs the
      Tate coordinates of the generic ℓ-division point `Q_ℓ` of `X̲_v`); so `evalSecV` is a section for
      *any* rational point, not yet *the* evaluation section. (b) The base-point independence of the
      theta class (comparison of `thetaClassAtV` at `V'` and `Vv` along `η`); hence the value of
      `thetaClassV` along `evalSecV` is not computed. (c) WP-B2b's sections `s` and WP-H2e's `sec`
      remain inputs: membership of `evalSecV` in `Ker(χ_v, ε_v)` needs the naturality of tfg's graph
      character under change of base point, and `SectionFamily` is indexed by
      `G_v = Gal(Q̄_p/K_v)` while `evalSecV` has source `Gal(k̄/K_v)`, `k̄ ⊆ Ω_v` (no identification
      compatible with `piToG` and `augV` is formalised). (d) As in WP-B2a: only the open subgroup of
      the decomposition group fixing the levels, rational points of the level exist only if
      `u ∈ K_v`, the `l`-th root (`X̿_v`), and the input `i` (`i² = −1` in `K_v`).
  - *Status (WP-B2b, Gaussian monoids, PR #70, branch `wp-b2b-gauss-monoids`, 2026-12-24): partly done.
    No new debts and no new named hypotheses. Everything is finite-level, uses cocycles, and does not
    depend on PR #65 (nothing is imported from it).* Three files:
    - **Generic** (`EtaleTheta/Env/GaussMonoid.lean`). It works over the model theta setting with the
      theta monoid of WP-B1. Inputs: a label type `J` and sections `s_j` of the augmentation, which
      stand for the `D_{t,μ−}` of IUT II Cor 2.8. **The sections are inputs.**
      - Constructions: the value-profile `ξ = (η ∘ s_j)_j` and the Gaussian monoid
        `Ψ_ξ = Ψ^×_{⟨J⟩} · ξ^ℕ` (`gaussMonoid`, `mem_gaussMonoid_iff`).
      - Proved: restriction maps `Ψ_env` *onto* `Ψ_ξ` (`map_resProfile_thetaMonoid`). This is only a
        surjection, not the isomorphism of Cor 3.5 (ii).
      - Proved: `Ψ_{m·ξ}` does not depend on `ξ`, *given* that the value-profiles agree up to
        `m`-torsion. The torsion is a hypothesis; this is the shape of "`Ψ_{2l·ξ}` independent of
        `ξ`".
      - Proved: conjugating all sections by one geometric `h ∈ Π_Ÿ` leaves `Ψ_ξ` unchanged
        (`gaussMonoid_conjSecDD`, a cocycle computation).
      - Proved: restricting to a zero-labelled section recovers the unit part of `Ψ_env` up to
        torsion (`resAt_thetaMonoid`). The torsion of the zero-labelled value is a hypothesis.
      - *By construction:* `Ψ_cns_0 ≅ Ψ_cns_{⟨J⟩}` (`cnsDiagEquiv`, the diagonal map). The labelled
        copies are literally the same monoid here, so this is **not** Cor 3.5 (iii).
    - **Genuine `envD`** (`MonoTheta/GaussMonoid.lean`). `gaussMonoidV hv N x s` is the image of
      WP-B1's `Ψ_env(envD hv N x)` under restriction to `s`. So it uses the environment only through
      its datum (c), and `Π_v` only through WP-B0a's canonical setting.
      - Proved: `gaussMonoidV_eq` (it equals `Ψ^×_{⟨J⟩} · ξ^ℕ`, with `U` the unit Kummer cocycles of
        `O^×_{K_v}`), the instances `gaussMonoidV_conjSecDD`, `gaussMonoidV_pow_eq` and
        `resAt_thetaMonoidV` of the generic results, and the diagonal `Ψ_cns_{⟨J⟩}` of
        `constKummerV` (by construction).
      - **The theta class `x` (WP-B0b open) and the evaluation sections `s` are inputs.** So nothing
        here is about the étale theta function of `X̲_v` or its values `q^{j²}`.
    - **Mono-analytic, functorial in processions** (`MonoTheta/GaussSS.lean`). IUT II Prop 4.1 (ii),
      (iv) and Cor 4.5 (ii), (iv) in semi-simplified form:
      - `Ψ^ss_env(G) = unitsBar G × ℝ_{≥0}` and
        `Ψ^ss_gau(G) = diag(unitsBar G) × ℝ_{≥0}·(…, j²·log p_G, …)`. Here `unitsBar G = O^×_{k̄}(G)`
        is reconstructed from `G`, and `p_G = recPrime G` is group-theoretic.
      - The formal evaluation isomorphism `formalEval` is a **definition**, because the theta side
        is a formal symbol, as in the paper. It is the identity on units and respects the
        splittings by `rfl`. Proved: it is bijective and `Aut(G)`-equivariant (equivariance by
        `rfl`), and it satisfies the "vector of ratios `(…, j², …)`" (`gaussSS_ratio`).
      - Through WP-A1's contracted products, these are functors of `D^⊢`-prime-strips at `V^non`
        (`envSSFunctor`, `gaussSSFunctor`) with a natural `formalEvalNat`. Through WP-A3's
        `capsuleProd` they are functors of processions (`envSSProc`, `gaussSSProc`, natural
        `formalEvalProc`, bijective at every `P`, in particular at `coricProc D n`; `0 < ℓ*` is proved, `lstar_pos`, from `ℓ ≥ 5`). `1 < recPrime G_v` is proved (`one_lt_recPrime_Gv`).
      - They depend on a strip only through its `V^non` constituents, read through `P_v ≌ B(G_v)⁰`.
    - **Not done.**
      - The limit over `N` and `lim_J`, the `ℕ`-grading, `∞Ψ`, and genuine splittings up to torsion.
        With `μ = μ_N`, `ξ^N = 1`.
      - The symmetrizing isomorphisms of Cor 3.5 (i) (they need `Π_C ⊇ Π_X`).
      - The evaluation sections of `Π_v` and the values `q^{j²}` at `Π_v` (WP-B2a, WP-B0b).
      - `Ψ_cns(G)` itself (`≅ O^▷`) as a group-theoretic monoid; `R_{≥0}(G)` is *replaced* by `ℝ_{≥0}`.
      - `V^arc` (Prop 4.3, 4.4).
      - Cor 3.6 and Prop 4.2, 4.4, Cor 4.6–4.8: the Frobenioid-theoretic monoids, the `Ψ_cns(F) ≅ Ψ_cns(D)`
        Kummer isomorphisms of Cor 4.6 (iii) / 4.8, and the global realified Frobenioids of
        Cor 4.5 (v).
      - The label-`j` assembly over the capsules of a procession. `gaussSSProc` attaches `Ψ^ss_gau`
        to every strip; that assembly belongs to WP-T/WP-RAW.
- **WP-T** (after B2, C) *F^{⊩▶×μ}-strips of an HT* (Θ- and q-pilot, `FRlfBlackStrip`) and the
  *Θ×μ_LGP-link* as a full poly-iso. Frobenius- and étale-pictures (II Cor 4.10, 4.11). 1–1.5 k. Removes
  shells #12, #13.
  - *Status (WP-T, PR #74, branch `wp-t`, 2026-12-24): the link is built from `D`. No new debts and no
    new named hypotheses. The strips do not depend on a Hodge theater (see below).* Files
    `Iut/Multiradial/ThetaLink/{PilotStrip,Link}.lean`.
    - **Inputs used.** Both strips depend on `D` only, and only through `p_v`, `l`, `τ_v` (`tauUnit`:
      `q̲_v` at `V^bad`, `p_v` at `V^good`), the model `F^{⊩▶×μ}_mod` of MR20 (`FRlfBlackData.ofThetaData`)
      and its `ρ_v`. They do **not** depend on an `HT`. The passage `F^⊩ ↦ F^{⊩▶×μ}` (IUT II
      Def. 4.9 (vi)) on the `F^⊩`-prime-strip of an `HT` is not formalised. IUT II Cor. 4.10 (i)
      identifies `‡F^⊩_△` with `‡F^⊩_mod` only up to isomorphism. So `thetaLink D C` does not take
      theaters as arguments. In WP-Λ every horizontal arrow (the lattice of copies of the tautological
      HT) is this set.
    - **Genuine constructions, with proofs.**
      - The Gaussian `O^▶` is generic in `(p, N, τ, e)`: the submonoid of `∏_j \bar{ℚ}_p^×/μ_N` generated
        by `(τ^{e(j)})_j`. It is `≅ ℕ` when `‖τ‖ < 1` (`gaussBlackNat`). The componentwise Galois action
        is trivial on it when `τ` is fixed (`actBlack_gaussBlack`).
      - At `D` the generator is `(τ_v^{j²})_{1≤j≤l^⋇}` (`GaussBlackV`, `gaussGenV`).
      - The Θ-pilot constituent is `G_v ↷ O^▶_gau × O^{×μ}`. Proved: it is isomorphic to the model
        (`gaussCompIso`).
      - Rigidity: `Aut(ℕ) = 1` (`mulEquiv_mnat_apply`). Hence every isomorphism `A × U ≅ A' × U'` with
        `A, A' ≅ ℕ` sends generator to generator on `M/M^×` (`assocMap_prod_eq`). The unit portion of such
        an isomorphism is `unitPart`.
      - `thetaLink D C := Set.univ` is the full poly-isomorphism (data-free) from the Θ-pilot data
        `thetaPilotData D C` to the `q`-pilot data `qPilotData D`. Proved:
        - nonempty (`thetaLink_nonempty`, II Cor. 4.10 (iii));
        - the scale of every element is `C` (`scale_eq`);
        - every element maps the Θ-pilot to the `q`-pilot after its scale (`map_thetaPilot`, III
          Def. 3.8 (i) / Rem. 3.8.1);
        - label `j` is compatible iff `j = 1` (`label_gen_eq_iff`, `label_compat_iff`, II Rem. 4.10.3 (iii));
        - II Cor. 4.10 (iv) at `V^non`: the unit portions of the elements are *all* families of
          automorphisms of `G_v ↷ O^{×μ}` (`unitIso_surjective`); the `D`-links are the `G_v`-parts of
          these (`dLink_surjective_onto`).
    - **Modelling choice (not proved to agree with the paper).** Scaled isomorphisms
      `FRlfBlackData.SIso` add to MR20's isomorphisms a common scale `c ∈ ℝ_{>0}` by which the global part
      acts on all `Φ_v`. This is the `ℝ_{>0}`-action of II Cor. 4.10 (v) / [FrdI] Ex. 6.3. In MR20 the
      `Φ_v` are the fixed `phiAt v` of `C^⊩_mod`, and global isomorphisms do not act on them. That
      isomorphisms of global realified Frobenioids act on the `Φ_v` *only* through one scalar is not proved.
    - **By construction / definition (not proofs of the paper's statements).**
      - The Gaussian generator is *defined* by the formula `q̲_v^{j²}`. WP-B2a proves that these are the
        theta values only for MR14's Tate-curve class, up to `μ_ℓ`, on the `Cor312` side (`gaussGen`). That
        result is not connected to this definition in Lean.
      - The normalisation `C` of `C^⊩_gau` relative to `C^⊩_mod` is a parameter. So `scale_eq`
        (scale `= C`) reflects how `C` enters `thetaPilotData`; it is not a log-volume comparison
        (III Prop. 3.9, WP-K). The data for different `C` are isomorphic (`thetaPilotData_siso`).
      - `thetaLinkLGP := thetaLink`. `Ψ_{F_LGP}` (III Prop. 3.4 (ii)) is not constructed, and that its
        splitting monoid has the Gaussian generators up to torsion is not proved.
      - The identifications `F^{⊢×μ}_△ ≅ F^{⊢×μ}_gau` of II Cor. 4.10 (iv) are identities: both unit
        portions are `O^{×μ}_{\bar{ℚ}_p}`.
      - The constant core of the étale-picture (II Cor. 4.11 (i)) holds because all vertices carry the
        strips of `D`.
      - `arrow_perm_eq_add` and `not_swap_adjacent'` (II Cor. 4.10 (vi)) are combinatorics of the graph
        `ℤ`; they do not use the link.
      - `etale_core_full` and `etale_core_perm` (II Cor. 4.11 (i), (ii) for the `V^non`-cores) follow from
        `unitIso_surjective`.
    - **Not done.**
      - The strips of an `HT` (the passage `F^⊩ ↦ F^{⊩▶×μ}`, Def. 4.9 (vi)).
      - The Θ×μ-link of `Ψ_env` (theta monoids).
      - `V^arc`: Prop. 4.4; the arc constituent is the model one. (WP-ARC builds the archimedean
        `F^{⊢▶×μ}`-constituent from `D⊢_w`, `PrimeStrip/ArcBlack.lean`, with `blackArcOfModel` to the model;
        the pilot strips are unchanged, and Prop. 4.4 (Gaussian monoids at `V^arc`) is still not done.)
      - The diagonal `μ_{2l}` (here the quotient is by `μ_{2l}` in every label).
      - Whether every automorphism of `G_v` lifts to `O^{×μ}` (`dLink` is all of `Aut(G_v)`).
      - Cor. 4.10 (i), (ii) (the `F^⊩`-strips `F^⊩_△`, `F^⊩_env`, `F^⊩_gau` and the evaluation
        isomorphism) and Cor. 4.10 (v).
    - **Shells #12, #13** (`ThetaLink/PrimeStrip.lean`, `ThetaLink/Link.lean`): deleted in WP-Λ (PR #81),
      after moving their consumers `LogLink/Lattice.lean` (deleted) and `ThetaLink/Wall.lean`.
- **WP-RAW** (after A3, B2, C, C2) *Raw output complete.* `raw D : RawOutput (Input D) (Ind2 D)` with (a)–(c),
  `run`, `alg`, `reg`. **`Pending` is deleted** and `thm311_i` holds for the real output. 0.5–1 k.
  **← From here the real 3.11 (i) is stated over genuine objects.**
  - *Status (PR #78, branch `wp-raw`, 2026-12-25): done with the deviations below. No new debts and no named
    hypotheses. `Pending` is deleted.*
    - **`RawOutput` now takes an input-dependent (Ind2)-group** (`Spec.lean`): `A : G → Type` with a transport
      `amap : (P ⟶ Q) → A P →* A Q`, and `natural` reads `F.map f (a • x) = amap f a • F.map f x`.
      `MRRep R P` is the quotient by `y = σ • (a • x)` (`RawOutput.IndRel`). This is an equivalence relation by
      `natural` alone, so `amap` need not be functorial. A fixed group is the case `fun _ => A`. Reason:
      WP-A3 showed that the fixed `Ind2 D` (field-side `IsmV`) cannot act naturally (`LogShell/Packet.lean`).
      `raw D : RawOutput (Input D) LogShell.Ind2At`. `Ind2 D` is kept in `Input.lean` but is not used.
    - **Not stated: the last clause of IUT III Thm 3.11 (i)** (not disclosed before). The induced
      poly-isomorphisms `Prc(n,∘D⊢_T) ⥲ Prc(n',∘D⊢_T)` and `n,∘R^LGP ⥲ n',∘R^LGP` are "moreover compatible
      with the poly-isomorphisms `n,∘D⊢_0 ⥲ n',∘D⊢_0` induced by the bi-coricity poly-isomorphisms of
      Theorem 1.5 (iii) [cf. also [IUTchII], Corollaries 4.10 (iv); 4.11 (i)]". `thm311_i` (`Thm311iShape`)
      contains only functoriality and the étale-picture symmetries. WP-Λ (PR #81) builds the
      lattice, but `thm311_i` is unchanged and this clause remains open: it needs the bi-coricity
      poly-isomorphisms of Thm 1.5 (iii) (the vertical part and the `D⊢_△`/Kummer identifications), which
      are not constructed. **(Done in WP-Λ2, PR #85: second conjunct of `thm311_i` under `Phase1StripHyp`,
      for the `V^non`-parts of the `D⊢`-prime-strips; `Lattice/BiCoric.lean`.)**
    - **`Input.lean`**: the input side of `Main.lean` (`lstar`, `Input`, `coricProc`, `etalePicture`, `Ind2`) is
      moved verbatim, because the raw-output functors (`LogShell/*`, `GaussSS`) import it.
    - **Components** (`Multiradial/Raw.lean`). For each: what it depends on, and why `run` is natural.
      - (a) `shellsF` / `shellsRun`: `Set (∏_{j,t,v} 𝓘(P_{j,t,v}))`, with datum the whole log-shells. The
        (Ind2)-group `Ind2At P` acts by images. Equivariance is `capsuleShells_map_smul` (WP-A3). The datum is
        fixed by (Ind2) (`smul_shellsRun`), as in the paper (`Ism` preserves `𝓘`). It depends on `P` through the
        `D⊢`-constituents read through `P_{j,t,v} ≌ B(G_v)⁰` (WP-A1), and at `V^arc` through `TM^⊢` (WP-A2).
      - (a') `volF` / `volRun`: the log-volume function `(j, p, c, S) ↦ packetVol P j p c S` on WP-A3's tensor
        packets (`V^non`). It is transported by `(f_*μ)(c, S) = μ(c ∘ π_f, f⁻¹S)`. Naturality is the proved
        `packetVol_map`.
      - (b) `gaussF` / `gaussRun`: WP-B2b's `Ψ^ss_gau(P_{j,t,v})` at every component and every `v ∈ V^non`, with
        datum the generator `(1, (j² log p_v)_j)` (`gaussGen`). Naturality: the generator is `Aut(G_v)`-fixed
        (`gaussGen_fixed`), and a fixed datum reads the same through every identification (`shell_mk_fixed`,
        from `orbitEquivRecon_of_profinite`).
      - (c) `modF` / `modRun`: datum `Global.MMODk (DCircCat.ofThetaData D) ⊆ ∏_{v ∈ V} K_v`, **the same for
        every input** (naturality `rfl`, by construction).
    - `reg D P x := x.1`: the region of (a) in the coordinates of `P`. `possibleRegion_alg`: the possible region
      is everything (by construction).
    - `thm311_i : Thm311iShape (raw D) (alg D) (coricProc D) (etalePicture D)` (WP-Λ2, PR #85, adds the last
      clause as a second conjunct; `thm311_i_functorial` is this one), from
      `IsFunctorialAlg.of_section (run D)`. It is formal given `run`, as in the paper.
    - **Genuine vs. missing in (a)–(c)** (also in the docstrings of `raw`, `Raw.lean`, `Main.lean`):
      - Genuine: the log-shells at all places with the (Ind2)-action, and the packet log-volumes at `V^non`.
      - Missing in (a): the `ℚ`-spans `I^ℚ ⊇ 𝓘` as the datum, the action of `Ism` on the packets (WP-A3 "not
        done"), the archimedean packets, the procession-normalised (weighted) volume.
      - (b) is **not** `Ψ^⊥_LGP` (III Prop 3.5 (ii)(c)): no theta values (WP-B0b, WP-B2a: the theta class and
        the evaluation sections of the genuine `Π_v` are not constructed), no log-link, not inside the packets,
        all of `V^non` instead of `V^bad`. The étale-like `gaussMonoidV` was **not** wired in as a named input:
        it would need the class `x` and the sections `s`, and the raw output would then no longer be computed
        from `D` alone.
      - (c): the embedding into the packets of `P` is missing (this embedding is the only dependence on `P` in
        the paper, §1), as are the Frobenioids `F^⊛_MOD ≅ F^⊛_mod` and the per-`j` copies; the subset is the
        model's image of `F_mod^×` (WP-C2).
      - On (a'), (b), (c) the (Ind2)-action is the identity. This is a gap, not a claim of the paper.
- **WP-RAW2** (after RAW) *Close the gaps of the raw output* (I^ℚ and tensor packets as datum (a), weighted and
  procession-normalised log-volume, (b), (c) inside the packets, (Ind2) on the packets, `Ψ^⊥_LGP` if possible).
  - *Status (PR #84, branch `wp-raw2`, 2026-12-25): done for (1), (2) at `V^non`, (3) for (c); (4) only at the model
    level; (5) not possible yet. No new debts and no named hypotheses. `thm311_i` / `Thm311iShape` are unchanged
    (the shape is the same; the raw output it is about has more components).*
    - **(1) `I ⊆ I^ℚ` as datum (a)** (`LogShell/PacketIntegral.lean`, `Raw.integralF` / `integralRun`). The integral
      structure `I(P_j)_p` of IUT III Prop 3.2 (ii) is a region of WP-A3's tensor packet `TensorPacket P j p`
      (`packetIntegral`): the region whose reading through *every* identification `P_{j,t,v} ≌ B(G_v)⁰` is the
      `ℤ_p`-span `⊗_t ⊕_{v∣p} 𝓘_v` of elementary tensors of log-shell elements (`reading_packetIntegral`; uses that
      `Aut(G_v)` preserves `𝓘_v` through `kvAct`, WP-A3). Proved about the genuine object: it spans the packet over
      `ℚ` (`exists_pow_smul_mem_packetIntegral`, so `I^ℚ(P_j)_p` is the packet itself), it is natural
      (`TensorPacket.map_image_packetIntegral`), its projection to the summand `c` is the concrete `⊗_t 𝓘_{c t}`
      (`packetProj_image_modelLattice`), so its summand log-volume is `componentVol(⊗_t 𝓘_{c t})`
      (`packetVol_packetIntegral`). Depends on `P` only through the constituents `P_{j,t,v}`, `v ∣ p`, of the
      capsule `j` and the identifications with `B(G_v)⁰`. The log-shell factors `shellsF` (with the (Ind2)-action)
      are kept.
    - **(2) weighted volumes** (`summandWeight`, `Raw.packetNormVol`, `Raw.procNormVol`, `Raw.nvolF` / `nvolRun`).
      Weights `w(c) = ∏_t [(F_mod)_{c t} : ℚ_p]/[F_mod : ℚ]`: Remark 3.1.1 (ii)'s normalised weight, rewritten for
      the dimension-normalised `componentVol`; `∑_c w(c) = 1` is proved (`sum_summandWeight`, from
      `∑_{w∣p} [(F_mod)_w:ℚ_p] = [F_mod:ℚ]`). Procession-normalised = average over `j = 0..ℓ*` (Prop 3.9 (i)).
      Naturality proved (`procNormVol_map`). Volume of `I(P_j)_p` computed (`packetNormVol_packetIntegral`).
      Deviations: functions on all subsets (paper: nonempty compact opens); normalisation `μ^log(R_I) = 0` of WP-A3
      instead of Remark 3.9.1's adjustment. **Archimedean packets not done** (WP-ARC adds their integral
      structures, `Raw.arcIntegralF`; archimedean log-volumes are still not done).
    - **(3) (c) in the packets** (`Raw.modelModEmb`, `Raw.modPosF` / `modPosRun`): positions of `M^⊛_MOD(∘D^⊚)` in the
      factor `t` of `I^ℚ(P_j)_p` (`x ↦ 1⊗⋯⊗(x_v)_{v∣p}⊗⋯⊗1`, Prop 3.10 (ii)), **read through all
      identifications** (union: `Aut(G_v)` acts on `K_v` by `kvAct`, not by field automorphisms). Naturality with
      the relabelling of `t` is proved (`reindex_modelModEmb`); the independence of the identifications holds by
      construction. All labels `t ≤ j` are kept (isomorphisms of processions permute them). Finite places only.
      **(b) is not put into the packets**: `Ψ^ss_gau` has formal values only.
    - **(4) (Ind2) on the packets: not done.** Proved at the model level only: `modelAut_mem_modelLattice`,
      `componentVol_proj_modelAut` (a family of `ℚ_p`-linear automorphisms of the `K_v` preserving the `𝓘_v`
      preserves `⊗_t ⊕_v 𝓘_v` and every summand log-volume). Missing: transporting `IsmOn` (which acts on the
      group-theoretic `𝓘(G_v) ⊆ ℚ ⊗ O^{×μ}(G_v)`, `monoShell'`) to such families on the factors `K_v` (read through
      `Reconstruction`'s `unitsQ(G_v) ≅ K_v`); the two identifications are not compared in the library. The Lean
      (Ind2)-action on (a'), (a''), (a'''), (b), (c), (c') stays the identity (a gap, not a claim of the paper).
    - **(5) `Ψ^⊥_LGP`: not done.** The theta class `thetaClassV` of the genuine `Π_v` (WP-B0c, PR #73) is merged but exists only under `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`) and is not used; (b) stays
      the `Ψ^ss_gau` generator.

- **WP-RAW3** (after RAW2, B2c) *`Ism` on the packets; (b) as `Ψ^⊥_LGP` in the packets.*
  - *Status (PR #93, branch `wp-raw3`, 2026-12-26): (1) done; (2) only on the field side. No new debts and no
    named hypotheses. `thm311_i` / `Thm311iShape` unchanged (the raw output has one more component, (b')).*
    - **(1) `Ism` on the packets** (`LogShell/IsmField.lean`, `LogShell/PacketAut.lean`, `LogShell/IsmPacket.lean`).
      `unitsQToTilde G : unitsQ G → ℚ ⊗ O^{×μ}(G)` (canonical, natural in `G`; injective for `G ≅ Gal(Ω/k)` by local
      class field theory) lets `β ∈ Ism(G)` act on `unitsQ G`, hence on `k` through the same Kummer identification
      `monoLogEquiv` as `kummerAct` (`ismKummer`): it preserves `𝓘_k`, is `ℚ_p`-linear and equivariant
      (`ismKummer_conj`). At `G_v`: `factorIsm`. An element of `IsmOn(P_{j,t,v})` read through an identification
      `e` gives an element of `Ism(G_v)` (chosen, `readIsm`; its action on `𝓘(G_v)` is determined, `readIsmG_agree`);
      changing `e` by `σ` conjugates it (`readIsmG_frame`). The generic `Packet.autMap` (`PacketAut.lean`) turns a
      frame-compatible family of factor automorphisms into a map of the contracted product; `ismPacket β` is the
      one of `(t, v) ↦ factorIsm v (readIsm e_{t,v} β_{j,t,v})`. Proved for the genuine packets:
      `MulAction (Ind2At P) (TensorPacket P j p)`, `TensorPacket.map_ismPacket`, `smul_packetIntegral`
      (`Ism` fixes `I(P_j)_p`), `packetVol_smul` (the (Ind2)-invariance of the log-volumes, implicit in Thm 3.11 (i)(a), Prop. 3.9 (ii)), and in
      `Raw.lean` the (Ind2)-actions on (a'), (a''), (a'''), (c') with `Raw.smul_volRun`, `Raw.smul_nvolRun`,
      `Raw.smul_integralRun`; `raw_ind2_fixed` in `Main.lean`. Lean lesson: `rw` with lemmas about `factorIsm`
      times out (unification against the structurally identical `factorAct`); proofs are explicit `Eq.trans` chains.
    - **(2) (b') `Raw.splitPosF`** (`RawSplit.lean`): the positions, in the summand `w` of every factor `t` of the
      packets of the capsules `j ≥ 1` (tensored with `1`'s, IUT III Prop. 3.1 (ii)), of the field-side splitting
      monoid `Ψ⊥ = μ_{2l}·(q_w^{j²})_j^ℕ` (`LogLink.perpMonoid`, `ThetaLink.gaussGen`) at the bad places `w`, read
      through all identifications. **Deviations:** this is `Ψ⊥_FLGP` of `D` (generator from `D.qroot`), not the
      vertically coric `Ψ⊥_LGP` of Prop. 3.5 (i) (the Kummer theory of the étale-like theta monoids of `Π_v` needs
      WP-B2c, PR #88, not merged, and WP-B0c's class under `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`)); all labels `t ≤ j`
      instead of the label `j`; the multiplicative action on `∏_j I^ℚ(S_{j+1,j})` is not constructed (a
      poly-action, since `kvAct` is not multiplicative). (b) `Ψ^ss_gau` stays (WP-ii uses `Raw.gaussRun`).
    - **Not done:** the `ℤ/2`-copies at `V^arc` on the archimedean packets; archimedean log-volumes.
      *(Done in WP-RAW4, below.)*

- **WP-RAW4** (after RAW3, ARC2) *`ℤ/2`-copies on the archimedean packets; (Ind2) on (b), (c).* Scope: Only the `ℤ/2` of automorphisms of `C(P_{j,t,v})` acts, i.e. the angular inversion, which is complex conjugation; the paper's poly-automorphism of IUT III Prop 1.2 (vii) is the orbit under independent `{±1}` on the radial and the angular factor, so the radial-sign and `−1` copies of (Ind2) are not made to act (as in WP-A2's deviation note).
  - *Status (PR #114, branch `wp-raw4`, 2026-12-28): done, no new debts and no named hypotheses. `Thm311iShape`
    and `thm311_i` unchanged (the raw output has one more component, (c'_∞); `raw_ind2_fixed` has two more
    conjuncts).*
    - **Genuine archimedean packets** (`LogShell/ArcIsmPacket.lean`). `ArcPacket P j`: the functions
      `F : ArcFrames P j → ArcPkt D j` (`ArcFrames`: isomorphisms of topological monoids
      `C(P_{j,t,v}) ≃ O^▷_ℂ`) with `F ψ' = flips b (F ψ)` whenever `ψ'` reads the log-shells as `ψ` up to
      the flags `b` (`FlagRel`: identity or the automorphism of order 2). Any two identifications are related
      by a unique flag (`exists_flagRel`, `FlagRel.unique`, from WP-A2's `ArcLogShell.map_eq_or`), so reading
      through any `ψ` is a bijection (`ArcPacket.modelEquiv`). Transport `ArcPacket.map f j` (pull back the
      identifications along `f`'s `TM^⊢`-components, relabel by `π`), functorial (proved).
    - **The `ℤ/2`-copies** (IUT III Thm 3.11 (i) (Ind2), l.9024–9031: "copies of each of the automorphisms of
      order 2 [...] on each of the direct summands of the `j+1` factors"): the copy `β_{j,t,v}` conjugates the
      summand `(t, v)` (`ind2Flags`). Proved: `MulAction`, `ArcPacket.map_smul` (equivariance; `IsmFull.map`
      is the identity on the `ℤ/2`-factors, conjugation commutes with relabelling), `arcElem_smul` (the action
      on elementary tensors of log-shell points is the one induced by WP-A2's action on the log-shells,
      complex conjugation in every identification).
    - **Integral structures and log-volumes**: `arcIntegralAt` (closed unit ball read through any
      identification), `arcPacketVolAt`, `arcProcVolAt` (WP-ARC2's volumes of the readings, independent of
      the identification, `arcPacketVolAt_eq`). Proved: `ℤ/2` fixes them (`smul_arcIntegralAt`,
      `arcPacketVolAt_smul`, `arcProcVolAt_smul`; IUT III Prop 3.9 (i), (ii) at `∞`, invariance under (Ind2),
      not stated separately in the paper), naturality (`map_image_arcIntegralAt`, `arcProcVolAt_map`).
    - **Raw output**: `Raw.arcIntegralF`, `Raw.arcNvolF` are functors of the genuine packets (naturality proved
      instead of by construction); new component (c'_∞) `Raw.arcModPosF`, positions of `M^⊛_MOD` at `v_ℚ = ∞`
      (`arcModEmb`, coordinate `z/π`, all identifications and continuous embeddings `K_v → ℂ`).
      `raw_ind2_fixed` also states `Raw.smul_arcIntegralRun`, `Raw.smul_arcNvolRun`.
    - **(b), (c):** the (Ind2)-action on `gaussF` (IUT II's `Ψ^ss_gau`, not the paper's (b); `Ism(G_v)` acts on
      `O^{×μ}(G_v)`, not on its unit part `O^×_{k̄}(G_v)`) and `modF` (the abstract field, a datum of the coric
      `D^⊚`) is the identity. Reason: the paper's (b), (c) are regarded "as a subset of" the packets and (Ind2)
      acts on the summands of the packets; in `raw D` these subsets are (b') `splitPosF`, (c') `modPosF`
      (acted on by `Ism`, WP-RAW3) and (c'_∞) `arcModPosF` (acted on by `ℤ/2`, WP-RAW4).
    - **Scope of (Ind2) at `V^arc`:** Only the `ℤ/2` of automorphisms of `C(P_{j,t,v})` acts, i.e. the angular inversion, which is complex conjugation; the paper's poly-automorphism of IUT III Prop 1.2 (vii) is the orbit under independent `{±1}` on the radial and the angular factor, so the radial-sign and `−1` copies of (Ind2) are not made to act (as in WP-A2's deviation note).
    - **Not done:** the multiplicative action of `Ψ⊥_LGP` on `∏_j I^ℚ(S_{j+1,j})`; the naturality of `arcElem`
      (the transport of log-shells uses `Procession.Hom.isoAt`); the universal property of `ArcPkt` as a
      tensor product (as in WP-ARC).

### Stage 4
- **WP-Λ** (after H2, L, T) *The LGP-Gaussian log-theta-lattice* `ht`, `vert`, `horiz`; Thm 1.5 (i)–(v)
  (vertical, horizontal and bi-coricity). 1–1.5 k. Removes shells #2, #16, #17, #24.
  - *Status (PR #81, branch `wp-lambda`, 2026-12-25): the lattice is built from `D`; no new debts, no new
    named hypotheses.* Files `Iut/Multiradial/Lattice/{LogLinkHT,Lattice,LogLine}.lean`.
    - **Inputs used.** `ht D a := HT.ofThetaData D` (depends on `D` only; copies, as `coricProc`).
      `HTLogLink A B` (IUT III Prop 1.3 (i)): an isomorphism `Ξ` of the associated `D`-data (`†D_>` and
      `DHT.IsoClass`, the codomain of `HT.Iso.toD`) and classes `log(†F_□) ≅ ‡F_□` for `†F_>` and the
      constituents of `†F_T`, `†F_J`, lying over `Ξ` (defining condition, allowlisted `def`); `log` is
      WP-L's `logLink`, which depends on a strip only through its `D`-prime-strip and the chosen Kummer
      identifications. `†F_≻` is not in `HT`. `vert D a :=` the full log-link (`Set.univ`, data-free).
      `horiz D a := thetaLink D 1` (WP-T): **the pilot strips are built from `D` by formula, not from the
      vertices**, so `horiz` does not depend on `a`; normalisation `C = 1` is a choice. WP-L's
      `logIter`/`logIterLink` is a vertical line of `F`-prime-strips, not of Hodge theaters; it is not used
      as `vert` (the vertices are copies of one HT, so the arrows are the full log-links between copies).
      Its HT-level analogue is `Lattice/LogLine.lean`: `HT.log A` (the `F`-prime-strips replaced by their
      `logLink`, bridges kept since `logLink_toD` is `rfl`; hull classes followed by a chosen class
      `†F_v ≅ log(†F_v)`), `HT.logLinkCan A : HTLogLink A (HT.log A)` over the identity (no hypotheses),
      `HT.logIter`, `logIter_FJ` (WP-L's `logIter` of the strips, by construction), `logIter_toDHT`.
    - **Proved.** `HTLogLink.toD_bijective` (Prop 1.3 (i) "uniquely determines", (ii) "coincides"), from
      IUT I Cor 5.3 (ii) for genuine `F`-prime-strips with its Phase I inputs; `fullLogLink_toD_image`,
      `fullLogLink_nonempty`; Thm 1.5 (i): `vert_toD_bijective`, `vertCoric` (the vertical arrows induce
      the full poly-isomorphism of the associated `D-Θ^{±ell}NF`-HTs), `vert_nonempty`, under
      `Phase1StripHyp`.
    - **By construction / restatements (not proofs of the paper's statements).** `ht_toDHT` (`rfl`);
      `horizCoric` (Thm 1.5 (ii)) restates WP-T's `unitIso_surjective` at `V^non`; Thm 1.5 (iv) only as
      functoriality of WP-A1's `logShellFunctor` on the `D⊢`-strip `toVdash(†D_>)` of a vertex, for **all**
      `D⊢`-isomorphisms (`logShellEquiv`, `logShellEquiv_comp`); `not_commute` (Rem 1.4.1 (i)) is
      `log_theta_not_commute` on the model column `logColumnKv` (field level; the maps are not elements of
      `horiz`).
    - **`thm311_i` is unchanged**: its last clause (compatibility with the bi-coricity poly-isomorphisms
      of Thm 1.5 (iii)) remains open, since those are not constructed. **(Done in WP-Λ2, PR #85: the second conjunct of `thm311_i`
      and `Lattice/BiCoric.lean` construct them at the `V^non`-level.)**
    - **Not done.** Prop 1.3 (iii); Thm 1.5 (iii) vertical part (needs `Ψ_cns(D_≻)`, IUT II Cor 4.5 (iii),
      4.10 (i); the `V^non`-part of `D⊢_△` is done in WP-Λ2, PR #85, `Lattice/BiCoric.lean`; Prop 1.3 (iii) is
      restated there as `prop13_iii_viii`) and the Kummer isos `n,mF^{⊢×μ}_△ ≅ F^{⊢×μ}_△(n,mD⊢_△)`; (v); `V^arc` in (ii).
    - **Model layer.** Deleted: `Iut/LogLink/Lattice.lean` (shell #17), `Iut/ThetaLink/PrimeStrip.lean`,
      `Iut/ThetaLink/Link.lean` (shells #12/#13), `BiCoricKummer` (shell #24), `Thm15v`,
      `Thm311.thetaCompat`, the (a), (b), `cd_stable` fields of `Thm311iii`. Retargeted: the model
      statements of `Iut/LogLink/Thm311*.lean`, `GalKummer*.lean`, `Iut/WallEquiv` take model columns
      `ModelColumns D` (shell #16, unchanged) instead of a lattice; the Kummer-data structures no longer
      take a lattice (they used only its theaters, now `latticeTheaters D`, copies of P18's theater); `Lana91` quantifies over
      WP-T's `thetaLink D 1`. Shells #2 and #16 remain.
- **WP-Λ2** (after Λ) *Bi-coricity, Thm 1.5 (iii) vertical part; last clause of Thm 3.11 (i).*
  - *Status (PR #85, branch `wp-lambda2`, 2026-12-25): done at the level of the `V^non`-parts of the
    `D⊢`-prime-strips. No new named hypothesis. `Phase1StripHyp` 8 -> 10 (two new consumers).* File
    `Iut/Multiradial/Lattice/BiCoric.lean`; `Phase1StripHyp` moved from `Main.lean` to `Input.lean`.
    `Lattice/Lattice.lean` therefore no longer imports `Main.lean`, and `Main.lean` imports the lattice.
    - **Inputs used.** `horizVdash L` depends on an element `L` of a horizontal arrow only through its
      `G_v`-parts `dLink L`. `vertVdash h L` depends on an element of a vertical arrow only through the
      class `(HTLogLink.toD L).1 : †D_> ⥲ ‡D_>`, mono-analyticised (`isoClassToVdash`) and read on
      `D⊢_△` through `vdashTaut`. `vdashTaut` is the equivalence of the definition of `DComp.toVdash`
      (no choice); it uses the inputs at `v` of `h`. The paper uses `D_≻` and `Ψ_cns(D_≻)`; the Lean
      HT has no `D_≻`, so the identification `≻ ↦ >` is used. `n,mD⊢_△` is the tautological strip at
      every vertex (**by construction**, WP-T's strips are from `D`). `biCoric h a b` is the set of
      composites along lattice paths (`Step`, `Path`). `restrict0 f` is the component of `f` at the
      label `0` of the capsule `S^±_1 = {0}`.
    - **Proved.** `liftFmu` / `horiz_dLink_surjective` (IUT II Cor 4.10 (iv), last sentence, group
      level). WP-T had left this open. `horizVdash_surjective` (full poly-iso of `D⊢_△`, also using
      [Mzk2] Prop 3.2). `exists_path`, `biCoric_eq_univ` (Cor 4.11 (i)). `vertVdash_image` (from
      `vertCoric`). `restrict0_etalePicture` and `thm311_i` (Thm 3.11 (i) with its last clause, and the
      compatibility with `n,∘R^LGP` from `thm311_i_functorial`). `biCoricLogShell_eq`,
      `biCoricLogShell_trans` (Thm 1.5 (iv), `D⊢` row).
    - **Honest caveat.** Both sides of the last clause are full poly-isos, so its content is
      `biCoric_eq_univ`, i.e. the fullness of the horizontal arrows on `D⊢_△`. The vertical arrows
      enter only through the existence of paths.
    - **Not done.** The `F^{⊢×μ}`-level of Thm 1.5 (iii): `F⊢×μ_△(n,mD⊢_△)` as a functorial algorithm
      in `D⊢`, the Kummer isos `n,mF⊢×μ_△ ⥲ F⊢×μ_△(n,mD⊢_△)`, and "strictly smaller", which needs
      non-geometric automorphisms of `G_v` ([AbsTopIII] §I3). Also not done: `V^arc` (WP-ARC: horizontal
      part done, `Lattice/BiCoricArc.lean`), the
      `F^{⊢×μ}` row of (iv) (WP-T's `F^{⊢×μ}`-strips carry no `×μ`-Kummer structure), (v), and
      Prop 1.3 (iii).
- **WP-K** (after Λ, RAW) *Kummer isomorphisms* `kumRegion`, `kumSplit`, `kumMOD` (II Cor 4.6 (iii), 4.8;
  III Prop 3.5 (i), 3.10 (i)). **← From here (ii) and (iii) are stated.** 1.5–2 k.
  **Done in part (2026-12-25, PR #83, branch `wp-k`; files `Iut/Multiradial/Kummer/{Region,Split,Mod}.lean`).**
  All three are built for an arbitrary vertex `A : HT D` (resp. column `H : ℤ → HT D`), so they apply to
  WP-Λ's `ht D a`; the instantiation at the lattice (PR #81 has merged) is in `Kummer/Lattice.lean`.
  - `kumRegion H n m` (`Kummer/Region.lean`; IUT III Prop 3.5 (i), (ii)(a)): the Kummer isomorphism of
    log-shells is WP-A1's `kummerTaut'` (`𝓘(∘D⊢_v) → \bar{ℚ}_p`, injective onto `ι(𝓘_{K_v})`, Prop 1.2 (viii)).
    `frobRegion H m t v` is the union over `m′ ≥ 0` of the `m′`-th log-iterates (WP-L `logIterSet`) of the units
    `O^×_{K_v}` of the strip with label `t` of the vertex `m - m′` (the sets (1), (2) of Prop 3.5 (ii)(a) for one
    `|t|`). **Dependency:** `frobRegion` does not depend on `H` at all (`frobRegion_eq`, by construction: WP-L's
    field `k∼` is the model's). `kumRegion` = factorwise Kummer preimages, no condition at `V^arc`.
    **Proved:** `kummer_image_kumRegionV` (the Kummer isomorphism maps the étale-like region of a factor *onto*
    the Frobenius-like region; from `logIterSet_subset_logShell` and `range_kummerTaut'`), `kumRegionVEquiv`.
    **By construction:** `kumRegion_upperSemiCompatible` (the shape of (Ind3) in Thm 3.11 (ii)(a)): the possible
    images of the output region are everything because WP-RAW's datum (a) is the whole log-shell.
  - `kumSplit v` (`Kummer/Split.lean`; IUT II Cor 4.6 (i), (ii), unit portions mod `μ`): `kumUnits v :
    O^{×μ}_{\bar{ℚ}_p} ≃* O^{×μ}(G_v)` (inverse of WP-A1's `oxMuGalEquiv`, local class field theory) times the
    identity on the formal real factor (a definition). **Proved:** `kumUnits_smul` (`G_v`-equivariance, from
    `oxMuGalEquiv_conj`). **By construction:** `kumSplit_gen`, `gaussRun_coric` (the Frobenius-like generator goes
    to the generator whose formal evaluation is WP-RAW's datum (b)). **Not** the splitting monoid
    `Ψ^⊥_{F_LGP}` of Prop 3.5 (ii)(c), not Cor 4.6 (iii) on the full `Ψ_cns`: the HTs carry no Gaussian monoids,
    the evaluation sections at the genuine `Π_v` are open (WP-B2a). The theta class `thetaClassV` (PR #73)
    now exists, conditional on `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`), and is not used here; missing are the Gaussian
    monoids on the HTs (WP-H2) and the evaluation sections.
  - `kumMOD A` (`Kummer/Mod.lean`; IUT III Prop 3.10 (i), IUT II Cor 4.8 (ii)): `F_mod^× ≃ M^⊛_mod(A.Dcirc)`,
    the inverse of WP-C2's `kumFmodEquiv`, conditional on `hEl`, `hDGC` (+ `hS` derived, `hj` a condition on
    `D`). Depends on `A` only through `A.Dcirc`; the Frobenius-like side is the model's `F_mod^×`.
    **Proved, unconditional:** `kumModEt_surjective`, `MMODk_vertex` / `frobMOD_eq_modRun` (`M^⊛_MOD` of every
    vertex equals WP-RAW's datum (c)). **By construction:** `kumModEt_kumMOD`, `kumMOD_loc`; `kumMOD_MOD` follows
    from `frobMOD_eq_modRun` and `kumMOD_loc`, not from `MMODk_vertex`.
  - **Not done:** tensor products over `|t|` (packets), `I^ℚ`, volumes (Prop 3.9), `V^arc` (Prop 3.5 (ii)(b)),
    `Ψ^⊥` at `V^bad` (Prop 3.5 (ii)(c)), per-label copies of `M^⊛_MOD`, Frobenioids `F^⊛_mod`, `F⊩`-strips;
    the statement `thm311_ii`, which is **not stated**: `Kummer/Lattice.lean` has only the partial lemmas
    `thm311_ii_a_upperSemi`, `_a_kummer`, `_b_equivariant`, `_b_gen`, `_c_MOD`, which are not Thm 3.11 (ii).
    WP-ii (PR #87, `Kummer/Thm311ii.lean`) adds further pieces; WP-30 (PR #89) conjoins all of them
    as `Thm311ii` in `Thm311.lean`, which is still not Thm 3.11 (ii). No new named debt.
- **WP-ii** (after K) *Proof of (ii)*: (a) from `logIterSet_subset_logShell` generalised to packets
  (Prop 3.5 (ii)(a), (b)) and Prop 3.9 volumes; (b) Prop 3.5 (ii)(c) on genuine splitting monoids; (c)
  Prop 3.10. 1.5–2 k.
  - *Status (PR #87, branch `wp-ii`, 2026-12-25; stacked on WP-K #83 and WP-RAW2 #84, both merged into
    the branch): no new debts, no named hypotheses.* File `Iut/Multiradial/Kummer/Thm311ii.lean`.
    - **Proved, about the raw output at `Prc(n,∘D⊢_T)` and the column `m ↦ ht D (n, m)`:**
      (a) `thm311_ii_a_packet` (`kumPacket_frobLattice_subset`): IUT III Prop 3.5 (ii)(a) in tensor-packet
      form at `p ∈ V^non_ℚ`. The `ℤ_p`-span of the tensors `⊗_{t ≤ j} (x_{t,v})_{v ∣ p}`, where `ι(x_{t,v})` is
      in WP-K's `frobRegion` (units and all their log-iterates, sets (1), (2)), maps under the tensor product
      of the Kummer isomorphisms (`kumPacket`) into WP-RAW2's integral structure
      `I(Prc(n,∘D⊢_T)_j)_p = Raw.integralRun`. This holds for every `m`: it is the (Ind3) inclusion `⊆`.
      (a) `thm311_ii_a_vol` (`packetVol_mk_image`): Prop 3.9 (ii). For every input and every
      identification, `packetVol` of `[(e, S)]` is the concrete log-volume of `S`. Proved from WP-A3's
      `packetVol_eq` and the injectivity of `[(e, −)]`.
      (b) `thm311_ii_b_log` (`logLink_unitOfKv_eq_zero_iff`): the log-link of every `F`-prime-strip sends
      a unit of `O^×_{K_v}` to `0` **iff** the unit is a root of unity. This is the "roots of unity /
      addition by zero" clause of Prop 3.5 (ii)(c) on the unit portions (`μ_{2l}` at `V^bad`). The proof
      uses the kernel of `log` (`LogLink.exists_pow_eq_one_of_logU_eq_zero`).
      (c) `thm311_ii_c_nonInterference` (`modRun_inter_integral`): Prop 3.10 (ii), first display, for the
      datum (c). `M^⊛_MOD(∘D^⊚) ∩ ∏_{v ∈ V} Ψ_log` is the set of local images of the roots of unity
      (`LogLink.nonInterference`, Kronecker).
      (c) `thm311_ii_c_logKummer`: the unit components of such elements are sent to `0` by every log-link.
    - **By construction / restatements.** On each factor `K_v`, `kumPacket` is the identity. The factor
      *is* `𝓘^ℚ(G_v)` through `Reconstruction`'s Kummer identification built into WP-A3's packets. The
      Frobenius-like side is the model's: `frobRegion` does not depend on `H`, `m`, `t` (WP-K's
      `frobRegion_eq`). So the `m`-uniformity of (Ind3) is not tested by different regions.
      `thm311_ii_a_logVol` restates WP-L's `logLink_prop12_iii` (single-factor ingredient of Prop 3.9 (iv)).
      The Kummer identification of the packets (`kvAct`) is not compared with WP-A1's `kummerTaut'` (used by
      WP-K's `kumRegion`).
    - **Not done.** (a): `V^arc` (Prop 3.5 (ii)(b)); Prop 3.9 (iv) for packets with ≥ 2 labels beyond product regions (one label: WP-P39; product regions: WP-P39b); the Frobenius-like packets
      of a vertex as objects (only their model reading). (b): `Ψ^⊥_{F_LGP}`, `Ψ^⊥_LGP` and their Kummer
      isomorphism. These need theta values: WP-B0c is conditional, WP-B2a is not transported, and the
      lattice HTs have no Gaussian monoids. (c): the Frobenioids `F^⊛_MOD`, `F^⊛_mod`, `F^{⊛ℝ}`, the
      `F⊩`-strips, the per-label copies, and the non-compatibility of `M^⊛_mod` (Rem 3.10.1 (i)). That
      last one is a non-existence statement and is not formalised. No single `thm311_ii` conjunction is
      stated: WP-K found that such conjunctions over `ht D a` time out, so the parts are separate lemmas.
- **WP-MOD** (after RAW2, ii) *The Frobenioids of datum (c)* (IUT III Ex 3.6, Prop 3.7 (i), (ii), Prop 3.9
  (iii), Thm 3.11 (i)(c), (ii)(c)).
  - *Status (PR #95, branch `wp-mod`, 2026-12-26): no new debts, no named hypotheses.* Files
    `Iut/Multiradial/ModFrob/{Basic,Data,Lattice,Haar,Rlf,LogVol}.lean`; scope in the §3.2 row
    "Frobenioids of datum (c)". **Deviation from Prop 3.7 (ii):** `F^⊛_mod` is the Ex 3.6 (ii)
    category on the completions `K_v` (with `O_{K_v}`), not the one built from `Ψ_log(^{A,α}F_v)`
    with `J_v ⊆ I^ℚ(^{A,α}F_v)`. Inputs: the categories depend only on the subgroup `MD D P ⊆ ∏_v K_v^×` (read from the
    datum `Raw.modRun D P`) and the norms of the `K_v`; `F^⊛_MOD` uses only `M` and the
    `K_v^×/O^×_{K_v}` (Rem 3.6.1, 3.10.1 (i)), `F^⊛_mod` also the local modules `J_v ⊆ K_v`.
- **WP-iii** ∥ (after K, B1) *Proof of (iii)* (a)–(d): Thm 1.5 (iii), (iv); Thm 2.2 (multiradiality of theta
  monoids) and Cor 2.3. 1.5–2.5 k. **May need splitting** (Thm 2.2 alone is MR28-sized).
  - *Status (PR #86, branch `wp-iii`, 2026-12-25): done in part. Proved only at the `V^non`-level of
    the `F^{⊢×μ}`-prime-strips, plus the `F_mod`-insulation of (d). Thm 2.2 for the theta monoids is
    not done.* Builds on WP-K (PR #83) and WP-Λ2 (PR #85), both merged into the branch. File
    `Iut/Multiradial/Kummer/ThetaLink.lean`. No new named hypothesis and no change to any debt count.
    - **Inputs used.** `fmuAlg G = (G ↷ O^{×μ}(G))` uses only the profinite group `G` (WP-A1's
      `OxMuG`), and `fmuMap ψ = (ψ, oxMuMap ψ)` is its functoriality. It is the algorithm
      `F⊢×μ_△(−)` applied to the **group** `G_v`, not to the category `D⊢_v = B(G_v)⁰`. The category
      enters through `fmuInduced c`, which depends on an isomorphism `c` of `D⊢_△` only: it is the
      set of `fmuMap σ` over all representatives `σ` of `c` ([Mzk2] Prop 3.2). `fmuTri D v` is the
      same for every vertex. This holds **by construction**, since `n,mD⊢_△` is tautological
      (WP-Λ2). The Kummer isomorphism `kumTri v = (id, kumUnits v) : n,mF⊢×μ_△ ⥲ F⊢×μ_△(n,mD⊢_△)`
      depends on `v` only. Its Frobenius-like side is WP-T's `fmuModel D v`, the same for every
      vertex (**by construction**), so the `F⋊±_l`-symmetry is not used. `kumConj L` depends on an
      element `L` of a horizontal arrow only through `unitIso L`.
    - **Proved.**
      - `fmuInduced_nonempty`.
      - `fmuInduced_not_full` (Thm 1.5 (iii): "the poly-isomorphisms of `F⊢×μ`-prime-strips of the
        second line of the display are not full", IUT II Rem 1.8.1). `(id, u ↦ u⁻¹)` is induced by
        no `D⊢`-isomorphism. The proof uses that `O^{×μ}(G_v)` is nontrivial: `1 + p` is a
        non-torsion unit, transported by `kumUnitsGen`.
      - `kumConj_image` (Thm 3.11 (iii)(a)). Relative to `kumTri`, the horizontal arrows induce
        exactly the full poly-isomorphism of `F⊢×μ_△(D⊢_△)`. **Both sides are full**: the content
        is WP-T's `unitIso_surjective` plus the equivariance of `kumTri` (local class field
        theory).
      - `kumConj_dLink` and `fmuInduced_subset_kumConj` (Thm 1.5 (iii): the Kummer isomorphisms
        "are compatible with the poly-isomorphisms of (ii)"). Every member of `fmuInduced c` is the
        Kummer transport of the unit portion of an element of the horizontal arrow lying over `c`.
      - `unitIsoQ_surjective`, `kumConjQ_surjective` (Thm 2.2 (i): the second arrow
        `Aut_{F⊩▶×μ} ↠ Aut_{F⊢×μ}` is surjective and compatible with the Kummer isomorphisms of
        Thm 1.5 (iii)). Proved for WP-T's `q`-pilot strip `qPilotData D`, not for the paper's
        `F⊩▶×μ_env`. The first arrow `Aut_{F⊩} → Aut_{F⊩▶×μ}` is not done.
      - `fmod_unit_insulated` ((d), insulation of Rem 2.3.2, from WP-C2's `nonInterference`,
        Prop 3.10 (ii)). An everywhere-integral Kummer class of `M^⊛_mod(†D^⊚)` has trivial image
        in `O^{×μ}` under every homomorphism `F_mod^× → O^×_{\bar{ℚ}_p}`, so every automorphism of
        the unit portion fixes it. The homomorphism is arbitrary, not the embedding at `v`.
    - **By definition** (not proofs of the paper): `torsion_mk_eq_one` and
      `oxMu_aut_fixes_torsion`. They say `μ(G_v) → O^{×μ}(G_v)` is zero, which is the formal shape
      of the zero-map clauses of Thm 2.2 (ii) for the monoid of constants `O^×(G_v)` only.
    - **Not done.**
      - Thm 2.2 for the genuine theta monoids (`envDTheta`, `thetaMonoidTheta` of WP-B0c are
        neither used nor asserted about). Three things are missing: (1) the Frobenius-like theta
        monoids and Kummer isomorphisms of IUT II Prop 3.3, 3.4 and IUT III Prop 2.1 (ii), (iii);
        (2) the limit over `N`, `∞Ψ^μ_env` and `∞Ψ^⊥_env`; (3) cyclotomic rigidity, which is the
        debt `EtThCor219Cyc`.
      - Hence (iii)(b) (`F⊩_env`, Prop 2.1 (vi)) and (iii)(c) (`n,∘R` of Cor 2.3 (ii), evaluation
        maps) are not done.
      - Most of (iii)(d) is not done: `∞κ`-coric structures, `π₁^{κ-sol}`, and the cyclotome
        reconstruction of IUT I Ex 5.1 (v). **WP-KAPPA (PR #94)** constructs the `∞κ`-coric
        structures of `D` and proves the field-level claims and the cyclotomic rigidity (§3.2 row);
        **WP-KAPPA2 (PR #100)** adds `π₁^{κ-sol}` on the field side and the field-side Kummer
        compatibility of the localization; the group-theoretic reconstruction remains.
      - Also not done: `×μ`-Kummer structures, `V^arc`, "strictly smaller" in Thm 1.5 (iii)
        (non-geometric automorphisms, [AbsTopIII] §I3), and the `F^{⊢×μ}` row of Thm 1.5 (iv).
  - *Status WP-iii2 (PR #90, branch `wp-iii2`, 2026-12-25): follow-up, done in part.* New file
    `Iut/Multiradial/Kummer/ThetaLink2.lean`. No new named hypothesis. The hypothesis `ThetaYddCompatV` (proved, WP-YDD) is
    passed through: `thetaClassV` needs it to exist. Counts are in debts.txt.
    - **Inputs.** `transV` (transition `μ_n ↠ μ_m` on `H¹(Π^tp_Ÿ̲, −)`). `gkvEquiv D v = galK`:
      `G_{K_v} ≃ₜ* G_v`, conjugation by a *chosen* extension `k̄ ≃ \bar{ℚ}_p` of `ι`. `fmuEnv D v =
      fmuAlg (G_{K_v})`: the group `envD` is built over, **not** reconstructed from the abstract
      environment. `natEnv = fmuMap gkvEquiv⁻¹` (**by construction**). `envConj L` depends on `L` only
      through `unitIso L`.
    - **Proved.**
      - `transP_thetaClassPull` / `transV_thetaClassV`: the genuine theta classes are compatible in
        `N`, so they define `∞θ_env ∈ lim_N H¹`. Source: MR14's `thetaClassCompatible_tate` for the
        chosen system, plus the naturality of the pull-back along `ι`.
      - `map_transition_thetaMonoidTheta`: the theta monoids of `envDTheta` form a projective system.
        This discharges WP-B1's compatibility hypothesis.
      - `envConj_image`: Thm 3.11 (iii)(b) at the `V^non`-level of the `F^{⊢×μ}`-constituents.
        **Both sides are full**: `horiz D a = Set.univ` by definition, `fmuEnv` is the same object at
        every vertex by construction (the paper's `F⊢×μ_env(n) ⥲ F⊢×μ_env(n+1)` is modelled by
        automorphisms). It is `kumConj_image` transported along the by-construction `natEnv`
        (`envConj_eq`) and adds no content beyond (a).
      - `thm311_iii_partial`: (a) + (b) + the two `V^bad` projective-system ingredients (not
        (iii)(c), not (d); IUT II Prop 3.1 (i), Thm 2.2). It is **not** Thm 3.11 (iii).
    - **Not done.**
      - `lim_N` monoid `∞Ψ_env`, `∞Ψ^μ`, `∞Ψ^⊥`. At finite `N`, `×μ` is trivial, so the (av)–(dv)
        clauses of Thm 2.2 (ii) are empty there.
      - The (dv) splittings: the evaluation sections at `V^bad` are inputs (WP-B2a).
      - The Frobenius-like theta monoids `Ψ_{F_env}` and their Kummer isomorphisms (IUT II Prop 3.3,
        3.4; III Prop 2.1 (ii), (iii)).
      - `F⊩_env`.
      - `gkvEquiv ∘ augV = piToG` (that `natEnv` is induced by the identity of `Π_v`).
      - (iii)(c): only the theta data at `V^bad`. Cyclotomic rigidity is still the debt `EtThCor219Cyc`.
        Evaluation maps, Gaussian monoids at the genuine class, and Cor 2.3 (iv) are missing.
      - (iii)(d): beyond `fmod_unit_insulated`, the `∞κ`-coric structures and IUT II Cor 4.7 (iii).
      - `V^arc`.
  - *Status WP-iii3 (PR #97, branch `wp-iii3`, 2026-12-26): follow-up of WP-iii2, done in part.*
    Started stacked on #90 (merged `origin/wp-iii2`); #90 has since been merged into main, and the
    branch merges `origin/main` (#90, #94, #95, #96, #98). New files
    `EtaleTheta/Env/LimN.lean` (generic), `Multiradial/MonoTheta/KummerLim.lean` (generic),
    `Multiradial/MonoTheta/AugPiToG.lean`, `Multiradial/Kummer/ThetaLink3.lean`. No new named
    debt; one new explicit hypothesis `ThetaGeomNontriv`. Every `lim_N` object at `V^bad` takes
    `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`) as an explicit hypothesis, because `thetaClassV` needs it.
    Counts are in debts.txt.
    - **Inputs.** `infPsiLim hv h` is the limit over `N : ℕ+` of the class monoids of WP-B1's
      `thetaMonoidTheta` (cocycles modulo coboundaries, `Cls`), at the level `J = Π_v`. Since `μ_N`
      has exponent `N`, it is a group, so it is only the ambient object. `kumV` is the Kummer map
      `K_v^× → ∏_N Cls_N`; it uses chosen roots, and its classes do not depend on the choice.
      `infUnitKum` (`M^×_TM`) is the image of `O^×_{K_v}` under it. `infTheta` (`∞θ_env`,
      `θ^ℕ`-part) is the family of the theta classes. `infPsiEnv hv h` (`∞Ψ_env`) is
      `M^×_TM · ∞θ^ℕ` (IUT II Prop 3.1 (i), iut2 l.5150ff), the submonoid generated by `infUnitKum`
      and `infTheta` (generic `envOf`). It depends on `D` only through `Π_v` with its canonical
      Galois presentation, `K_v ⊆ Ω` and the genuine theta classes. `infPsiTors`, `infPsiUnits`,
      `infPsiXmu`, `infPsiPerp` are the torsion subgroup, the units, `×μ` and `⊥` (generic
      `torsionOf`, `unitsOf`, `xmuOf`, `perpOf`).
      `envDTempRed` is the induced mod `m` environment, formed in the model by reducing the cocycle.
    - **Proved.**
      - `infPsiEnv_le_infPsiLim`: `∞Ψ_env ⊆ lim_N Ψ_env`. Content: WP-iii2's `transV_thetaClassV`
        (`∞θ_env` is compatible in `N`) and root-independence, multiplicativity and compatibility in
        `N` of the Kummer cocycles.
      - `kumV_mem_infPsiUnits`, `kumV_mem_infPsiTors`: the Kummer classes of `O^×_{K_v}` are units of
        `∞Ψ_env`, and those of `μ(K_v)` lie in `∞Ψ^μ_env`.
      - `infTheta_mem_infPsiUnits_iff` (generic `theta_mem_unitsOf_envOf_iff`): `∞θ_env` is a unit
        iff some positive power of it lies in `M^×_TM`.
      - Under the explicit hypothesis `ThetaGeomNontriv` (for each `k > 0`, some level `N` and some
        `g ∈ Π_Ÿ̲` with `augV g = 1` and `θ_N(g)^k ≠ 1`): `infTheta_notMem_infPsiUnits` (`θ` is not a
        unit), `infPsiUnits_eq` (`∞Ψ^× = M^×_TM`: the unit Kummer classes exhaust the units),
        `infPsiTors_eq` (`∞Ψ^μ = (M^×_TM)^μ`). So `∞Ψ^{×μ}` is the paper's `M^×_TM/μ`. The proof:
        unit Kummer classes vanish at geometric elements (`geomEval_kumHom`). `ThetaGeomNontriv` is
        expected from [EtTh] Prop 1.4 (i) (simple zeroes of `Θ̈` at the cusps; proved for MR14's
        class on cusp inertia, `exists_thetaClassTemp_cusps`). Not a debt: it has no consumer
        that reaches `Main`. WP-TGN (below) showed
        it could not be transported with the definitions of that time; WP-F2 (below) proves it
        from `ThetaYddCompatV` and the debts `PivCountable`, `PivGalSurj`.
      - `torsionOf_le_unitsOf`: `∞Ψ^μ ⊆ ∞Ψ^×` (generic).
      - `envTrans` ((cv)): the morphisms `M^Θ_n → M^Θ_m` of [EtTh] Def 2.13 (ii) at the genuine theta
        classes, as isomorphisms from the model-level induced environment. Content:
        `modelEnv_eq_of_cohomologous` and `transV_thetaClassV`.
      - `gkvEquiv_augV` / `galK_augV`: `gkvEquiv ∘ augV = piToG` on `Π_v`, with no hypothesis. Hence
        `natEnv_G_piToG`: WP-iii2's `natEnv` is induced by the identity of `Π_v`. (Lean: the first
        version of `MonoTheta/AugPiToG.lean` needed more than 11 GB of memory and killed the CI
        runner; the proof now goes through definitional lemmas for abstract groups, < 1 GB.)
    - **By definition / formal.**
      - `∞Ψ⊥ ⊇ ∞Ψ^μ` holds by the definition of `⊥`.
      - The composite `∞Ψ^μ → ∞Ψ^× ↠ ∞Ψ^{×μ}` is trivial by the definition of `×μ`.
      - `thm22_ii_V`, the last clause of Thm 2.2 (ii), is formal: for every `φ : ∞Ψ^{×μ} → O^{×μ}(G_v)`
        and every automorphism `α` of `F⊢×μ_△(D⊢_△)_v`, `α ∘ φ ∘ (∞Ψ^μ → ∞Ψ^{×μ}) = φ ∘ (…)`. As in
        the paper's one-line proof, its content is that torsion dies in `×μ`.
    - **Not done.**
      - **Frobenius-like row and vertical Kummer isomorphisms** (IUT II Prop 3.3, 3.4; III Prop 2.1
        (ii), (iii)). The tempered Frobenioid of the genuine Hodge theater at `V^bad` (`tempFrobVF`)
        has no theta function, and `FrobThetaData` has no instance. So `Ψ_{F_env}(†HT^Θ)` cannot be
        built from the Hodge theater. The only Frobenius-like theta data are MR14's level units
        `η_j`, and `thetaClassV` is by definition their Kummer class pulled back along `ι` (`EtaleTheta/ThetaClassFrob.lean`: `thetaFrob`, `kumFrob`, `kumFrob_thetaFrob` by `rfl`). Their
        constant part is not compared with `unitKummerV`; that would need `augT ∘ ι`, in PR #92.
      - The Kummer poly-isomorphism `∞Ψ^{×μ} ≅ Ψ^ss_cns^{×μ}`.
      - (bv): `Πμ ⊗ Q/Z ≅ ∞Ψ^μ` needs the direct limit over `J`, which is not formed.
      - `ThetaGeomNontriv` (see above) and injectivity of `kumV`.
      - (dv): the evaluation sections at `V^bad` are inputs.
      - `ℚ_{≥0}`-exponents of `∞θ`, `F⊩_env`, (iii)(c) and (d).
  - *Status WP-TGN (PR #103, branch `wp-tgn`, 2026-12-26): follow-up of WP-iii3. `ThetaGeomNontriv`
    is NOT proved: with the current definitions it cannot be derived (genuine obstruction).* The
    branch merges `origin/wp-iii3`, because #97 was not yet in `main`. New file
    `Multiradial/Kummer/ThetaLink3Nontriv.lean`. No new named hypothesis, no existing statement
    changed.
    - **(O1), proved in Lean.** `thetaClassV` is the pull-back of the theta system `thetaSysEta`,
      which is `Classical.choose` of `CoordChange.exists_thetaSys`. That specification is also met
      with `η := 1`, using the same levels and the same C1: `exists_thetaSys_trivial` restates
      `exists_thetaSys` word for word and adds that every class `thetaClassTemp η (hC1 V hV) n` is
      `1`. The generic inputs are `thetaTransitions_one` and `classAt_one`. Moreover
      `thetaClassV_eq_one_of_thetaSysEta_eq_one` and `not_thetaGeomNontriv_of_thetaSysEta_eq_one`
      show that for the trivial choice `thetaClassV = 1` and `ThetaGeomNontriv` is false. So the
      definitions do not determine `ThetaGeomNontriv`, and no transport along `ι` can prove it.
      (That last step is a remark about the definitions; Lean cannot say which witness `choose`
      picks.) Fix (F1), not done because it changes an existing statement: add MR14's `ClassAtCusp`
      clause (from `exists_thetaClassTemp_cusps`, same proof) to the specification of
      `exists_thetaSys`.
    - **(O2), explained in the docstring.** `ClassAtCusp` is about base points `V ≤ W` with `W` a
      cusp place, since tfg's `inertiaToTempered` needs `V ≤ W`. The base point `Vv D v` of the
      genuine `Π_v` is tfg's `(exists_comap_eq O).choose`, an unspecified valuation over `O`. tfg
      has no base-point change for tempered groups, and no density of `Π^tp` in `Π̂`. Fixes (F2),
      each a separate work package: (a) paths between the fibre functors at different base points,
      with naturality of `classAt`; (b) a base point chosen under a cusp place (changes
      `Genuine.tempV`, hence `Π_v`); (c) density of `Π^tp` in `Π̂` plus an étale computation of
      `κ_n(η_j)` on geometric elements.
    - **Status of `ThetaGeomNontriv`:** it stays an explicit hypothesis of `infTheta_notMem_infPsiUnits`,
      `infPsiUnits_eq` and `infPsiTors_eq`. It is not a debt (no consumer reaches `Main`). It has no
      published source in this form and, with the current definitions, is **possibly false**: it is
      false for the trivial choice. The unconditional versions are not stated. It is expected true
      after (F1) together with one of (F2).
  - *Status WP-F2 (PR #106, branch `wp-f2`, 2026-12-27): `ThetaGeomNontriv` **proved** for
    `thetaClassV`, from `ThetaYddCompatV hv` (flagged until WP-YDD; proved since, `thetaYddCompatV hv`) and the existing debts `PivCountable D v`,
    `PivGalSurj D v`; no new debt.* The branch merges `origin/wp-b2c` (#88) and `origin/wp-tgn`
    (#103), because neither was in `main` yet. New files `EtaleTheta/ThetaClassValue.lean`,
    `MonoTheta/ThetaClassBasePoint.lean`, `Kummer/ThetaGeomNontriv.lean`.
    - **(F1).** `CoordChange.exists_thetaSys` has a sixth clause, MR14's `CuspTameAt` at every place
      over the cusp, every level `j` and `n ∣ N_j` (étale, no base point). It keeps WP-B2c's point
      clause. The proof is the same as before, from `exists_etaleThetaSystem`. Accessor
      `thetaSys_cuspTame`. WP-TGN's `exists_thetaSys_trivial` is now about the first four clauses
      only: the trivial units do not satisfy the cusp clause.
    - **(F2), route (a).** Re-choosing the base point (route (b)) is not possible: `Π_v` is tfg's
      `X.temperedPi1`, whose base point is tfg's `Classical.choose`. iut already has the change of
      base point `PrimeStrip.exists_tempFibre_iso` (at `Π_v`: `MonoTheta.nonempty_fibreIso_V`, from
      the debts `PivCountable`, `PivGalSurj`). It conjugates the étale image by an inner automorphism
      (`temperedToEtale_conjEquiv`). The value of the class at an element acting trivially on `μ_n`
      only depends on its étale image in `Π_X` (`evalTriv_classAt_eq`, via `piRes_injective_level`:
      `Π_{L j} → Π_X` is injective because the levels are étale, `pi1`'s `etale_iff_inertia`). An
      inertia element `τ` of the cusp place `ê⁻¹W` with the prescribed Kummer value (MR14's cusp
      clause, `evalTriv_kummer_surjective`) gives `σ = ê τ^m ê⁻¹ ∈ I_W`. This is moved from
      `V' ≤ W` to `Vv D v` (`exists_moved_inertia`). Its value is `ζ^m` (`exists_geom_thetaClassPull`;
      `m` makes `τ^m` fix the field of `X̲ → X`, `exists_pow_fixes`). The element is geometric, and
      `x² ∈ Ker(χ_v, ε_v)`: graph characters are invariant under the change of base point
      (`deckCharacter_conjEquiv`) and kill inertia (tfg `inertiaTempered_le_ker_character`), and
      `ε_v` has order `2`.
    - **Results:** `thetaGeomNontriv`, `infTheta_notMem_infPsiUnits'`, `infPsiUnits_eq'`,
      `infPsiTors_eq'` (`Kummer/ThetaGeomNontriv.lean`). By construction the witness `g = x²` depends
      on a chosen cusp place, a chosen base point under it and the chosen fibre isomorphism. The
      class is computed at one element per level, not on all of `Π_Ÿ̲`.
    - **What remains:** `ThetaYddCompatV` (proved since by WP-YDD, `thetaYddCompatV`) is still needed for
      `thetaClassV` to exist. `PivCountable` and `PivGalSurj` are the existing Phase I debts of the
      change of base point.
  - *Status WP-RIG (PR #110, branch `wp-rig`, 2026-12-27): the chosen theta system is the only one
    satisfying the specification of `exists_thetaSys`; no new debt.*
    - **The missing clause.** WP-F2's specification (levels, C1, transitions, compatibility, Prop 1.3 on
      `Π^tp_Ÿ ∩ Kθ`, `L 0 ≤ K(E_q[2])`, points, cusps) excludes the trivial system. It is not known
      whether it determines the class mod `N`, and this is not decided here. Added: `ThetaSysExplicit` (levels and units given by elements of
      `K(E_q)` with prescribed Tate values). It is proved in MR14's `exists_etaleThetaSystem` (new
      conjunct before the translation homomorphisms; one destructuring in `ThetaKerTheta.lean`
      adjusted) and passed to `exists_thetaSys` (accessor `thetaSys_explicit`).
    - **Results** (`EtaleTheta/ThetaSysUnique.lean`): `thetaSysExplicit_unique`,
      `thetaSysExplicit_heq` (proved, from `eq_of_hasTateValue`, using `‖2‖ = 1` only through
      `hasTateValue_mulByNHom`); `eq_thetaSys_of_explicit` (`L = thetaSysL`, `η ≍ thetaSysEta`);
      `thetaClassTemp_heq_of_explicit`, `classOfIotaP_eq_thetaClassPull` (by `subst`/`rfl` from the
      previous one); at `v`, `exists_eq_thetaClassV_of_explicit` (`MonoTheta/ThetaClassVUnique.lean`,
      an instance of the previous one; stated through generic wrappers because the direct statement
      at `K_v` timed out).
    - **Honest scope.** This is uniqueness of a normalised function-theoretic object, not [EtTh]
      Thm 1.6 (anabelian rigidity, debt `EtThThm16`, untouched). [EtTh] Prop 1.3 / 1.4 (iii) define
      the class only up to `O^×_K̈`-multiples. The normalisation `F(u) = f_N(u^N)` (`thetaLevel`) picks
      one member of that orbit. `thetaClassPull` / `thetaClassV` still depend on `omegaEquiv hC` and on
      the base point; independence from those is not proved.
- **WP-ARC** (after Λ2, RAW2, iii) *The archimedean places `V^arc`* (caveat H5; IUT I Ex 3.4, Ex 5.4 (iv);
  IUT II Def 4.9 (v), Cor 4.10 (iv), Prop 4.3, 4.4; IUT III Prop 3.2, Thm 1.5 (iii), Thm 3.11 (i)).
  - *Status (PR #91, branch `wp-arc`, 2026-12-25): (1) H5 partly resolved, with one new §3.1 debt
    `LatticeUniformization` (row 21); `F^⊚|_v ≅ C_v` at `V^arc` not stated, with the precise reason;
    (2) `V^arc` added to the `F^{⊢▶×μ}`-constituents (from `TM^⊢`), to bi-coricity (horizontal arrows
    only) and to the packets (integral structures, no volumes); (3) `thm311_i` has a third conjunct
    for the whole strip, with `V^arc`.*
  - **(1) Caveat H5** (`PrimeStrip/ArcLattice.lean`, `PrimeStrip/ArcLoc.lean`).
    - The archimedean models are now parametrised by a lattice: `ellModel L`, `fArcModel L`,
      `DArcComp L`, `FArcComp L` (`PrimeStrip/Arc.lean`; the files `ArcVdash`, `ArcCor53`, `ArcRigid`,
      `ArcMonoAn`, `LogLink/ArcFrob` are generic in `Λ`). The `D`- and `F`-strips use `Λ = lamV D v`
      at `v ∈ V^arc` (`DStrip.arc : (v : Varc D) → DArcComp (lamV D v)`). `D⊢`-strips (the input of
      Thm 3.11) only see `TM^⊢`-objects and are unchanged.
    - `lamV D w`: a lattice with `(g₂, g₃) = (c₄(E_v)/12, c₆(E_v)/216)`, `E_v = E_F ⊗_{σ_v} ℂ`, `σ_v` the
      embedding of the place `sectInf w` of `K` restricted to `F` (`sigmaArc`). It is chosen with
      `Classical.choose` if such a lattice exists, and is a junk default otherwise. **Inputs:** `D` only
      through `E_F`, the section `V` and Mathlib's `InfinitePlace.embedding` (a choice up to complex
      conjugation; conjugate lattices give Aut-holomorphically isomorphic tori, not formalised).
    - **Proved:** `g₂³ − 27g₃² = Δ(E_v) ≠ 0` (`g2V_cube_sub`, `g2V_cube_sub_ne_zero`);
      `uniformization_equation` (no hypothesis: for `g₂(Λ) = c₄/12`, `g₃(Λ) = c₆/216` and `z ∉ Λ`, the
      point `(℘(z) − b₂/12, (℘'(z) − a₁x − a₃)/2)` is on the curve, from Mathlib's
      `derivWeierstrassP_sq`). **Under `LatticeUniformization`:** `lamV_g₂`, `lamV_g₃`, `lamV_equation`.
      The bijectivity of `z ↦ (℘, ℘')` onto `E_v(ℂ) ∖ {O}` (Silverman VI Prop 3.6 (b)) is not formalised
      and not assumed.
    - **Localisation ingredients (proved, no hypothesis):** `ArcLocEmb D w` (`ι : F̄ ↪ ℂ` over `σ_v`) is
      nonempty; the curve along `ι` is `E_v` (`arcLocEmb_curve`); `ι(F̄)` is dense in `ℂ`
      (`dense_range_arcLocEmb`), the analogue of `L_v(ι(F̄)) = \bar{ℚ}_p` of WP-H2f.
    - **`F^⊚|_v ≅ C_v` at `V^arc`: not stated.** The localisation must produce the Aut-holomorphic space
      from `F^⊚` along `ι`: either by [AbsTopIII] Cor 2.8, 2.9 (not formalised, not a §3.1 input), or as
      the analytic space of `E_v(ℂ) ∖ {O}` (iut has no analytic structure on points of a Weierstrass
      curve; transporting it from `E_{Λ_v}` needs Silverman VI Prop 3.6 (b)). Putting `fArcModel (lamV D v)`
      in its place would be a stand-in. Before WP-ARC even the second route could not end at the model
      (`E_{Λ₀}` has `j = 1728`). So `ψ^NF` at `V^arc` (WP-H2g (3)) is still open.
  - **(2a) `F^{⊢▶×μ}` at `V^arc` from `TM^⊢`** (`PrimeStrip/ArcBlack.lean`, IUT II Def 4.9 (v)). For a
    `TM^⊢`-object `T = (C, C→)`: the Kummer surjections `C^× ↠ C^×/μ_N` with kernel exactly `μ_N`
    (`ker_kummerArcN`) and the compatible maps to `C^×/(torsion)`; `blackArcOf T = {1} ↷ C→ × C^×/(tors)`;
    `blackArcOfMap` (functorial, compatible with the Kummer surjections); `blackArcOfModel :
    blackArcOf tmModel ≅ fBlackArcModel` (from `(O^▷_ℂ)^× ≅ S¹`). All proved. **Inputs:** only `T`. Not
    done: the direct-limit structure, the `{±1}`-indeterminacy, and the Gaussian monoids of IUT II
    Prop 4.3 (iv) / 4.4 (iv) at `V^arc` (the distinguished element `log(p_v)` of `R_{≥0}(D⊢_v)` needs a
    normalisation of the ray that WP-A2 did not construct). WP-T's pilot strips keep `fBlackArcModel`.
  - **(2b) Bi-coricity at `V^arc`** (`Lattice/BiCoricArc.lean`). `TriIsoArc D` (isomorphisms of the
    `V^arc`-part of `D⊢_△`, the tautological strip at every vertex by construction). `HorizArcElt D`:
    an archimedean element of a horizontal arrow with its `D⊢_w`-data (isomorphisms `d_w` of `TM^⊢` and
    the induced isomorphisms of `blackArcOf D⊢_w`). **Modelling choice:** `horizArc D a := Set.univ`
    (as WP-T's `thetaLink`); it is not derived from WP-T's `horiz D a`, whose archimedean constituents do
    not record `D⊢_w`. `horizArcVdash_surjective` holds **by construction**. `biCoricArc m n n'`
    (composites along horizontal paths of the row `m`) `= univ` (proved). **Vertical arrows are not
    included:** `D_v ↦ D⊢_v` at `V^arc` is defined on objects only.
  - **(2c) Archimedean packets** (`LogShell/ArcPacket.lean`, IUT III Prop 3.2 (ii) at `v_ℚ = ∞`). In the
    coordinates of the model (`log(D⊢_v) ≅ ℂ`, `I_{D⊢_v}` = disc of radius `π` = unit ball for `|z|/π`):
    `ArcPkt D j = EuclideanSpace ℝ (Fin (j+1) → V^arc × Fin 2)` (`⊗_{t≤j} ⊕_v ℂ`), elementary tensors
    `arcTprod`, `norm_sq_arcTprod` (the norm is the tensor product of the direct sum metrics, proved),
    `arcIntegral D j` (closed unit ball = `I(S_j; D⊢_∞)`). `ArcReading` (label permutation + id/conj per
    factor, the changes of identifications allowed by WP-A2's `logShellMap_eq_or`): `act_arcTprod`,
    `norm_act`, `image_act_arcIntegral` (proved: the integral structure is the same through every
    reading). In the raw output as `Raw.arcIntegralF` (datum `arcIntegral`; naturality **by
    construction**, the functor is constant). **Inputs:** only `|V^arc|` and the capsule length.
    Not done: that two readings of a procession differ by an `ArcReading` is not stated as a theorem
    about WP-A2's `ArcLogShell` (only argued); archimedean log-volumes (Prop 3.9 (i)); the universal
    property of `ArcPkt` as a tensor product.
  - **(3) `thm311_i`**, third conjunct: for all `n, n'`, the pairs (`V^non`-part, `V^arc`-part) induced
    on `n,∘D⊢_0` by the étale picture are exactly `biCoric h (n,0) (n',0) ×ˢ biCoricArc 0 n n'`, and each
    is induced by an `f` carrying `n,∘R^LGP` to `n',∘R^LGP` (`restrict0Full_etalePicture`).
  - **(3') WP-iii at `V^arc`** (`Lattice/BiCoricArc.lean`, `F^{⊢×μ}`-level of Thm 1.5 (iii) / (iii)(a)):
    the archimedean Kummer isomorphism `kumArc : (O^▷_ℂ)^×/(torsion) ≅ S¹/μ_∞`; `fmuArcInduced_eq_or`
    (an element of a horizontal arrow induces `x ↦ x^{±1}` on `O^{×μ}_ℂ`, from WP-A2's `map_eq_or`) and
    `fmuArcInduced_not_full` (squaring is an automorphism of `S¹/μ_∞` that is not induced; uses that
    `exp(2π√2)` has infinite order). Both proved; the analogue of WP-iii's `fmuInduced_not_full`.
    WP-ii's lemmas (`Kummer/Thm311ii.lean`) are not extended: (a) needs archimedean packets with
    volumes, (b) is about the `p`-adic logarithm, (c) already contains the archimedean components
    (`nonInterference` in `K_v`, `v ∈ V^arc`).
- **WP-ARC2** (after ARC, MOD) *`F^⊚|_v ≅ F_v` at `V^arc`, `ψ^NF` at `V^arc`, archimedean log-volumes.*
  - *Status (PR #98, branch `wp-arc2`, 2026-12-26): (1) done under the new §3.1 debt `WeierstrassAnalyticIso`
    (row 22) and `LatticeUniformization`; (2) done (log-volumes of the archimedean packets in the raw output,
    normalised by the mono-analytic integral structures); (3) done with no hypothesis.*
  - **(1) `F^⊚|_v ≅ F_v`** (`Theater/FCircLocArc.lean`, route 2 of `PrimeStrip/ArcLoc.lean`).
    - Generic, proved: for `X ⊆ ℂ²`, `ambStr X` (`A_X(U)` = homeomorphisms `g` of `U` with `g`, `g⁻¹` locally
      restrictions of holomorphic maps `ℂ² ⊇ W → ℂ²`). `AffPts W` (affine points of a Weierstrass curve),
      `weierT W Λ : T_Λ → ℂ²` (`℘`, `℘'` in the coordinates of `W`; well defined by periodicity), `weierT_mem`
      (lands on the curve, from `uniformization_equation`).
    - Debt `WeierstrassAnalyticIso` (Silverman AEC VI Prop 3.6 (b)): `weierT : E_Λ ≃ₜ AffPts W` is an isomorphism
      of Aut-holomorphic spaces (`ellStr`, `ambStr`).
    - `arcLocSpace hU hW ι : EllSp`: affine points of `(E_F ⊗ F̄) ⊗_ι ℂ` with `ambStr`. **Inputs:** the curve
      `E_F ⊗ F̄` and `ι ∈ ArcLocEmb D w`; the debts only for the `EllSp` instance. Independent of `ι`
      (`arcLocSpace_X`). `arcLocSpaceIso : arcLocSpace ≅ E_{Λ_v}` (inverse Weierstrass map; the debts).
    - `fCircLocArc = (C_v, arcLocSpace, κ)` (`LogLink.logArcCompOf`), `fCircLocArcIso : F^⊚|_v ≅ F_v`. Frobenioid
      part the identity **by definition** (`C_v` is defined for `ℂ` only; the completion of `F̄` along `ι` is
      `ℂ`, `closure_range_arcLocEmb`); Kummer compatibility **by construction** (κ read through the
      Weierstrass isomorphism; that it is the scalar action on tangent lines is not formalised).
    - `ψ^NF` at `V^arc` (`Theater/NFBridgePsiArc.lean`): `HT.psiNFArc` = the full poly-isomorphism
      `‡F_{j,v} ⥲ F^⊚|_v` (**by definition**, as in IUT I Ex 5.4 (iv)); `psiNFArc_nonempty`, and
      `psiNFArc_toD_bijective` (bijective onto the isomorphisms of the Aut-holomorphic spaces, Cor 5.3 (ii) at
      `V^arc`, proved in `ArcRigid.lean`). `HT` has no `D-NF`-arrow at `V^arc`, so nothing is lain over.
  - **(2) Archimedean packet log-volumes** (`LogShell/ArcPacketVol.lean`, IUT III Prop 3.9 (i), (ii) at `∞`).
    Projections `arcProj c` to the summands `⊗_t ℂ_{c t}` (`arcProj_image_arcIntegral`: `I` projects onto the
    unit ball), `arcComponentVol` (Lebesgue log-volume relative to `proj_c I`, divided by `dim_ℝ = 2^{j+1}`),
    weights `∏_t [(F_mod)_{c t} : ℝ]/[F_mod : ℚ]` (Rem 3.1.1 (ii), (iii); sum `1`), `arcPacketVol`, `arcProcVol`.
    Proved: packet-normalisation (`r · S` adds `log r`), invariance under every `ArcReading` (label permutations,
    id/conj per factor) and under `−1`. `μ^log(I) = 0` **by definition**. Raw output: new component
    `Raw.arcNvolF` (datum `arcProcVol`; naturality **by construction**). **Deviation:** normalised by the
    mono-analytic `I`, not the local holomorphic `O` (the discrepancy of Rem 3.9.1 (ii) is not computed); the
    "radial log-volume" of [AbsTopIII] Prop 5.7 (ii) is read as Lebesgue log-volume / real dimension **(verify)**.
  - **(3) Degree formula** (`ModFrob/HaarArc.lean`). `logVol_v(x · O_{K_v}) = [K_v : ℝ] · log ‖x‖` at
    `V^arc` (Haar measure transported along Mathlib's `extensionEmbedding`), hence `deg_eq_logVol_all`: the
    `V^arc`-terms of `deg J` are `(weight_v / [K_v : ℝ]) · logVol_v(J_v)`, `weight_v / [K_v : ℝ] =
    [K_v : (F_mod)_v]⁻¹` computed. `Haar.lean`'s generic lemmas no longer assume an ultrametric norm
    (only `distribHaarChar_lt_one`, `haarExp_pos` do).
  - Not done: vertical arrows at `V^arc`; the comparison of the packet log-volumes at `j = 0` with the Haar
    log-volumes of `K_v` (factor `π`); `thm311` does not use any of this (no conjunct mentions `V^arc`
    log-volumes).
- **WP-ARC3** (after ARC, ARC2) *Vertical arrows, the `D-NF` arrow and the factor `π` at `V^arc`.*
  - *Status (PR #105, branch `wp-arc3`, 2026-12-26): (1), (2), (3) done; no new debt. `Phase1Status.md`
    §WP-ARC3 lists inputs and what holds by construction.*
  - **(1) Vertical arrows** (`Lattice/BiCoricArcVert.lean`). `vertArcVdash L w = tmIsoOfConj (ellConj
    (vertArcD L w) ptE)`: the mono-analyticisation (IUT I Ex 3.4 (ii) on isomorphisms) of the
    `V^arc`-component `vertArcD L w` of the class `Ξ_>` a log-link lies over (`HTLogLink.toD`, a projection).
    Depends on `L` only through `vertArcD L`; no choice of point (`ellConj_indep`). `StepAll`/`PathAll`/
    `biCoricAll`: bi-coricity of the whole `D⊢`-strips with one log-link for both parts of a vertical step;
    horizontal steps pair WP-T's `horiz` with WP-ARC's `horizArc` (independent; modelling choice of WP-ARC).
    `thm311_i`'s third conjunct is now `restrictAll '' etalePicture = biCoricAll h (n,0) (n',0)` (both
    sides full). New: the vertical arrows induce only `id`/`conj` on `D⊢_w`, strictly fewer than the
    horizontal arrows (`vertArc_strictly_smaller`, with `tmSq : z ↦ z·|z|`), the `D⊢`-level archimedean
    analogue of the "strictly smaller" of Thm 1.5 (iii).
  - **(2) `D-NF` arrow** (`Theater/NFBridgeArc.lean`). `phiNFArcDot = (arcLocSpaceIso hU hW ι).symm`
    (the tautological morphism of Ex 4.3 (iii), at the `X_v`-level), `phiNFArc = {φ_• ∘ α}` (no `β`),
    `HT.phiNFArcJ`; `psiNFArc_liesOver`, `_liesOver_unique` (Def 5.5 (i)(d), from Cor 5.3 (ii) at `V^arc`).
    Both `φ`-poly-morphisms are full (formal), so lying over is vacuous at `V^arc`.
  - **(3) Factor `π`** (`ModFrob/ArcPacketHaar.lean`). `packetCoord e : K_v ≃+ ArcSummand 0`,
    `x ↦ π⁻¹ · (re, im)(e x)` (the coordinate `z/π`, `I_v = π · O_{K_v}`); `arcComponentVol = logVol_v/2 − log π`
    by uniqueness of Haar measure; `arcPacketVol_Karc` with the scalars of `deg_eq_logVol_all`;
    `arcPacketVol_unitBalls = −log π` (Rem 3.9.1 (ii), one label). `K_v` complex (`isComplex_sectInf`).
- **WP-30** (after ii, iii) *Final assembly.* `Phase1Hyp D`; `thm311 (h : Phase1Hyp D)`; `#print axioms`;
  `shell_lint.sh --report Iut.Multiradial.Main` with no `shell`/`statement`/`baseline` entries in the closure;
  a comparator challenge file; the comparison with `thetaPilotOn` (shell #40). 0.5–1 k.
  - *Status (PR #89, branch `wp-30`, 2026-12-26): assembly done; #83–#87 and #91 (WP-ARC) are merged into
    `main`, and `main` is merged into this branch.*
    `Iut/Multiradial/Thm311.lean`: `Phase1Hyp D` (four conjuncts, §3.2 row "`Phase1Hyp`, `thm311`"),
    `Thm311i`, `Thm311ii`, `Thm311iii` (the statements of the existing partial results, written out) and
    `thm311`. `Plans/Phase1Status.md` says what `thm311` states, every deviation from the paper, and the
    complete list of assumptions. **`thm311` is not Thm 3.11**: (i) is for a raw output without `Ψ^⊥_LGP`,
    `Ism` on packets and archimedean log-volumes, and its last clause is also stated for the whole strips
    (third conjunct, WP-ARC's `restrict0Full_etalePicture`), but at `V^arc` only the horizontal arrows
    enter (full by construction); `LatticeUniformization` is not used, so `Phase1Hyp` is unchanged; (ii) is the conjunction of the separate WP-K/WP-ii lemmas
    (no single `thm311_ii`); (iii) is only (iii)(a) and the (d) insulation at `V^non` (WP-iii is partial);
    several conjuncts hold by construction or by definition. `thm311` may be vacuous (no
    `InitialThetaData` is constructed; `CanLift27ArithNonCM` possibly false as formalised; WP-HJ: that conjunct is replaced by `CanLift27ArithNonCMAlgClosed`).
  - *WP-30b (PR #113, branch `wp-30b`, 2026-12-28): the three remaining items.* (1) Closure report
    `Plans/Phase1Closure.md`, generated by `scripts/phase1_closure.sh` (`scripts/Phase1Closure.lean`):
    the statement closure and the full closure of `thm311`, its foundations, the debts of
    `scripts/debts.txt` it reaches, its definitions from the model and pre-MR30 layers, and the
    shell-lint allowlist entries whose structure is in the closure. (2) Comparator challenge:
    `Plans/Phase1Status.md` §6.1. (3) Comparison with `thetaPilotOn` (shell #40):
    `Plans/Phase1Status.md` §6.3 and `Multiradial/ThetaPilotCompare.lean`. Proved: the theta value by
    which `thetaPilotOn` scales a summand is the generator of `Ψ⊥` of `thm311`, placed in the same
    tensor factor, and the position (b') of that generator projects to it. Shell #40 itself (the
    possible images of a Θ-pilot under `alg` lie in `thetaPilotOn`) cannot be stated: `thm311` has no
    theta-pilot region.

**Count:** 19 packages, about 25 agent-slots including the splits (probably more: see the realism note in
§0 item 4). Width: 5 in stage 1, 5 in stage 2, 3 in
stage 3, 4 in stage 4. With 4 concurrent builds, the critical path is
A1/H1/B0 → H2/B1 → B2 → T → RAW → Λ → K → ii/iii → 30, i.e. 9 sequential packages.

---

## 5. (e) Where the FieldLift / MR9 chain fits

- **Chain today** (debts.txt, waves 2–9): `FieldLift` ⇐ `FieldLiftNF` ⇐ (`FieldLiftEt` + `TempAutExtends` at
  `V^bad`); `FieldLiftEt` ⇔ `FieldLiftEtAlg`; `FieldLiftEtAlg` ⇐ (`AutPreservesNFPoints` + `LocalNFStageConj`,
  given `hDGCp`, `hj`, `DeltaCharacteristic(Et)`, `PivAutExtends` ⇐ `hDGCp` + `hj`); `LocalNFStageConj` ⇐
  `LocalConstKummer` (wave 9).
- **Consumers.** `FieldLift…` ⇒ `PFixedLift` ⇒ `TauLift` (except at `V^bad`, where `TauLift` is NOT a consequence
  of #12 but an IUT-internal input, IUT I Ex 3.2 (vi)(f), to be proved in WP-B1/WP-H2) ⇒ `ResInputs` ⇒ `vdashRes`, `FStrip.vdashClass`,
  `FStrip.rlfClass` (`F ↦ F^⊢`, `F ↦ F^⊩` on classes), `ThetaHT` / Cor 5.6. In the plan above, these feed
  **WP-H2** (the F-part of the Hodge theaters) and through it WP-L, WP-T and WP-Λ.
- **Mathematical content.** All of it is the *local* [AbsTopIII] Thm 1.9 (e) / Cor 1.10 (h) for `π₁(X_v)`.
  This is a published, pre-IUT theorem (row #12 of §3.1).
- **Recommendation (Phase I).** Freeze the chain at `FieldLiftEtAlg`, the cleanest field-theoretic statement
  without continuity, and assume it as `AbsTopIIICor110h` (WP-S).
  - Waves 5–9 showed that each further step *moves* the content (the local RecTripleIso chain, about 25
    Thm19 files) without shrinking it (review notes on PR #31, #32, #34).
  - Discharging it is Phase II work: MR9 local, together with MR6/MR7 for `hDGCp`.
  - PR #35 (`LocalConstKummer`) can still land. It does not change the Phase I path.

---

## 6. What blocks the full statement now (precisely)

1. **(i):** ~~`Pending.raw`, `Pending.run`~~ stated for `raw D` (WP-RAW, PR #78). What remains for a faithful
   (i) is listed in §4 WP-RAW, WP-RAW2, WP-RAW3: ~~`Ism` on the packets~~ (WP-RAW3), the vertically coric
   `Ψ^⊥_LGP` computed from `Π_v` (needs WP-B0b/B0c, WP-B2a/B2c, the log-link; WP-RAW3 put the field-side `Ψ⊥` of `D`
   into the packets; WP-PSI, PR #109, replaces it by the étale-like Kummer image `PsiLGP.psiLGP`, whose Gaussian
   element is still defined from `D.qroot`, §3.2 row WP-PSI; **WP-GAP (PR #158)**: the comparison of
   `gaussEt^ℓ` (up to sign, on open subgroups) with the theta class of `Π_v` is now the fourth conjunct
   of `Thm311i`, `MonoTheta.PsiGaussFromPiV`, §3.2 row WP-GAP, §6.x) and its multiplicative action (~~the archimedean log-volumes / `ℤ/2`-action~~: WP-ARC2, WP-RAW4). (`I ⊆ I^ℚ`, the procession-normalised volumes and (c) inside the packets: WP-RAW2, PR #84.) Also not stated: the last clause of (i), compatibility of the
   induced poly-isomorphisms with the bi-coricity poly-isomorphisms `n,∘D⊢_0 ⥲ n',∘D⊢_0` of Thm 1.5 (iii)
   (IUT II Cor 4.10 (iv), 4.11 (i)). **Stated and proved in WP-Λ2 (PR #85)** as the second conjunct of
   `thm311_i` (under `Phase1StripHyp`), for the `V^non`-parts of the `D⊢`-prime-strips; `V^arc` and the
   `F^{⊢×μ}`-level of Thm 1.5 (iii) remain (WP-iii, PR #86, does the `V^non`-part of the latter:
   `Kummer/ThetaLink.lean`).
2. **(ii):** needs the lattice (WP-Λ) and the Kummer isos (WP-K; **PR #83** gives `kumRegion`, `kumSplit`, `kumMOD` for any vertex/column, scope in §4 WP-K; their instantiation at `ht D a` is in `Kummer/Lattice.lean`, with only the partial lemmas `thm311_ii_a_upperSemi`, `_a_kummer`, `_b_equivariant`, `_b_gen`, `_c_MOD`; the statement `thm311_ii` is not stated). The *types* of `kumRegion` etc. depend on
   WP-RAW's raw-output type. Writing them now would mean inventing an abstract interface (a new shell), so
   the skeleton does not do it.
   **WP-ii (PR #87):** the provable parts of (ii) are proved in `Kummer/Thm311ii.lean` (§4 WP-ii). Still
   blocked: (b) needs the splitting monoids `Ψ^⊥` (theta values, WP-B0c/B2a/B2b). **WP-PSI (PR #109):** (b) is
   stated for the Kummer image `Ψ^⊥_LGP` (`thm311_ii_b_psiLGP`, `_units`, `_log`); the comparison with the theta
   values of `Π_v` is still blocked (§3.2 row WP-PSI). **WP-PSI2 (PR #112):** the theta class of `X̲_v` at label `j+1` is proved to be the pull-back of
   `(κ(±1)^{j+1}·gaussEt_j^ℓ)^{−1}·κ(Θ̈(i))` (not "`gaussEt_j^{−ℓ}` is the theta class"), at the evaluation points, at base points over them and on open subgroups (§3.2 row WP-PSI2);
   computing `Ψ^⊥_LGP` from `Π_v` alone still needs the change of base point. (c) needs the Frobenioids
   and the non-compatibility of `M_mod`. (a) needs `V^arc` and Prop 3.9 (iv) for packets with ≥ 2 labels beyond product regions.
   **WP-MOD (PR #95):** the non-realified Frobenioids of (c), `F^⊛_mod ≌ F^⊛_MOD`, their global degrees
   (product formula; Haar log-volumes at `V^non`), Prop 3.10 (ii) and the triviality of roots of unity
   for (ii)(c) are proved (`ModFrob/`; the `m`-compatibility of the "MOD" Kummer isomorphisms holds by
   construction), as is the compatibility of the realifications (`F^{⊛ℝ}` defined as the model on the
   realified monoids); the "mod" non-compatibility remains (§3.2 row).
   **WP-P39 (PR #99):** `c_v = 1` for Mathlib's `‖·‖_v` (one normalisation in Prop 3.9 (iii) at `V^non`); packet
   log-volume `componentVol = logVol_v / [K_v : ℚ_p]` and `(R_I)^∼ = O_{K_v}` for the one-label packets; Prop 3.9
   (iv)(b) for the one-label coric packets, added to `Thm311ii` (holds for every strip alike). Still open:
   (iv) for packets with ≥ 2 labels, (iv)(a) for `F^⊩_LGP`, `F^⊩_lgp`.
   **WP-P39b (PR #101):** Prop 3.9 (iv)(b) for the coric packets of every capsule on product regions
   `Φ(∏ A_i)` (Rem 3.9.4 (v), the `d_α`-th tensor power of Prop 1.2 (iii)), and (iv)(a) on the ambient
   realified product `∏_j F^{⊛ℝ}_mod,j` of Prop 3.7 (v); both added to `Thm311ii`. Still open: `R^ss`,
   non-product regions, `C^⊩_LGP`, `C^⊩_lgp` themselves (need `C^⊩_gau`), `V^arc`.
3. **(iii):** needs the Θ×μ_LGP-link (WP-T) and the bi-coric `F^{⊢×μ}`-strips of the lattice (WP-Λ).
   **WP-iii (PR #86):** (iii)(a) is proved at the `V^non`-level of the `F^{⊢×μ}`-strips
   (`Kummer/ThetaLink.lean`, `kumConj_image`; both sides full), together with the `F^{⊢×μ}`-level of
   Thm 1.5 (iii) (`fmuInduced_not_full`, `fmuInduced_subset_kumConj`) and the `F_mod`-insulation of
   (d) (`fmod_unit_insulated`). What still blocks (b), (c) and the rest of (d) is Thm 2.2 for the
   genuine theta monoids (Frobenius-like theta monoids, `lim_N`, cyclotomic rigidity `EtThCor219Cyc`)
   and the `∞κ`-coric structures (§4 WP-iii). **WP-iii2 (PR #90):** (iii)(b) at the
   `F^{⊢×μ}`-level (`envConj_image`, both sides full), and the compatibility in `N` of the genuine
   theta classes and theta monoids (`transV_thetaClassV`, `map_transition_thetaMonoidTheta`, under
   `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`)). Collected in `thm311_iii_partial`. Still missing: the limit
   monoids, the Frobenius-like side, `F⊩_env`, the evaluation sections, and (c), (d) as above.
   **WP-CYC (PR #102):** for (c), the hypotheses of the reduction of `EtThCor219Cyc` at the theta
   class: `hG` proved (`gkv_center_free`), `hsurj` reduced to `TempAugSurjV` (published) and
   `TempChiGeomV` (§3.1 rows 24, 25), `hLgen` reduced to the flagged `ThetaCommGenV` (§3.2);
   `etThCor219Cyc_thetaClassV_of`. `EtThCor219Cyc` itself is still a debt. **WP-CYC2 (PR #111):**
   `hsurj` proved from `PivCountable`, `PivGalSurj` (`hsurj_of_piv`; `TempAugSurjV` discharged as
   `augTemp_surjective`); `hLgen` from the weaker `ThetaCommTempV` (§3.2) and `TempChiGeomV`.
   **WP-CYC3 (PR #116):** `TempChiGeomV` proved from `PivCountable`, `PivGalSurj` and the narrower
   `TateLoopV` (§3.1 rows 25, 26), and `hLgen` from `ThetaCommTempV`, `PivCountable`, `PivGalSurj`
   alone (`thetaCommGenV_of_piv`, via tfg's Theorem B at `v`); `ThetaCommTempV` still open.
   **WP-TCT (PR #120):** `ThetaCommTempV` reduced (`thetaCommTempV_of_top`) to the published
   `NikolovSegalLCSClosed`, `DeltaXFinGenV`, `TempDenseV` (§3.1 rows 27–29; model caveats for the last two;
   **WP-DXF (PR #134):** `DeltaXFinGenV` proved from `SmoothCurvePi1TFG`, its model caveat void;
   **WP-TDV (PR #135):** `TempDenseV` proved from the new row 30 `TempEtaleDenseV` (density of tfg's `temperedToEtale`;
   same model caveat, possibly false as formalised) and #7; **WP-TED (PR #140):** `TempEtaleDenseV` proved from #7, so
   `TempDenseV` follows from #7 alone, `tempDenseV_of_piv`),
   #7, and the flagged `TempVertexLineV` (§3.2, no published source, possibly false as formalised).
   **WP-VLINE (PR #124):** `PivTempDense` proved from `TempDenseV` and #7 (no longer a debt); `TempVertexLineV`
   not proved, reduced to the stronger unpublished `TempVertexGalV` about the compact moved decomposition group
   `vertexGal η` (§3.2).
   **WP-TVL (PR #141):** `TempVertexLineV` not proved; the chain now takes `TempCommRelClosedV` (§3.2;
   relative closedness of the image of `[Δ^tp_X̲, Δ^tp_X̲]` in `[Δ_X^Θ, Δ_X^Θ]`), with which `ThetaCommTempV` follows from
   `TempDenseV` alone (`thetaCommTempV_of_relClosed`; `NikolovSegalLCSClosed`, `SmoothCurvePi1TFG` no longer needed there).
   Weaker than the old input bundle, NOT weaker than `ThetaCommTempV`: given `TempDenseV` it is `ThetaCommTempV` plus
   the closedness of `l·Δ_Θ` in `[Δ_X^Θ, Δ_X^Θ]` (`tempCommRelClosedV_iff`, proved), which is now assumed.
   **WP-TVO (PR #144):** `TempVertexOpenV` (sufficient for `TempCommRelClosedV`) not proved, reduced to
   `NikolovSegalLCSClosed`, `DeltaXTwoGenEtV` (published modulo identification) and the abelian, unpublished, possibly
   false `VertexAbOpenV`; `thetaCommTempV_of_abOpen` gives `ThetaCommTempV` from these and #7 (§3.2).
   **WP-VAO:** `VertexAbOpenV` not proved; its graph half (`δ`) is proved, and it follows from #7 and the line half
   `VertexLineOpenV` (unpublished, possibly false as formalised; `vertexAbOpenV_of_lineOpen`, `thetaCommTempV_of_lineOpen`).
   **WP-VLO:** `VertexLineOpenV` not proved outright; it follows from `DeltaXTwoGenEtV` and the finite-level
   `LineLevelsV` (unpublished in this form, possibly false as formalised; `vertexLineOpenV_of_levels`, `thetaCommTempV_of_levels`).
   `LineLevelsV` in turn follows from the unpublished `DivLineV` alone (`[n]`-division homomorphisms constructed in
   `EtaleTheta/DivCocycle.lean`; their `n²` values, `DivFullV`, proved by **WP-DFV**, `EtaleTheta/DivFull.lean`;
   `vertexLineOpenV_of_div`, `thetaCommTempV_of_div`).
   **WP-DLV:** `DivLineV` is equivalent to the per-level `DivLineAtV` (`divLineV_iff_at`; quantifier order harmless by
   compactness); still unpublished, expected true for `V'` over a Gauss point, possibly false as formalised (model caveat).
   **WP-DLA:** `DivLineAtV` follows from the named `DivLineGenV` (`divLineAtV_of_gen`). Its half (A), that `Ȳ` fixes
   `K_v(E_{q^{N}})` for every even `N`, is proved from MR14's `zM` (`ybar_subset_lineGroupV`), which removes the model caveat.
   **WP-DLG:** `DivLineGenV` follows from the named `DivLineOrdV` (`divLineGenV_of_ord`): `#ρ_{N_j}(lineGroupV hv j) ≤ N_j`
   is proved (field degrees); what remains is that some moved decomposition element has `ρ_{N_j}`-value of order `≥ N_j`.
   **WP-DLO:** `DivLineOrdV` follows from the named `DecompOrdV` given `PivCountable`, `PivGalSurj` (`divLineOrdV_of_decomp`):
   the order of `ρ_N(p̃)` equals that of `h(Q_N) − Q_N` for every `η`; what remains is one `V'` whose geometric decomposition
   group moves `Q_{N_j}` by points of order `≥ N_j`.
   **WP-DOV:** `DecompOrdV` is PROVED (`decompOrdV`: valuation ring of the Gauss point of the Tate curve, automorphisms
   `h_N` from `w^r ↦ χ_N(r) w^r`); so `DivLineOrdV` holds given `PivCountable`, `PivGalSurj` (`divLineOrdV`) and
   `ThetaCommTempV` follows from `NikolovSegalLCSClosed`, `DeltaXTwoGenEtV`, `PivCountable`, `PivGalSurj`
   (`thetaCommTempV_of_pi`).
   **WP-KAPPA (PR #94, `Kappa/*.lean`):** the κ-, `∞κ`-, `∞κ×`-coric pseudo-monoids of `D` (at
   `F_mod` and `(F_mod)_v`), the elementary claims of IUT I Rem 3.1.7 (i), (ii) (with `f_sol`), the
   radial/coric decoupling of IUT III Rem 2.3.2, and the cyclotomic rigidity of IUT I Ex 5.1 (v) for
   κ-coric Kummer classes are proved, with no named hypothesis (§3.2 row). What still blocks (d) on
   the κ side: the group-theoretic `M^⊛_{∞κ}(†D^⊚)` from `π₁(†D^⊚)` ([AbsTopIII] Thm 1.9, only for
   a Galois model in `Reconstruction/Thm19/KappaCoric.lean`), `π₁^{κ-sol}`, and the labelled
   copies / localization poly-morphisms of IUT II Cor 4.7, 4.8.
   **WP-iii3 (PR #97):** the monoids `∞Ψ_env = M^×_TM · ∞θ^ℕ`, `∞Ψ^μ`, `∞Ψ^×`, `∞Ψ^{×μ}`, `∞Ψ⊥` at
   `V^bad` (level `J = Π_v`; `∞Ψ^× = M^×_TM` under `ThetaGeomNontriv`, proved in WP-F2 from the debts `PivCountable`, `PivGalSurj`), the transition morphisms of the environments ((cv)), the Kummer classes
   of `O^×_{K_v}`, `μ(K_v)` in them, `gkvEquiv ∘ augV = piToG`, and the formal clauses of Thm 2.2 (ii)
   (`thm22_ii_V`). Still missing: the Frobenius-like side (no theta function in `tempFrobVF`), the
   direct limit over `J` ((bv)), the evaluation sections ((dv)), and (c), (d).
   **WP-KAPPA2 (PR #100):** `π₁^{rat/κ-sol}`, `π₁^{κ-sol}` (its quotient) on the field side (Rem 3.1.7 (iii), (iv); `Kappa/KappaSol*.lean`,
   `Kappa/KSolAut.lean`), its action on `M^{∞κ}`, the field-side Kummer compatibility of the localization
   (`Kappa/KummerLoc*.lean`) and the value claim of Rem 3.1.7 (ii) for `F_mod`, `(F_mod)_v` and `L^□` (`Kappa/Values*.lean`) are proved.
   Still blocking (d) on the κ side: the group-theoretic `M^⊛_{∞κ}(†D^⊚)`, the labelled copies with their
   symmetrizing isomorphisms, and the center-freeness of `π₁^{rat/κ-sol} = Gal(\bar{L}_C/L_C(κ-sol))`.
   **WP-IIIC (PR #108, `Kummer/Thm311iiic.lean`):** a part of (c) at `V^bad` is now a conjunct of `Thm311iii`
   (`Kummer.Thm311iiicV`), conditional on `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`) inside the conjunct: (av), `∞Ψ⊥ ∩ ∞Ψ^× =
   ∞Ψ^μ`, a surjective `×μ`-Kummer map (not shown injective), (cv), formal compatibility with all automorphisms of
   `F⊢×μ_△(D⊢_△)_v`. Still blocking a faithful (c): the Frobenius-like theta side, cyclotomic rigidity
   (`EtThCor219Cyc`), (bv), (dv), the lifting of `Aut(Π_v)` without further debts.
   **WP-FROB (PR #115, `Kummer/FrobThetaV.lean`):** a Frobenius-like row `Kummer.FrobRowV` is conjoined with
   `Thm311iiicV`: `Ψ_F = O^×_{K_v} · Θ_F^ℕ` from MR14's theta level units (not from the Hodge theater's
   tempered Frobenioid, which has no theta function), its Kummer map onto `∞Ψ_env` (`Θ_F ↦ ∞θ_env` by
   definition; constants ↦ `kumV` proved), compatible with `⊥`, units, torsion. **WP-KUMINJ (PR #122):** `kumV`
   is injective on `K_v^×` (proved, no new debt), so the Kummer map is an isomorphism `Ψ_F ≃* ∞Ψ_env`
   (`Kummer.kumPsiVEquiv`; conjunct 6 of `FrobRowV`). Still blocking: `Θ_v` in `tempFrobVF`.
   **WP-IIID (PR #104, `Kappa/Thm311iiid.lean`):** the κ-coric part of (d) at `V^non` is now a conjunct of
   `Thm311iii` (`Kappa.Genuine.Thm311iiidKappa D (Kappa.Genuine.prRat D)`, proved by `thm311iiidKappa`).
   PR #104 introduced the §3.1 debt `AbsTopIIIThm19Rat` (row 23) as a conjunct of `Phase1Hyp`; WP-SGA (PR
   #107) proved it and removed it from `Phase1Hyp`. The pair is the genuine
   `GalMod D ↷ MInfKappa D`, read on an abstract `D^⊚` through identifications; isomorphisms of `D^⊚`s
   induce nonempty, functorial poly-isomorphisms `kapPoly` (via `Mmod.allRelated` and a lift along
   `prRat`). Still blocking a faithful (d): the group-theoretic construction from an **abstract**
   `π₁(†D^⊚)`, the labels `j`, the Kummer classes in `lim→_H H¹(H, μ_Ẑ)`, `V^arc`, the evaluation maps
   of (ii)(c).
4. **Archimedean caveat H5:** ~~`D_v` at `V^arc` is the fixed torus `E_{Λ₀}`.~~ **WP-ARC (PR #91):** the
   archimedean model is `E_{Λ_v}` with `Λ_v = lamV D v` the lattice of `E_v` (under the §3.1 debt
   `LatticeUniformization`). Still open: the localisation `F^⊚|_v ≅ C_v` at `V^arc` (the Aut-holomorphic
   space of `E_v(ℂ) ∖ {O}` from `F^⊚`, [AbsTopIII] Cor 2.8, 2.9) and with it `ψ^NF` at `V^arc`; the vertical
   arrows at `V^arc` (`D_v ↦ D⊢_v` on isomorphisms). `thm311_i` now covers `V^arc` for the horizontal
   bi-coricity, and the raw output has the archimedean integral structures (§4 WP-ARC).
   **WP-ARC2 (PR #98):** `F^⊚|_v ≅ F_v` at `V^arc` is stated and proved under `LatticeUniformization` and the
   new §3.1 debt `WeierstrassAnalyticIso` (route 2 of `ArcLoc.lean`, not [AbsTopIII] Cor 2.8, 2.9), and `ψ^NF`
   at `V^arc` is the full poly-isomorphism onto it (nonempty; bijective onto the `D`-parts by Cor 5.3 (ii)). The
   raw output has procession-normalised archimedean log-volumes (normalised by the mono-analytic integral
   structures; the holomorphic/mono-analytic discrepancy of Rem 3.9.1 (ii) is not computed). Still open: the
   vertical arrows at `V^arc`, the archimedean `D-NF`-arrow `D_v → D^⊚`.
   **WP-ARC3 (PR #105):** the vertical arrows at `V^arc` enter the last clause of `thm311_i`
   (`biCoricAll`; they induce `id`/`conj` on `D⊢_w`); the archimedean `D-NF` arrow is `phiNFArcDot` (the
   Weierstrass map, at the `X_v`-level, without `β ∈ Aut_ε(D^⊚)`), and `ψ^NF` lies over it uniquely; the
   discrepancy of Rem 3.9.1 (ii) is computed for one-label packets (`−log π`). Still open: the orbispace
   `C_v`, the other archimedean valuations, multi-label packets.
5. **WP-GFS (PR #126), WP-GFS2 (PR #128): the conjunct `PivGalSurj D v` of `Phase1StripHyp` was false as formalised**
   unless one of the two named inputs `TateLevelGalV`, `FourGonCoverV` fails (`not_pivGalSurj`,
   `not_phase1StripHyp`, proved; §3.2 rows WP-GFS, WP-GFS2). So `Phase1StripHyp D`, hence `Phase1Hyp D`, was
   false and `thm311` was vacuous (modulo these inputs). **Repaired by WP-GALOI (PR #130, §3.2 row WP-GALOI):**
   `PivGalSurj` is now stated for tfg's open-immersion class `galOI` (named debt `GalFibreSurjOI`, not proved,
   no refutation known); the refutation survives only for the former form `PivGalSurjO` (`not_pivGalSurjO`).
   The repair plan of WP-GFS2 was: restrict tfg's `galO` to objects whose model map `j` is an open immersion, show
   (dom) for that class, and move `PivCountable`, `PivGalSurj` and their consumers (`nonempty_fibreIso_V`,
   `hsurj_of_piv`, `exists_fibreAut_app_eq` users) to it.

### 6.x Remaining gaps of the conclusion after WP-PMC2 (WP-GAP, 2026-12-31)

Since #150/#154/#156 the hypothesis `Phase1Hyp` of `thm311` consists only of published statements
(`Plans/Phase1Closure.md` at edc5c01: 19 debts reached). The distance to IUT III Thm. 3.11
(`references/iut3.txt` l.8925–9322) is now in the **conclusion** `Thm311i ∧ Thm311ii ∧ Thm311iii`
(`Plans/Phase1Status.md` §6.1). Ranked by (importance for faithfulness) × (feasibility now); "feasible"
means: from results already proved, or reducible to verbatim published statements.

1. **(i)(b), (ii)(b): the Gaussian element of `Ψ^⊥_LGP` is defined from `D.qroot`, not computed from
   `Π_v`** (l.8964–8990: "`Ψ⊥_LGP(n,◦HT D-Θ±ellNF)_v` of Proposition 3.5, (ii), (c)"; l.9099–9106
   "isomorphisms of splitting monoids `Ψ⊥_FLGP(n,mHT)_v ⥲ Ψ⊥_LGP(n,◦HT)_v`"; Prop. 3.5 (i), (ii)(c),
   l.5832–6000). Importance: high (datum (b) is the only place where theta values enter the
   multiradial representation; today (ii)(b) compares a monoid with its own Kummer image).
   Feasibility: high. WP-PSI5's `exists_thetaGaussRecoveredExt` (the Kummer character of
   `(svSign^{j+1}·(q_v^{(j+1)²})^ℓ)^{−1}` on an open subgroup of `G_{K_v}` is computed from the theta
   class of `Π_v`) and WP-PSI4's `gaussKummer_eval` (that scalar is the value of
   `(κ(svSign)^{j+1}·gaussEt_j^ℓ)^{−1}`, `gaussEt` = the generator of `psiLGP`) are proved, but were
   never conjuncts of `thm311`; their inputs `PivCountable`, `PivGalSurj` (derived from
   `Phase1StripHyp`), `TempDenseV` (derived from these, `tempDenseV_of_piv`) and `ThetaYddCompatV`
   (proved, `thetaYddCompatV`) are now all available under `Phase1Hyp`. **Done by WP-GAP** (step 2,
   below). What stays open after it: only `gaussEt^ℓ` (`X̲_v`, not `X̿_v`), the sign `svSign`
   undetermined, only on `Fix(T) ∩ Fix(μ_{m+1})` at finite level `m` (no uniqueness: `gaussEt` is not
   *determined* by these values), points over a finite extension of `K_v` rather than `(μ−)_Ÿ̈`.
2. **(iii)(c): cyclotomic rigidity `EtThCor219Cyc`, (bv) the limit `lim_N`, (dv) the evaluation
   sections** (l.9220–9240, quote at l.9231–9237: "the projective system of mono-theta environments … Kummer isomorphisms
   and poly-isomorphisms … Proposition 2.1, (ii), (iii) … the second display of Theorem 2.2, (ii)").
   Importance: high (the core of the multiradiality of the theta monoids). Feasibility: low now:
   `EtThCor219Cyc` reduces to `DivLineGenV` (WP-DLA), which since WP-DOV (#161) is proved, with
   `DivLineOrdV` and `DecompOrdV`, from `PivCountable` and `PivGalSurj`; remaining inputs:
   `NikolovSegalLCSClosed`, `DeltaXTwoGenEtV`, `PivCountable`, `PivGalSurj` (plus `TempSlimPiX`
   for the theta class);
   (bv) needs the direct limit over `J ⊆ Π_v` (WP-iii3 has only `J = Π_v`). **Partly done by WP-GAP2**
   (step 3, below): (bv) at the level `J = Π_v` (`∞Ψ^μ_env = kumV(μ(K_v))`, `μ(K_v) ≃* ∞Ψ^μ_env`).
   Still open: the direct limit over `J` (so `Πμ ⊗ Q/Z`), cyclotomic rigidity, (dv).
   **Direct limit on torsion done by WP-GAPJ** (step 5, below): WP-iii3's construction at every level
   `J_L = aug⁻¹(G_L)` (`L/K_v` finite in `Ω`), `∞Ψ^μ_env(J_L) = kum_L(μ(L))` at every level, and
   `lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)` (all roots of unity). Still open: all open `J` (not only the `J_L`),
   `Πμ ⊗ Q/Z` itself (needs cyclotomic rigidity), the limit of the whole `∞Ψ_env` and of its `×μ`-part
   (hence item 3's isomorphism onto `O^{×μ}(G_v)`), cyclotomic rigidity, (dv).
   **Cyclotomic rigidity at the theta class done by WP-CYCR** (step 6, below), as an implication from
   `NikolovSegalLCSClosed`, `TempSlimPiX`, `DeltaXTwoGenEtV` (not in `Phase1Hyp`; bundle `Phase1HypCyc`).
   Still open: `Πμ ⊗ Q/Z` (the pairing at `η̈^Θ` is `ℓ` times an isomorphism; discrete rigidity over `N`
   and the surjectivity of the pairing are not formalised), all open `J`, the whole `∞Ψ_env`, (dv).
   **(dv) at finite level done by WP-DV** (step 10, below). **WP-DV2** (step 11): `θ° ∈ ∞Ψ_env` (`Θ̈(i)` a
   unit), one section for every finite set of levels, invariance under `ker(augV) ∩ Π_Ÿ̲`-conjugation.
   Still open: the limit over `N` (one section for all levels), `Δ^±_v`-independence of the choices,
   all of `G_{K_v}`.
3. **(iii)(c): injectivity of the `×μ`-Kummer map `kumXmuV`** (so that the Kummer poly-isomorphism
   `∞Ψ^{×μ}_env ⥲ Ψ^ss_cns(F⊢_△)^{×μ}_v` exists; Prop. 2.1 (iii), IUT II Prop. 3.4). Importance: medium.
   Feasibility: medium (WP-KUMINJ proved `kumV` injective on `K_v^×`; modulo torsion needs the
   kernel of `kumV` on `O^×` modulo `μ`). **Done by WP-GAP2 at the level `J = Π_v`** (step 3, below):
   `ker kumXmuV = μ(K_v)`, `O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env`. Still open after WP-GAP2: the comparison with
   `Ψ^ss_cns(†F⊢_△)^{×μ}_v = O^{×μ}(G_v)` (built from the abstract `G_v`), i.e. the Kummer poly-isomorphism.
   **Done by WP-GAP3 at the level `J = Π_v`** (step 4, below): an injective Kummer map
   `∞Ψ^{×μ}_env → O^{×μ}(G_v)` with image exactly the lattice `latticeG G_v ⊤` of `G_v`. Still open: the
   isomorphism onto `O^{×μ}(G_v)` (needs the direct limit over `J`, item 2), its group-theoretic
   construction from `Π_v ↠ G_v` (Prop. 2.1 (vi)), the poly-isomorphism.
   **Isomorphism onto `O^{×μ}(G_v)` done by WP-GAP4 over the levels `J_L`** (step 6, below):
   `lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}(G_v)`, extending `κ`. Still open: general open `J`, the group-theoretic
   construction from `Π_v ↠ G_v`, the poly-isomorphism.
4. **(ii)(c): the Frobenioids `F^⊛_MOD ≅ F^⊛_mod` per label `j` and the non-compatibility of the
   "mod" isomorphisms with the log-links** (l.9101–9133, l.9141–9147, Rem. 3.10.1). Importance: medium
   (the "mod" side is how the theta-pilot degree is computed). Feasibility: medium-low (WP-MOD has the
   unlabelled Frobenioids; no labels, no log-link comparison).
5. **(ii)(a), (Ind3): `V^arc` (the surjections "↠") and Prop. 3.9 (iv) beyond product regions**
   (l.9150–9165). Importance: medium. Feasibility: medium (needs `R^ss` and non-product regions).
   **Non-product regions done by WP-GAP5** (step 7, below): every Borel region of tuples of deep units in
   coordinates `Φ`. Still open: `V^arc`, `R^ss`, regions meeting the non-deep units.
   **`V^arc` surjections "↠" done by WP-GAP6, read in `ℂ`** (step 8, below): the closed `π`-ball surjects via
   `exp^[m′]` onto the units where the `m′`-th iterate is defined (all units for `m′ = 1`, `exp(±i)` for
   `m′ = 2`, none for `m′ ≥ 3`), and (1), (2) of Prop. 3.5 (ii)(b) in packet coordinates. Still open: the
   iterates built from the vertical arrows, the Kummer isomorphism at `V^arc`, `R^ss`, the non-deep units.
6. **(i)(b): the multiplicative action of `Ψ⊥_LGP` on `⊗ I^ℚ`** (l.8984–8988, "equipped with a(n)
   [multiplicative] action"). Importance: medium. Feasibility: medium, but easily "by definition";
   needs the packet embedding of the Kummer classes through the inverse Kummer map.
   **Done by WP-GAP7 on the model summands** (step 9, below): the action itself is by construction (inverse
   Kummer map, factor labelled `j+1`), but its faithfulness, its log-volume change
   `−N·(j+1)²·ord_p(q_v)·log p` and "unit ⟺ preserves `(R_I)^∼`" are proved. Still open: the action on the
   mono-analytic packets of `D⊢`-strips, the log-shell integral structure, (Ind2)-equivariance.
7. **(iii)(b): `F⊩_env`** (l.9192–9219). `Kummer.envConj_image` exists (both sides full, `natEnv` by
   construction) but is not a conjunct; adding it would add little content. Low × high.
8. **(iii)(d): `M^⊛_{∞κ}` reconstructed from an abstract `π₁(†D^⊚)`, labels `j`, Kummer classes in
   `lim→_H H¹(H, μ_Ẑ)`** (l.9273–9316). Importance: medium. Feasibility: low.
9. **Structural: all vertices carry the same Hodge theater; the Frobenius-like sides are the
   model's** (§2.1 of `Plans/Phase1Status.md`). Importance: high, feasibility: very low in Phase I.

**Step 2 (WP-GAP): item 1.** New conjunct of `Thm311i` (datum (b)):
`MonoTheta.PsiGaussFromPiV hv j m` for every `v ∈ V^bad`, label `j` and level `m`
(`MonoTheta/PsiGaussPiV.lean`), proved by `MonoTheta.psiGaussFromPiV` from `h.1.pivCountable`,
`h.1.pivGalSurj` (so `Phase1Hyp` is **unchanged**; no new debt, no debts.txt line). It says: on an
open subgroup `Fix(T) ∩ Fix(μ_{m+1})` of `G_{K_v}`, the ratio of the theta class `thetaClassV` of the
genuine `Π_v` at moved evaluation elements labelled `j+1` and `0` equals, for every `K_v`-embedding
`ψ : \bar{ℚ}_p → k̄`, `ψ` of the value at `σ|_{\bar{ℚ}_p}` of the mod-`(m+1)` Kummer class
`(κ(svSign)^{j+1}·gaussEt_j^ℓ)^{−1}`, with `gaussEt` the Gaussian element of `psiLGP` (datum (b')).
Here `svSign = s_v·q_v^{-ℓ}`, built from the theta side's `s_v` and `D.qroot`; by the proved
`kum_sv_zpow_neg_sq` the right-hand side is `κ(s_v^{-(j+1)²})` mod `m+1`, and the link to `gaussEt` is the
proved identity `s_v² = q_v^{2ℓ}` (`qv_eq_qroot_pow`). So this is a comparison of the theta class with
`gaussEt` through that identity (the two constructions are not fully independent), **not** a computation of
`Ψ⊥_LGP` from `Π_v`: `gaussEt` is still defined from `D.qroot` and is not determined by these values. See §3.2 row
WP-GAP.

**Step 3 (WP-GAP2, PR #160): item 2 (bv), at `J = Π_v`, and item 3.** New conjunct
`Kummer.Thm311iiicTorsV hv hY` of `Thm311iii` (`Kummer/Thm311iiicTors.lean`), proved by
`Kummer.thm311iiicTorsV` from `h.1.pivCountable`, `h.1.pivGalSurj` (`Phase1Hyp` **unchanged**; no new
debt). Proved: `∞Ψ^μ_env = kumV(μ(K_v))` and `kumXmuV a = 1 ↔ a ∈ μ(K_v)`; formal given these: the
isomorphisms `μ(K_v) ≃* ∞Ψ^μ_env` and `O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env` given by the Kummer maps. Why
not more of item 2: cyclotomic rigidity still needs `NikolovSegalLCSClosed`, `DeltaXTwoGenEtV`,
`PivCountable`, `PivGalSurj` (plus `TempSlimPiX` for the theta class), since `DivLineGenV`,
`DivLineOrdV` and `DecompOrdV` are proved from `PivCountable`, `PivGalSurj` since WP-DOV (#161);
(dv) needs evaluation sections of the genuine `Π_v` with values in `Π_Ÿ̲` at the fixed base
point `Vv D v`, which `MonoTheta/EvalSectionV.lean` does not provide (its `evalSecV` is a section for an
arbitrary rational point, not shown to lie over an evaluation point or in `Π_Ÿ̲`; the evaluation points
exist over `K_v` only at finite levels, WP-PSI5); the full (bv) needs `∞Ψ_env` over all open `J ⊆ Π_v`.
See §3.2 row WP-GAP2.

**Step 4 (WP-GAP3, PR #162): item 3, the comparison with `O^{×μ}(G_v)`, at `J = Π_v`.** Choice: the
highest-ranked item not addressed by WP-GAP/WP-GAP2 is item 2's direct limit over `J`; it needs WP-iii3's
whole construction (`Π_Ÿ̲ ∩ J`, the augmentation to `G_{K_J}`, Kummer classes of `K_J`, the theta classes
restricted to `J`) at every open `J ⊆ Π_v`, which is not feasible in one package. The remaining part of
item 3 (medium importance, feasible from proved results) was taken instead. New conjunct
`Kummer.Thm311iiicCnsV hv hY` of `Thm311iii` (`Kummer/Thm311iiicCns.lean`), proved by
`Kummer.thm311iiicCnsV` from `h.1.pivCountable`, `h.1.pivGalSurj` (`Phase1Hyp` **unchanged**; no new
debt). It says: there is `κ : ∞Ψ^{×μ}_env → O^{×μ}(G_v)` with `κ (kumXmuV a) = kumUnits v [ι a]` (by
definition; this determines `κ`), `κ` injective (proved), `range κ = latticeG G_v ⊤` (proved; the image of
`O^×(G_v)`, built from `G_v` alone; from WP-A1's local class field theory and Galois descent), and the
image fixed by the inner automorphisms of `G_v` (formal). This is the final upper horizontal arrow
`∞Ψ_env(†D>)^{×μ}_v ⥲ Ψ^ss_cns(†D⊢_△)^{×μ}_v` of the diagram of IUT III Thm. 2.2 (ii) (l.3702–3732)
**at the level `J = Π_v` only**, built through the field `K_v` and the chosen `ι : K_v → \bar{ℚ}_p`
(not by the group-theoretic algorithm of Prop. 2.1 (vi); `G_{K_v}` of the Galois presentation of `Π_v` is
not compared with `G_v`), one map (not the poly-isomorphism). See §3.2 row WP-GAP3.

**Step 5 (WP-GAPJ, PR #164): item 2, the direct limit over `J`, on torsion.** WP-iii3's construction is
made generic in the level (`MonoTheta/KummerLevel.lean`): for `L/k` integral in `Ω`, `G_L ⊆ G_k` (the
automorphisms of `k̄` fixing `L`) `≃* Gal(k̄_L/L)` (`resLEquiv`; `k̄_L = k̄` as sets), `J_L = aug⁻¹(G_L)`,
`augL : J_L → G_L`, `Π_Ÿ ∩ J_L`, restriction of classes along morphisms of settings (`clsMapOf`), the
Kummer map `kum_L` of `L` (WP-iii3's `kumHom` for `L`), `O^×_L` (units integral with their inverses over
`O`), `∞θ` restricted, `∞Ψ_env(J_L) = envOf (kum_L(O^×_L)) (∞θ|_{J_L})`, transitions `J_L ⊇ J_{L'}`,
and Mathlib's `DirectLimit` of the torsion subgroups over the finite `L/k` in `Ω`. New conjunct
`Kummer.Thm311iiicLimV hv hY` of `Thm311iii` (`Kummer/Thm311iiicLim.lean`), proved by
`Kummer.thm311iiicLimV` from `h.1.pivCountable`, `h.1.pivGalSurj` (`Phase1Hyp` **unchanged**; no new
debt). **Proved:** at every level `∞Ψ^μ_env(J_L) = kum_L(μ(L))` and `kum_L` injective (the two `J = Π_v`
arguments restrict: geometric elements lie in every `J_L`, so WP-F2's geometric nontriviality holds at
`J_L`; `aug(Π_Ÿ̲ ∩ J_L) = aug(Π_Ÿ̲) ∩ G_L` has finite index in `G_L`, so WP-KUMINJ's `kumHom_injective`
applies to `L`); the restrictions `Π_v ⊇ J_L ⊇ J_{L'}` send Kummer classes to Kummer classes and
torsion to torsion; `lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)`, the class of `kum_L ζ` going to `ζ` (every root of
unity lies in the finite extension `K_v(ζ)`). **By construction:** `∞θ(J_L)` is the restriction of
`∞θ_env`. **Not:** all open `J` (only the `J_L`, which contain `ker aug`; a general `J` is contained in
`J_{K_J}`, the comparison is not formalised); `Πμ ⊗ Q/Z` (the source is `μ(Ω)`; the identification
`Πμ ⊗ Q/Z ≅ μ_∞` is cyclotomic rigidity, debt `EtThCor219Cyc`); the direct limit of the whole monoids and
of the `×μ`-parts, hence the extension of WP-GAP3's `κ` to an isomorphism onto `O^{×μ}(G_v)` (would need
the level-`L` analogue of WP-GAP3's lattice computation for the open subgroups of `G_v`, through an
extension of `ι` to `k̄ → \bar{ℚ}_p`). See §3.2 row WP-GAPJ.

**Step 6 (WP-GAP4, PR #165): item 3, the isomorphism onto `O^{×μ}(G_v)`, over the levels `J_L`.** Choice:
item 3's remaining isomorphism was named by WP-GAP3 and WP-GAPJ as the next step and is feasible from proved
results (items 4–8 rank lower or are "by definition" risks, item 6; item 2's cyclotomic rigidity is not
feasible). New conjunct `Kummer.Thm311iiicXmuLimV hv hY` of `Thm311iii` (`Kummer/Thm311iiicXmuLim.lean`),
proved by `Kummer.thm311iiicXmuLimV` from `h.1.pivCountable`, `h.1.pivGalSurj` (`Phase1Hyp` **unchanged**; no
new debt). **Proved:** at every level `J_L` the `×μ`-Kummer map `O^×_L → ∞Ψ^{×μ}_env(J_L)` is surjective with
kernel `μ(L)`; for a chosen `τ : k̄ ≅ \bar{ℚ}_p` extending `ι`, an isomorphism
`Λ : lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}(G_v)` (Mathlib `DirectLimit`; surjectivity from: norm-one units of
`\bar{ℚ}_p` are, through `τ`, units integral over `O_{K_v}` in finite `L/K_v`), agreeing with WP-GAP3's `κ`
on the restrictions of `∞Ψ^{×μ}_env`. **By definition:** `Λ [kumXmuL a] = [τ a]` (under `oxMuGalEquiv`).
**Not:** general open `J`; group-theoretic (Prop. 2.1 (vi)); the poly-isomorphism; `Λ` depends on `τ`. See
§3.2 row WP-GAP4.
**Step 6 (WP-CYCR, PR #166): item 2, cyclotomic rigidity at the theta class.** Since WP-DOV (#161),
`MonoTheta.etThCor219Cyc_thetaClassV_of_pi` proves `EtThCor219Cyc hv N (thetaClassV hv N hY)` ([EtTh]
Cor. 2.19 (i)) for every `N` from `ThetaYddCompatV` (proved), `PivCountable`, `PivGalSurj` (from
`Phase1Hyp`) and three further inputs: `TempSlimPiX` at `X̲_v` ([SemiAnbd] Ex. 3.10; published),
`NikolovSegalLCSClosed.{0}` (Nikolov–Segal 2007; published, checked against the abstract only) and
`DeltaXTwoGenEtV D v` ([SGA1] XIII 2.12; **published only modulo an unformalised identification**, so
not verbatim). New conjunct `Kummer.Thm311iiicCycV hv hY` of `Thm311iii` (`Kummer/Thm311iiicCyc.lean`):
the implication from the three inputs at `v` to the cyclotomic rigidity for all `N`, proved by
`Kummer.thm311iiicCycV` from `h.1.pivCountable`, `h.1.pivGalSurj`. `Phase1Hyp` is **unchanged**; the
three inputs are bundled as `Phase1HypCyc D` (new debts.txt line `Phase1HypCyc`, a bundle of existing
lines, like `Phase1Hyp`), and `thm311_cyc` gives the conclusion under `Phase1Hyp D ∧ Phase1HypCyc D`.
Chosen over adding them to `Phase1Hyp` because of the non-verbatim `DeltaXTwoGenEtV` (see §3.2 row
WP-CYCR). **Not done (part (3) of the package):** the upgrade of WP-GAPJ's torsion limit from `μ(Ω)` to
`Πμ ⊗ Q/Z`, or any relation of the Kummer classes' `μ` with a cyclotome of `Π_v`: at the inserted class
`η̈^Θ` (not its `ℓ`-th root; model caveat of `EtThCor219Cyc`) the rigidity pairing `l·Δ_Θ ⊗ ℤ/N → μ_N` is
`ℓ` times an isomorphism (degenerate for `ℓ ∣ N`), and for `ℓ ∤ N` its surjectivity (Weil pairing) and the
compatibility over `N` (discrete rigidity, [EtTh] Cor. 2.19 (ii)) are not formalised.

**Step 7 (WP-GAP5, PR #167): item 5, Prop. 3.9 (iv)(b) beyond product regions.** Choice: items 1–3 are taken
by WP-GAP–WP-GAP4 (and cyclotomic rigidity by the concurrent WP-CYCR); item 4 (Frobenioids `F^⊛_MOD` per
label, the non-compatibility of `M_mod` with the log-links) needs labelled Frobenioids that do not exist
(feasibility medium-low); item 5's non-product part is feasible from proved results and gives proved content;
items 6, 7 risk "by definition" conjuncts, item 8 is infeasible now; (dv) needs evaluation sections in `Π_Ÿ̲`
over the evaluation points, which `EvalSectionV.lean` does not provide. New conjunct (the last, (ii).17)
`Kummer.thm311_ii_a_packetLogLinkBorel` of `Thm311ii` (`Kummer/PacketLogLinkBorel.lean`), proved **without
any input from `Phase1Hyp`** (`Phase1Hyp` **unchanged**; no new debt). **Proved:** for every `ℚ_p`-linear
`Φ : K_v^σ ≅ ⊗_t K_{c t}` and every Borel set `B` of `σ`-tuples of deep units of `K_v`, the log-link maps the
coordinates of `B` to `ι ∘ log`, and the packet log-volumes of the Kummer images of regions with summand
projections `Φ(Log B)`, `Φ(B)` agree; WP-P39b's (ii).6 is `B = ∏ A_i`. Content: a coordinatewise isometry of
balls preserves the product Haar measure of every Borel subset (`LogLink.measure_pi_image_of_isometryOn`).
**Not:** distinguishing the vertices (the `V^non` log-link does not depend on the strip, by definition);
canonical coordinates (`Φ` is quantified); regions meeting the non-deep units; `R^ss`; `V^arc`. See §3.2 row
WP-GAP5.

**Step 8 (WP-GAP6): item 5, the surjections "↠" of (Ind3) at `V^arc` (Prop. 3.5 (ii)(b)).** Choice: items 1–3
and item 5's non-product part are taken (WP-GAP–WP-GAP5, WP-CYCR); item 4 needs labelled Frobenioids that do
not exist; items 6, 7 risk "by definition" conjuncts; item 8 and (dv) are infeasible now (see step 7). Item 5's
`V^arc` part is feasible from proved results. New conjunct (the last, (ii).18) `Kummer.ArcUpperSemiArc D n` of
`Thm311ii` (`Kummer/ArcUpperSemi.lean`), proved by `Kummer.arcUpperSemiArc` **without any input from
`Phase1Hyp`** (`Phase1Hyp` **unchanged**; no new debt). **Proved:** reading the archimedean log-link in `ℂ`
(Def. 1.1 (ii): `exp` is the universal covering; through WP-MR26's `kummerRead`) and its `m′`-th iterate as a
correspondence that only concerns units (`ArcChain`), the closed ball of radius `π` contains a subset that
`exp^[m′]` maps **onto** the units `arcIterDom m′` on which the iterate is defined, for every `m′ ≥ 1` (also at
the Kummer readings of the units of the column's strips); `arcIterDom 1` is the unit circle,
`arcIterDom 2 = {exp(±i)}`, `arcIterDom m′ = ∅` for `m′ ≥ 3` (the clause is vacuous there); (1), (2) of Prop.
3.5 (ii)(b) in the coordinates of the genuine archimedean packets of `Prc(n,∘D⊢_T)` (tensor-norm computation).
**Not:** iterates built from the vertical arrows (universal covering of the units of `A_{†D_v}` not
constructed); the Kummer isomorphism at `V^arc` from the `F`-strips to the packets; anything distinguishing the
vertices. See §3.2 row WP-GAP6.

**Step 9 (WP-GAP7, PR #170): item 6, the multiplicative action of `Ψ⊥_LGP` on the packets.** Choice, with
the earlier judgements re-examined: item 4 (labelled `F^⊛_MOD,j ≅ F^⊛_mod,j`, the non-compatibility of `M_mod`
with the log-links) — labelled copies of WP-MOD's Frobenioids would hold by definition (the labels index
identical data), and the non-compatibility of Rem. 3.10.1 is a statement that distinguishes vertices, which
the model cannot do (item 9): infeasible now beyond copying, **confirmed**. Item 7 (`F⊩_env`): both sides of
`Kummer.envConj_image` are full and `natEnv` is by construction: **confirmed** by-definition risk. Item 8:
needs the group-theoretic reconstruction from an abstract `π₁(†D^⊚)`: **confirmed** infeasible. (dv): the
evaluation points are rational only over finite `K'/K_v` (WP-PSI5), so evaluation sections would be
homomorphisms `G_L → Π_v` at the levels `J_L` of WP-GAPJ; combining WP-B2c's `tempPointSection` with
WP-GAPJ's levels is a plausible next package, but the base point of those sections is not `Vv D v` (WP-B2c gap
(1)), which is where the work lies; not attempted here. Item 6 was judged a by-definition risk: the action
itself is indeed by construction (it is the paper's "regard via the natural poly-isomorphisms as a subset"),
but its faithfulness, its effect on log-volumes and the characterisation of the units are proved facts that
do not hold by definition, and the volume change by `q_v^{j²}` is the quantity that enters Cor. 3.12.
New conjunct (the last, (i).5) `∀ p j c, Kummer.PsiLGPActV j c` of `Thm311i` (`Kummer/PsiLGPAction.lean`),
proved by `Kummer.psiLGPActV` **without any input from `Phase1Hyp`** (`Phase1Hyp` **unchanged**; no new debt;
no debts.txt count changed). **By construction:** `Kummer.psiLGPAct j c`, the `j`-th component of
`y ∈ Ψ⊥_LGP(v)` read in `K_v^×` through `PsiLGP.psiLGPEquiv.symm`, in the factor labelled `j+1` of the summand
`⊗_t K_{c t}` of the capsule `S±_{j+2}` (`v = c (j+1)`). **Proved** (`v ∈ V^bad`): faithful; for
`y = κ(ζ)·γ^N`, `μ^log(y·X) = μ^log(X) − N·(j+1)²·ord_p(q_v)·log p` for every region `X` of positive finite
measure; `ord_p(q_v) > 0`; `y` is a unit iff it preserves `(R_I)^∼`. **Not:** the mono-analytic packets of
`D⊢`-strips (model summands), the log-shell integral structure, (Ind2)-equivariance, `Ψ⊥_LGP` from `Π_v`.
See §3.2 row WP-GAP7.

**Step 10 (WP-DV, PR #177): item 2, (dv) at finite level.** Choice: (dv) was named by WP-GAP2, WP-GAP5–7 as
infeasible because `EvalSectionV.lean`'s `evalSecV` is a section for an arbitrary `K_v`-rational point,
not over an evaluation point, not into `Π_Ÿ̲`, while the evaluation points are rational only over finite
`K'/K_v`. WP-DV combines (a) a section of a place over a **non-rational** point, defined on the image
of its decomposition group (`TempPlaceSection.lean`, the rationality hypothesis of WP-B2c's
`tempPointSection` dropped), (b) WP-PSI4's adapted change of base point to `Vv D v` and (c) WP-PSI5's
places over the `K'`-points of the evaluation points, into a **homomorphic** zero-labelled evaluation
section `Fix(T) →* Π_Ÿ̲ ⊆ Π_v` (`MonoTheta.exists_evalSecPl`, `MonoTheta.evalSecZeroExtG_holds`). New
conjunct (the last of the `V^bad` part of `Thm311iii`) `Kummer.Thm311iiicDvV hv hY`, proved by
`Kummer.thm311iiicDvV` from `h.1.pivCountable`, `h.1.pivGalSurj` (`Phase1Hyp` **unchanged**; no new
debt; no debts.txt count changed). Content, labels and gaps: §3.2 row WP-DV.

**Step 11 (WP-DV2, PR #178): item 2, (dv) beyond one level.** Of WP-DV's four gaps, (D) turned out
elementary: `Θ̈(i) = i·θ(1)` and `θ(1) = 2 + (terms of norm ≤ ‖q‖)`, a unit since `‖2‖ = 1` at `V^bad`; so
`θ° ∈ ∞Ψ_env`. (A) in full (a single section for all `N`) is not reachable with WP-PSI4's adapted changes
of base point (each fixes a finite set depending on the level); proved instead: restrictions are
compatible in `N`, so WP-DV's section at level `∏ F` works for every level in a finite set `F`. (B):
only conjugation by geometric elements of `Π_Ÿ̲` (cocycle identity). (C) untouched. New conjunct
`Kummer.Thm311iiicDv2V hv hY`, proved by `Kummer.thm311iiicDv2V` from `h.1.pivCountable`,
`h.1.pivGalSurj` (`Phase1Hyp` **unchanged**; no new debt; no debts.txt count changed). Content, labels and
gaps: §3.2 row WP-DV2.

