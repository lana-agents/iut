# IUT III Thm 3.11 (MR30) — status refresh, 2026-12-11 (version 5: MR12–MR30 detail and the repo survey are still pending)

Base: iut `upstream/main` = `a6f2bed` (2026-12-06). There are 358 commits since the roadmap (2026-10-16), and `Iut/` has ~232 k lines.
Sections for MR12–MR30, the dependency repos and the next wave will follow in the next commit.

## 1. Milestones MR0–MR11

| MR | status | evidence | left | size left |
|---|---|---|---|---|
| MR0 spec, lint | **done** | `Multiradial/Spec.lean` (`Ind12Action` l.141, `MRRep` l.159); `scripts/shell_lint.sh --ratchet` in `.orchestra/validation.sh:61` | none (at MR30: allowlist without shell/statement entries) | 0 |
| MR1 Θ-data | **partial** | 95ca8e7 (`decomp := decompGroup`, `decomp_eq`; shells #6, #38 gone); 3d1f3f8 (`CoreOfJ.lean`, `thetaDataOfJ`: #39 reduced to a condition on j) | **#37** `Anabelian/Local.lean:52` `IsThetaRootModel := IsTypeOneZModPM` still present; `IsThetaRootModel_iff_EtTh` missing (needs `Δ^ell ≅ E[ℓ]` and `Π^tp ↠ ℤ`, i.e. MR13/MR14) | 2–3 k / 2–3 sessions |
| MR2 π₁ | partial (in pi1/oka) | iut uses pi1 ed24c6c (`Cusp/SurfacePi1.lean`) | see §dependency repos | — |
| MR3 weights | partial / mostly missing | b4f3e57 (Lemma 4.5 (v) consumer) | shell #35 `Cusp/Weights.lean` `IsQCyclotomic` hypotheses; Cor 1.10 (c) blocked | see repos |
| MR4 LCFT | partial | iut uses `artin_transfer`, `artin_naturality`, `h2ZHatOneEquiv` | #43 duality shells live only in LCFT; iut does not need them as built | — |
| MR5 Kummer | partial | CKT 1d5194f | Prop 1.6 (ii) (K4, `J^d`) | — |
| MR6 p-adic Hodge | **not started** (padic-hodge repo exists, last push 2026-10-19; not pinned) | — | everything | 150–400 k |
| MR7 [LocAn] | not started (existence half) | uniqueness `relIsomDGC_unique_padic` in curves-jacobian | `hDGC : RelIsomDGC.Exists` (belyi `Anabelian/LocAn.lean:305`) is passed as an argument ~326 times in `Reconstruction/Thm19/*`, `Cusp/*` | 60–150 k |
| MR8 Belyi cusp | **iut side done modulo MR7** | 3742d75 (shell #34 removed), 171522b, fbfa466 | local version `BelyiCuspSpecLoc` over K/ℚ_p (generalise cj `GaloisBelyiInput` `Cusp/Cor37b.lean:164` from `[NumberField]` to `[IsSlimGk]`) | 1–2 k / 2–3 sessions |
| MR9 AbsTopIII 1.9 / 1.10 | **partial, large progress** (120 commits; ~51 k lines in `Reconstruction/`) | `Thm19/RecFunctionField.lean:103,117` `recFunctionField`, `recFunctionFieldEquiv`; 2f72fc0 (`hEl`); 51cd1a5 (`CvLine`, κ-coric) | debts `hDGC` (MR7), `hEl` ([AbsTopI] Thm 1.7 (iii)), `PFixedLift`, Cor 1.10 (c) (MR3), K4; **R8b step 3**: local `RecTripleIso` along `Aut(Π_v)`; instance `IsTorallyKummerFaithful` for `completionAt` | 3–6 k / 5–10 sessions |
| MR10 Aut-holomorphic | partial (paused since 2026-10-25) | `Iut/AutHolomorphic/` ~9 k lines; be269cb, f357df2 | T7 (cores, `E → H` for general X; Cor 2.7 (a)), co-holomorphicisations, `A_p` via frames; shells #18, #22 | 6–12 k / 6–10 sessions |
| MR11 log-shells | **done** | `Reconstruction/Local/LogShellMono.lean`, `UnitBall.lean` (#36 gone) | naturality of `h1ZHatGAbEquiv` possibly open | ~0 |

Decisions the MR9 lead has to make (z4 hand-off, `Plans/MR9Plan.md` end):
1. widen `hDGC` to sub-p-adic fields (recommended), or add a separate debt `BelyiCuspSpecLoc`;
2. when to start the `completionAt` local-field instance.

## 1b. Milestones MR12–MR30

Size left is in k lines / agent sessions.

| MR | status | evidence | left | size left |
|---|---|---|---|---|
| MR12 GEA | not on the iut side; in formal-schemes (see §5) | iut only uses tfg's `Estranged`/`TateWildFin` | GEA, `Π^tp ↪ Π̂` | see §5 |
| MR13 tempered anabelian | **partial** (mostly in tfg) | `Reconstruction/Cusp/RouteB{Level,Vertex,Tate}.lean`; a6f2bed, 08d99cd, b80e5d8 | `IsTateLevel` at every level, B1 (`Δ ≃ Π^Σ_{1,1}`), the tfg `TateS6` shells, `FISlim`, `VerticialTempSlim`, `Estranged`; Thm 1.6 rigidity | iut 1–3 k / 2–3; tfg: see §5 |
| MR14 étale theta | **mostly done** for the Tate curve | 6a28cf2 (#30 removed), `thetaClassTemp`, `exists_etaleThetaSystem`; C1 is discharged at every level (e638209) but still a binder `hC1` in existentials (`ThetaSystem.lean:490`) | `CuspInertiaWeil` (`hG5`, `ThetaProp13.lean:278`); Thm 1.6, Thm 1.10, Cor 2.19 (iii), Prop 1.8 (need MR13) | 3–6 k / 3–5 |
| MR15 mono-theta | **partial, advanced** | `EtaleTheta/Env/*`; 34206d6; Cor 2.18 (i), (iii), (iv) and 2.19 (i), (ii) for the Tate-curve environments | `FISlim`, `CuspInertiaWeil`, Cor 2.19 (iii), Cor 2.9 (cusp labels, for MR22), Cor 2.18 (ii) | 3–6 k / 4–6 |
| MR16 FrdI | **done for the types IUT uses** | `Thm34*.lean`, `GaloisSlim.lean:247`, `Tempered/Thm34Temp.lean:598` | `PreservesBase` for the tempered `Π_v` needs `OrbitObj.isSlim` for temp-slim groups (MR13); shell #33 not formally retired | 1–3 k / 2 |
| MR17 p-adic/arch Frobenioids | **essentially done** | `Thm24iiPfMain.lean` (FrdII Thm 2.4 (i), (ii) for `C_v`), `Frobenioid/Angular/`; 3a6de54, e44ae06 | optional: drop `N ⊆ H`; bundle as `kummer_categoryTheoretic` | 0–1 k / 1 |
| MR18 tempered Frobenioids | **partial, large** (~15 k in `Frobenioid/Tempered/`) | [EtTh] Thm 4.4, Prop 5.5, Thm 5.6, 5.10 (ii)/(iii), Cor 5.12; T10: `TempSlotModel.lean:223`, `PivTate.lean`, `PivTateFrob.lean` (b4a9966) | `TempAutLift` (`TempSlotModel.lean:177`), `CuspDecompFix` (`EllTate.lean:421`), the analytic field `𝕂` is a parameter of `tempFrobV`, `T` not yet `tempFrobV`, Thm 5.10 as one theorem | 5–10 k / 6–10 |
| MR19 global Frobenioids, κ-coric | **half done** (global half) | `Global*`, `HodgeTheater/FStar*`, `DStar*`; f7ed1cc, f5c6959; κ-coric subsets 51cd1a5 | κ-coric structure on the genuine `Π_v` (= MR9 R8b step 3 + `PFixedLift`); `ρΘ_v` at `V^bad`; `M_mod` | 2–4 k / 3–5 |
| MR20 prime-strips | **mostly done** at `V^non` and `V^arc` | `Multiradial/PrimeStrip/*`; a58c38e (T8), 9f482eb; shells #5–#7 removed | H3 `PiToGQuotient` (argument at `Cor53Bij.lean:90`, `MonoAn.lean:309`, `VdashRes.lean:600`; needs the homotopy sequence at the canonical base point), H4 (`C_v` at `V^bad`), H5 (archimedean lattice, MR10), H7 (`LocalToGlobal.lean:24`), `PivCountable` | 1–3 k / 3–4 |
| MR21 Cor 5.3 | **mostly done** at strip level | Cor 5.3 (ii), (iii) over all of V (`Cor53Bij`, `ArcRigid`, `Cor53Vdash`), Cor 5.6 (i) (`ThetaHT.lean`); 7e16f22, e5fdd26 | `KummerLift` (reduced to `DeltaCharacteristic` + H3), `PFixedLift`/`TauLift` (`VdashRes.lean:312,340`), `TempSlot.Cor53iv`, Cor 5.6 (ii), (iii); shell #20 | 2–4 k / 3–6 |
| MR22 Hodge theaters | **partial** (~7.8 k in `Multiradial/Theater/`) | T1–T3, T5, T6 (`AutCK`, `SemilinearCusp`); 821d7bc, 7fe1f38 | `ThetaPmEllNFHT` still independent fields (#9), labels as data (#10); T7/T8 `PolyConj.exists_iso` WIP not on main (a143d6a); Props 4.7–4.11, 6.5–6.9, Cor 4.12, 6.10, 6.12 | 8–15 k / 10–15 |
| MR23 mono-theta in theaters | **not started** | only the model `MonoThetaKummer` (#25) | IUT II Prop 1.1–1.5, Cor 1.10–1.12; Prop 1.1–1.5 need only MR15+MR18 | 8–15 k / 8–12 |
| MR24 Gaussian monoids | **not started** | model `ThetaLink/Gauss.lean` | IUT II §2–4 | 15–30 k / 15–25 |
| MR25 Θ-links | not started | shells #12, #13 | uses `FRlfBlack` strips | 4–8 k / 4–8 |
| MR26 log-links | not started (genuine) | model `LogLink/*`; genuine `PrimeStrip/Mu.lean`; MR11 done | `logLink` on `FStrip` (IUT III Def 1.1, Prop 1.2) | 5–10 k / 6–10 |
| MR27 log-theta lattice | not started | `LogLink/Lattice.lean` (#17) | IUT III Thm 1.5 | 3–6 k / 4–6 |
| MR28 IUT III §2 (Thm 2.2) | not started | — | the hardest unmet step | 10–20 k / 12–20 |
| MR29 IUT III §3 (Props 3.2–3.10) | not started (genuine) | `Concrete/*`, `Arakelov/*` reusable | shells #3, #13, #14, #19, #23, #45 | 10–20 k / 12–20 |
| MR30 Thm 3.11 | not started | `Multiradial/Spec.lean` (MR0); no `Main.lean` | `alg`, `thm311_i/ii/iii`, empty `shell`/`statement` allowlist | 6–12 k / 8–12 |

**Total remaining IUT-specific (iut):** roughly 100–190 k lines, or 130–200 sessions. MR23–MR30 account for ~70–130 k of that. MR6/MR7 come on top (see §5).

## 3. Critical path today

**MR6/MR7 → (`hDGC`) → MR9 R8b step 3 → MR21 `PFixedLift` → MR22 → MR23 → MR24 → MR25 → MR27 → MR28 → MR29 → MR30.**

- If Phase I is accepted (§8.3: `RelIsomDGC.Exists` as the one classical hypothesis), MR6/MR7 drop off the path. The IUT spine is then **MR9 (R8b) → MR21 → MR22 → MR23/MR24 → … → MR30**. Of that spine, MR23–MR30 (~100–200 k lines) are entirely unstarted on genuine objects. That is now the bulk of the remaining IUT-specific work.
- **Unblocked right now:**
  - MR9 R8b prerequisites (W1, W2);
  - MR22 labels (W3);
  - MR18 T10 (W5);
  - MR13 tfg shells (W6);
  - MR1 (W8);
  - MR10 T7;
  - MR6 (padic-hodge);
  - and the *construction* parts of MR23 (mono-theta environments in theaters: MR15 is far enough) and MR24 (Gaussian monoids over the MR20 prime-strips).

## 2. Current shell list (HEAD a6f2bed)

### 2a. Allowlist entries tagged `shell` (32: 28 in iut, 4 in tfg)
These must disappear by MR30. Paths are relative to `Iut/`.

| entry | file:line | stands for | §5 # | removed by |
|---|---|---|---|---|
| `Wall.EtaAlg.{side_nonempty, ind12_acts_on_S, etUnitOnly, realisation}` | `Wall/EtaAlg.lean:96` | (Ind1/2) and the realisation of 3.11 (ii) as inputs | 1 | MR30 (superseded by the constructed algorithm) |
| `Wall.Scaling.good` | `Wall/Scaling.lean:126` | the scaling is trivial at good primes (Wall model) | (3/45) | MR29/MR30 |
| `Wall.ValBPS.{finrank_eq_one, pilot_ne_zero, localPilot_ne_zero, Iso.map_localPilot}` | `Wall/BPS.lean:175` | an abstract real line with pilots | 4 | MR20, MR25 |
| `Wall.EtUnitBPS.iso_model` | `Wall/BPS.lean:136` | Θ-pilot / étale-unit iso to the model | 4 | MR25 |
| `HodgeTheater.DThetaPmEllNFHT.{γ₀_apply, Iso.glue}` | `HodgeTheater/HodgeTheater.lean:56,84` | labels as data (a chosen torsor iso) | 10 | MR22 (+MR15) |
| `LocalThetaData.bad_theta_model` | `Cor312/ThetaData/LocalConditions.lean:191` | `IsThetaRootModel` stand-in at `V^bad` | 37 | MR1 |
| `ThetaLink.LinkedChain.logShell` | `ThetaLink/Wall.lean:198` | `∀ n, LogShellCompat D (kum n)` | 14 | MR29 |
| `LogLink.LocalLogLink.{cont, cont_symm}` | `LogLink/Local.lean:150` | log-link as `φ : k ≃+* k` | 15 | MR26 |
| `LogLink.LogColumn.{kum_cont, kum_cont_symm}` | `LogLink/Column.lean:59` | Kummer isos as data | 16 | MR26, MR27 |
| `LogLink.ArchLogLink.cont`, `ArchColumn.kum_cont` | `LogLink/Arch.lean:128,169` | ℂ in place of Aut-holomorphic spaces | 18 | MR10, MR26 |
| `LogLink.LatticeKummer.unit` | `LogLink/Kummer.lean:248` | Kummer isos are unit-induced | 19 | MR29, MR30 |
| `LogLink.AnabelianKummer.anab`, `GalKummer.gal` | `LogLink/GalKummer.lean:362,369` | "Kummer identifications are scalings" | 20 | MR21, MR30 |
| `LogLink.FullGalKummer.gal` | `LogLink/GalKummerAll.lean:544` | archimedean radial normalisation | 22 | MR10, MR26 |
| `LogLink.LGPColumn.{strict, kum_gen}`, `LGPLattice.kum_gen` | `LogLink/Split.lean:303`, `LogLink/Thm311LGP.lean:93` | strict generators fixed by Kummer | 23 | MR28, MR29 |
| `Reconstruction.CuspData.Iso.map_inertia` | `Reconstruction/Cusp/Belyi.lean:50` | residue of #34 (genuine data exists in `Cusp/BelyiSpec.lean:84`) | 34 | MR8/MR9 (likely removable now) |
| tfg `SemistableReduction.TateS6.CovData.{hunr₀, hunr₁}` | tfg `SemistableReduction/TateS6Cov.lean:113,115` | unramified residues (A1) of the Tate covers | new (MR13 step 7) | MR13 |
| tfg `TateS6.CovRational.{cusp, node}` | tfg `SemistableReduction/TateS6Datum.lean:167–168` | rationality of nodes and cusps (R1) | new | MR13 |

### 2b. Allowlist entries tagged `statement` (60)
These are Prop structures that state Thm 3.11 about the model. MR30 replaces them.
- `LogLink.Thm311` at `LogLink/Thm311.lean:141`
- `Thm311LGP` at `LogLink/Thm311LGP.lean:126`
- `Thm15v` and `Thm311iii` at `LogLink/Thm311Rest.lean:529,567`
- `WallEquiv.NonDerivable.Thm311Package` (34 fields) at `WallEquiv/NonDerivable.lean:118`. This one is kept as a meta-result.

### 2c. Hypotheses passed as theorem arguments (the lint does NOT see these)
These are the real debts.

| name | where | stands for | removed by | uses |
|---|---|---|---|---|
| `hDGC : RelIsomDGC.Exists k` | `Reconstruction/Thm19/*`, `Cusp/*` (e.g. `Thm19/DecompIso.lean:322,339`); defined in belyi `Anabelian/LocAn.lean:305` | existence half of the rel-isom-DGC ([LocAn] Thm A) | **MR7** | 326 lines / 29 files |
| `hEl : IsVeryElastic (GalG (Fmod D) D.Fbar)` | `HodgeTheater/DStarConj.lean:445…`, `DStarCKu.lean:183…`, `Multiradial/Theater/AutCK.lean` | [AbsTopI] Thm 1.7 (iii) for `F_mod` | MR9 | 37 / 5 files |
| `hAbs` (`CKStrictSemiAbs`, `CKSemiAbsConj`) | `HodgeTheater/DStarDescent.lean:251–420` | [AbsTopIII] absoluteness (generic form; `_of_strict` versions take `hEl`) | MR9 | 16 |
| `LevelsDominated` (C1) | `EtaleTheta/ThetaTemperedClass.lean:155` | `Π^tp_Ÿ ≤ Π^tp_{Ÿ'_N}` (2N-gon Tate models) | MR14/MR13 | 55 / 13 files |
| `FISlim` (`hPY`) | `EtaleTheta/Env/Envelope.lean:253`, `Env/CycRigidity.lean:402…` | finite-index slimness of `Π^tp_Y` | MR13 (tfg `TempSlim.centralizer_eq_bot_of_denseRange` + GEA) | 61 / 14 files |
| `CuspDecompFix` | `Frobenioid/Tempered/EllTate.lean:421` | CuspSet = geometric cusps | MR18 | 14 |
| `ActCompat` | `Frobenioid/Tempered/EllB.lean:72` | discharged for the genuine actions (`actCompat_galDeck`); generic form only | MR18 | 26 |
| `PreservesBase`, `PreservesFrobeniusStructure` | `Frobenioid/Theoreticity.lean:64,76` | FrdI Thm 3.4; proved for slim Galois bases (`Thm34Base.lean:430`), not for `Π_v` | MR16 + MR13 | 21 / 22 |
| `TempSlot.Cor53iv`, `TempAutLift` | `HodgeTheater/ThetaHT.lean:172,188`; `HodgeTheater/TempSlotModel.lean:177` | IUT I Cor 5.3 (iv) at `V^bad`; lifting of `Aut(Π_v)` to `F_v` | MR18 T10 / MR21 | 25 |
| `KummerLift D v` | `Multiradial/PrimeStrip/Cor53.lean:64` | [AbsTopIII] Prop 3.2 (iv) (discharged for `Π_v` in `KummerLiftPf.lean`) | MR21 | 18 |
| `DeltaCharacteristic D v` | `Multiradial/PrimeStrip/MonoAn.lean:317` | [AbsAnab] Lemma 1.3.8 for `Π_v` (**text not available**) | MR13/MR2 | 27 |
| `TempRecon` / `PivCountable` (`hctbl`) | `Multiradial/PrimeStrip/MonoAn.lean:323`, `PivTemp.lean:171` | [SemiAnbd] Prop 3.2 hypotheses; only countability is left | MR18 | 28 |
| `PFixedLift`, `TauLift` | `Multiradial/PrimeStrip/VdashRes.lean:312,340` | `F → F^⊢` lifts (IUT I Ex 3.3 (iii)) | MR21 (needs MR9 R8b step 3) | 21 |
| `hKummer` | `Frobenioid/Tempered/ThetaEnvModel.lean:804` | [EtTh] Prop 5.2 (iii) | MR18 | 6 |
| `hcore : HasCoreUniversally` | `Anabelian/Existence.lean:382,586` | reduced to a condition on `j` via `canLift27` | MR1 | 28 |
| `hu hl : IsQCyclotomic` | `Reconstruction/Cusp/Weights.lean:121` | weights (Weil RH) | MR3 | 2 |
| `IsThetaRootModel := IsTypeOneZModPM` | `Anabelian/Local.lean:52` | [EtTh] Def 2.5 (weakened def) | MR1 | 4 |

**Gap in the lint.** It only sees Prop *fields*. Table 2c lives only in prose. Recommended: add a "named debts" list to the allowlist, or a `scripts/debts.txt` checked by grep, so that the debts are ratcheted too.

**ROADMAP §5 is stale in places:**
- #34 and #38 are struck through, but `CuspData.Iso.map_inertia` and `bad_theta_model` are still `shell`s.
- #44 (`CuspidalPresentation`, …) is not found in any pinned package. It was probably renamed or removed.
- The tfg `TateS6` shells and the debts in 2c are missing from §5.

## 4. Next wave (provisional; will be refined once the MR12–MR30 and repo surveys land)

| # | repo | goal: done when … | start from | deps |
|---|---|---|---|---|
| W1 | iut | the instance `[Fact (IsTorallyKummerFaithful (completionAt …))]` (or `IsNonarchimedeanLocalField` for `adicCompletion` of a number field) is synthesised, and `CvLine` builds without the instance as a parameter (MR9 z4 follow-up; 300–600 lines) | `Iut/Reconstruction/Thm19/CvLine.lean`, `fact_isTorallyKummerFaithful_localField` | none |
| W2 | curves-jacobian, then an iut pin bump | `GaloisBelyiInput` (`Cusp/Cor37b.lean:164`) and `exists_belyiChain_cor38₂` are generalised from `[NumberField M]` to `[IsSlimGk M Ω]` with NF-restricted opens, and `belyiCusp_spec` holds over finite `K/ℚ_p` under `hDGC` widened to sub-p-adic `k` (the "local Belyi input" of MR9 z4) | cj `Cusp/BelyiCuspSpec.lean:131`, `Cusp/ArithmeticExt.lean:129` | lead decision: widen `hDGC` (recommended) |
| W3 | iut | MR22 labels: `DThetaPmEllNFHT.γ₀_apply` and `Iso.glue` (shell #10) are removed, because the labels are computed from `π₁` (cusp labels via `Theater/SemilinearCusp.lean`, `cusp_label_tau`) | `HodgeTheater/HodgeTheater.lean:56,84`, `Multiradial/Theater/*` | none |
| W4 | iut | the shell `CuspData.Iso.map_inertia` is removed: `CuspData` keeps only genuine `arithCuspData`, and the allowlist entry is deleted | `Reconstruction/Cusp/Belyi.lean:50`, `Cusp/BelyiSpec.lean:84` | none (small) |
| W5 | iut | MR18 T10: `TempSlot.Cor53iv` and `TempAutLift` are proved for the genuine tempered `F_v` (`tempFrobV`), so `ThetaHT.isoToD_bijective` holds without `hT` | `HodgeTheater/ThetaHT.lean:172–243`, `HodgeTheater/TempSlotModel.lean:177`, `Multiradial/PrimeStrip/PivTateFrob.lean` | none |
| W6 | tfg | MR13: the shells `TateS6.CovData.hunr₀/hunr₁` and `CovRational.{cusp, node}` are proved for the Tate covers (or turned into `def`s with constructions), then the iut pin is bumped and the 4 allowlist entries are dropped | tfg `SemistableReduction/TateS6Cov.lean`, `TateS6Datum.lean`; iut `RouteBTate` (a6f2bed) | none |
| W7 | padic-hodge | MR6: the first sub-result on the [LocAn] path (exact target pending the repo survey) | padic-hodge plan | none |
| W8 | iut | MR1: `IsThetaRootModel_iff_EtTh`, with shell #37 and `bad_theta_model` removed | `Anabelian/Local.lean:52`, `Cor312/ThetaData/LocalConditions.lean:191`, `EtaleTheta/Env/*` | the trusted-closure change is approved for MR1 (Zulip #634) |
| W9 | iut | a debt ratchet: `scripts/debt_lint.sh`, plus a list of the named hypotheses of §2c, run in `.orchestra/validation.sh` | `scripts/shell_lint.sh` | none (small) |
