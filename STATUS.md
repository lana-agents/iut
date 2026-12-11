# IUT III Thm 3.11 (MR30) — status refresh, 2026-12-11 (final)

- **Base:** iut `upstream/main` = `a6f2bed` (2026-12-06).
- **Activity since the roadmap (2026-10-16):** 358 commits. `Iut/` grew from ~84 k to ~232 k lines.
- **Sources:**
  - `Iut/Multiradial/ROADMAP.md` and `Plans/*`;
  - the git log;
  - the shell-lint allowlist;
  - HEAD of every lana-agents dependency, read with `gh api` or a clone.
- **Method:** no builds were run. Statuses are read from code, plans and commits.

## 0. Summary
- **Done or essentially done:** MR0, MR11, MR16 (for the types IUT uses), MR17. MR8 is done on the iut side modulo MR7. MR20 and MR21 are mostly done at strip level.
- **Large progress, still partial:**
  - MR9: 120 commits; Thm 1.9 for the NF-portion.
  - MR14 and MR15: Tate-curve theta and mono-theta.
  - MR18: ~15 k lines; T10 is putting the data on the genuine `Π_v`.
  - MR19: the global half.
  - MR22: T1–T6.
- **Not started on genuine objects:** MR23–MR30, i.e. all of IUT II §1–4 in theaters and IUT III. Only the old model layers exist (`Wall/`, `ThetaLink/`, `LogLink/`). This is now ~70–130 k lines of the remaining IUT-specific work and should start now: MR26 and MR23 are unblocked.
- **Classical foundations:**
  - MR6 (padic-hodge): idle since 10-19. It is not pinned anywhere.
  - MR7 existence half: a skeleton in curves-jacobian with 3 named debts.
  - MR3: RH is done; weights are not.
  - MR12: GEA only for ℙ¹ and affine bases.
  - MR13: tfg; the estrangement shells are open, and M4 is research-level.
- **Idle tracks:** most tracks have been idle since 2026-11-22. In the last 3 weeks only MR9 (a hand-off) and MR13 step 7 landed in iut.
- **Debt tracking:** the real debts are hypotheses passed as arguments (§2c). The lint does not see them.

## 1. Milestones MR0–MR11

| MR | status | evidence | left | size left |
|---|---|---|---|---|
| MR0 spec, lint | **done** | `Multiradial/Spec.lean` (`Ind12Action` l.141, `MRRep` l.159); `scripts/shell_lint.sh --ratchet` in `.orchestra/validation.sh:61` | none (at MR30: allowlist without shell/statement entries) | 0 |
| MR1 Θ-data | **partial** | 95ca8e7 (`decomp := decompGroup`, `decomp_eq`; shells #6, #38 gone); 3d1f3f8 (`CoreOfJ.lean`, `thetaDataOfJ`: #39 reduced to a condition on j) | **#37** `Anabelian/Local.lean:52` `IsThetaRootModel := IsTypeOneZModPM` still present; `IsThetaRootModel_iff_EtTh` missing (needs `Δ^ell ≅ E[ℓ]` and `Π^tp ↠ ℤ`, i.e. MR13/MR14) | 2–3 k / 2–3 sessions |
| MR2 π₁ | partial (in pi1/oka) | iut uses pi1 ed24c6c (`Cusp/SurfacePi1.lean`) | see §dependency repos | — |
| MR3 weights | partial / mostly missing | b4f3e57 (Lemma 4.5 (v) consumer) | shell #35 `Cusp/Weights.lean` `IsQCyclotomic` hypotheses; Cor 1.10 (c) blocked | see repos |
| MR4 LCFT | partial | iut uses `artin_transfer`, `artin_naturality`, `h2ZHatOneEquiv` | LCFT a6655a8: `localTateDuality`, `localH3Vanishing`, `h3FiniteLevelVanishing` proved; only `LocalEulerCharacteristic` open (unused by iut) | — |
| MR5 Kummer | partial | CKT 1d5194f | Prop 1.6 (ii) (K4, `J^d`) | — |
| MR6 p-adic Hodge | **partial, narrow MR6a scope** (padic-hodge c440cf8, idle since 10-19, not pinned anywhere) | Tate's H¹(ℂ_p(j)), HT decomposition, p-divisible groups, Tate's Thm 4 over `O_{K'}`, PH5 Kummer maps (§5) | the glue to MR7 (B4-lite); everything [LocAn] S4–S7 needs beyond §9 | 30–100 k (for what MR7 needs) |
| MR7 [LocAn] | **uniqueness done; existence = skeleton** | cj `innerRigid`, `relIsomDGC_unique_*`; cj `LocAn/ExistsAssembly.lean` (`relIsomDGC_exists_mlf`, `_numberField` from debts `ExistsProperMLF`, `AffineReduction`, `DescentNF`) | `hDGC : RelIsomDGC.Exists` (belyi `Anabelian/LocAn.lean:305`) is passed as an argument ~326 times in `Reconstruction/Thm19/*`, `Cusp/*` | 60–150 k |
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

## 3. Critical path today (sections 2 and 3 are in reverse order)

**MR6/MR7 → (`hDGC`) → MR9 R8b step 3 → MR21 `PFixedLift` → MR22 → MR23 → MR24 → MR25 → MR27 → MR28 → MR29 → MR30.**

- **MR7 detail:** the existence debt `ExistsProperMLF` (cj, stages S4–S7, T6/T7) needs semistable models over `O_K` and arithmetic Chern classes. Nothing in the stack has these, so it is the longest unmet chain. MR6 is not even consumed yet (padic-hodge is not a dependency of cj).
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

## 4. Next wave (10 tasks, one agent session each; at most ~4 concurrent Lean builds)

**Conventions for all iut tasks:**
- Edits to the allowlist and the ROADMAP are append-only, to avoid merge conflicts.
- Build with `LEAN_NUM_THREADS=2` under the 7 G cap (MR9 z4 OOM note).
- iut CI is unusable until PR #5 lands, so validate locally.

| # | repo | milestone | goal: done when … | start from | deps |
|---|---|---|---|---|---|
| **T1** | curves-jacobian | MR7/MR5 | no `hKF` argument remains in curves-jacobian: `LocAn/ThmCMLF.lean` uses `jacDivFree_padic` and the NF forms use `jacDivFree_numberField` (CKT `MR5Plan.md` §21). In the same session, update cj `Blueprint.md` §MR7 to the code: G2–G3 are done, and `ExistsAssembly`'s three debts `ExistsProperMLF`, `AffineReduction`, `DescentNF` are listed | cj `LocAn/ThmCMLF.lean`, `LocAn/ExistsAssembly.lean`; CKT `Kummer/JacobianLocalField.lean` | none |
| **T2** | curves-jacobian, then an iut pin bump | MR8 → MR9 R8b | `GaloisBelyiInput` (`Cusp/Cor37b.lean:164`) and `exists_belyiChain_cor38₂` hold for `[IsSlimGk M Ω]`, quantifying only over NF-defined opens. `belyiCusp_spec` is proved over finite `K/ℚ_p` from `hDGC : ∀ L/ℚ_p finite, RelIsomDGC.Exists L` (the hypothesis form of `relIsomDGC_exists_mlf`). iut is bumped to it | cj `Cusp/BelyiCuspSpec.lean:131`, `Cusp/ArithmeticExt.lean:129`; iut `Reconstruction/Cusp/BelyiSpec.lean`, `Plans/MR9Plan.md` (z4 "local Belyi input") | **lead decision:** widen `hDGC` to finite extensions of ℚ_p (recommended: the same literature theorem, and cj already assembles it in `relIsomDGC_exists_mlf`) |
| **T3** | iut (Mathlib-level) | MR9 / MR19 | `instance : IsNonarchimedeanLocalField (adicCompletion …)` for a number field (or a direct `[Fact (IsTorallyKummerFaithful (completionAt …))]`), and `Thm19/CvLine.lean` uses it without the instance as a parameter (300–600 lines) | `Iut/Reconstruction/Thm19/CvLine.lean`, `fact_isTorallyKummerFaithful_localField` | none |
| **T4** | padic-hodge, then curves-jacobian | MR6 → MR7 | the "MR7 glue (B4-lite)": for a semi-abelian / p-divisible `G` over `O_{K'}`, `V1H` is identified with `M ∩ V₁`, with an explicit constant `c` in `exists_lattice_H`. Plus: padic-hodge is added to curves-jacobian's lakefile, and the S5/S7 input of `ExistsProperMLF` is *stated* in cj against `rhoH`. This is the first time MR6 gets a consumer | padic-hodge `Blueprint.md:996–1163` (PH5, 25th hand-off), `Fontaine/FoIntNonConn.lean`; cj `LocAn/ExistsAssembly.lean` | needs the MR7 plan text (§6 blocker 2); independent of T1 |
| **T5** | iut | MR18 (feeds MR20/MR21) | `tempFrobV` has no analytic-field parameter `𝕂`, because `𝕂` = the completion of `k̄` is built (`NormedAlgebra K_v 𝕂`, dense `k̄`). Stretch goal: `CuspDecompFix` (`Frobenioid/Tempered/EllTate.lean:421`) is a theorem, using `Multiradial/Theater/CuspPlaces` | `Multiradial/PrimeStrip/PivTateFrob.lean:49`, `PivTate.lean` | none |
| **T6** | iut | MR20 / MR21 | `PivCountable` (`PrimeStrip/PivTemp.lean:171`) is a theorem, so `TempRecon` is unconditional. Second: H3 `PiToGQuotient D v` is a theorem at iut's canonical base point (now an argument at `Cor53Bij.lean:90`, `MonoAn.lean:309`, `VdashRes.lean:600`), via tfg `tempQuotGk` and a change of base point | `PrimeStrip/PivTemp.lean`, `PrimeStrip/Local.lean`; tfg `tempQuotGk` | none |
| **T7** | iut | MR22 | `ThetaPmEllNFHT.Iso` (`HodgeTheater/HodgeTheater.lean:155–179`) has the bridge compatibilities between `labels` and the strips, stated against the `GalMor` poly-morphisms, and the `PolyConj.exists_iso` WIP (a143d6a, not on main) is landed. Stretch goal: shell #10 (`DThetaPmEllNFHT.γ₀_apply`, `Iso.glue`) is removed using `cusp_label_tau` (`Theater/SemilinearCusp.lean`) | `Multiradial/Theater/*`, `Plans` MR22-plan (lead's scratch) | none |
| **T8** | iut | **MR26 (first IUT III work)** | `def logLink : FStrip D → FStrip D` on the genuine prime-strips at `V^non`, and IUT III Prop 1.2 (vi) (log-shell containment) proved for it, reusing MR11 (`LogShellMono`, `UnitBall`). This is the start of retiring shells #15 and #16 | `Multiradial/PrimeStrip/Mu.lean`, `Full.lean`; `Reconstruction/Local/LogShellMono.lean`; model `LogLink/Local.lean` | none |
| **T9** | iut | **MR23 (first IUT II work)** | `def envF`, `def envD` (IUT II Prop 1.1–1.3 mono-theta environments) for one tempered Frobenioid `tempFrob T v`, with `cyclotomicRigidity envF = … ∘ kummer` as a theorem. This is the starting point for retiring the model `MonoThetaKummer` (#25) | `Frobenioid/Tempered/ThetaEnvModel.lean`, `EnvTransport.lean`, `EtaleTheta/Env/CycRigidity.lean:506` | none (T5 helps but is not needed) |
| **T10** | tfg, then an iut pin bump | MR13 (shell removal) | (a) `CovRational` is a theorem for finite `k` (finish debt R1, continuing d2a009c), and `CovData.hunr₀/hunr₁` are discharged in the vertical case, so the iut allowlist loses its 4 `TateS6` shells after the pin bump. (b) Stretch goal: B3 for the 1-gon, i.e. `Estranged` for `oneGon` via pi1's `cuspInertiaSigma_inf_conj_eq_bot`, hence `PSCAdj` | tfg `SemistableReduction/TateS6Cov.lean`, `TateS6Datum.lean:162`, `UnramifiedHorizontal.lean`, `SemiAnbd/OneGonTower.lean` | none |

**Small hygiene task** (can ride along with any iut task, or go to a cheaper agent):
- delete the residual shell `CuspData.Iso.map_inertia` (`Reconstruction/Cusp/Belyi.lean:50`);
- refresh ROADMAP §3.2 pins and §5 rows (#34, #38, #43: LCFT now has only `LocalEulerCharacteristic` open; #44 not found; add the tfg `TateS6` rows and §2c);
- add a `scripts/debts.txt` grep-ratchet for the named hypotheses of §2c.

**After this wave:**
- **MR9 R8b step 3 + `PFixedLift`/`TauLift`** (needs T2 and T3) unblocks MR19's κ-coric half and MR21's last inputs. This is the critical-path item of the next wave.
- Continue T8 and T9 into MR26 Prop 1.2/1.3 and MR23 Prop 1.4/1.5.
- MR10 T7 (cores, `E → H`) is unblocked but off the critical path. It is needed for H5 and shells #18/#22.

## 5. Dependency repos (HEAD vs iut pin)

| repo | milestone | HEAD | pin | state |
|---|---|---|---|---|
| padic-hodge | MR6 | c440cf8 (10-19) | **not pinned anywhere** | 228 files, sorry-free. Tate's H⁰/H¹ of ℂ_p(j), Ax–Sen–Tate, HT decomposition, p-divisible groups, Cartier duality, Tate's Thm 4 over `O_{K'}`, PH5 Kummer maps and integral HT (`FoIntNonConn`). Narrow MR6a scope (what [LocAn] §9 needs); `hodgeTate_curve` is not targeted. Idle; no next step proposed |
| curves-jacobian | MR7, MR8, MR13 | cb06131 (11-01) | = | Uniqueness half proved (`innerRigid`, `relIsomDGC_unique_*`). Existence half: the skeleton `LocAn/ExistsAssembly.lean` with debts `ExistsProperMLF` (S4–S7, T6/T7: needs semistable models and arithmetic Chern classes), `AffineReduction`, `DescentNF`. Other debts: `D-c`, `ArithQuotientPreservedPadic`, `CuspWeightIdentity` (l=3). Blueprint stale |
| weil-curves | MR3 | 1cadab4 | = | RH / Hasse–Weil done (W1–W9). W10 (Tate module of Pic⁰), W11 (ℓ-adic weights for semistable curves; "research-size", needs Néron/monodromy) open |
| local-class-field-theory | MR4 | a6655a8 | = | `localTateDuality`, `localH3Vanishing`, `h3FiniteLevelVanishing` **proved**. Only `LocalEulerCharacteristic` is open (unused by iut) |
| pi1 | MR2 | ed24c6c | = | surface groups, H², pro-Σ, slimness, malnormal cusp inertia. `CanLift27`, `CanLift27Arith{CM,NonCM}` statements only. PR #1 waits for fork-CI approval |
| oka | MR2 | 7f2a624 | = | `etaleFundamentalGroupEquivCompletion` done; idle |
| generalized-albanese | MR2 | 597a7fb | not pinned | `CuspidalPresentation` interface (shell #44) not connected to pi1 |
| continuous-kummer-theory | MR5 | 2e4b7bf | 1d5194f (+5, plans only) | done for curves; `jacDivFree_*` unconditional |
| belyi | MR8 | 7206d78 | = | done; `RelIsomDGC` split into `.Exists`/`.Unique` |
| formal-schemes | MR12 | 3b9269f (12-11) | e58ecf0 (+2) | GEA for ℙ¹_A and affine only. **Not** for proper curves (MR12 done-when unmet). Current work is chart refinement (EGA I §10.15) |
| tempered-fundamental-groups | MR12/13 | d2a009c (12-06) | beadadc (+4, debt R1) | Open: `Estranged` (`SemiAnbd/TreeTowerCompact.lean:200`), `VerticialTempSlim` (`Andre/TempSlim.lean:70`), `PSCAdj` (conditional), `WildEstrangement`/M4 (research-level), `TameEstrangement`, `TateWildFin`, `CovData.hunr*` (vertical case), `CovRational` (being closed) |
| tate-curves-theta | MR14 | d1fba94 | = | classical θ done; idle |
| elliptic-curves | MR14 support | 3ea9245 (12-11) | e70086a (+6) | active but not needed by iut |

## 6. Blockers

1. **iut CI on `main` is broken.**
   - Every `main` run since 2026-11-22 was cancelled at GitHub's 6 h limit; the `.lake` cache is never saved.
   - PR #5 (`fix-ci-timeout`) is the fix. Its 12-10 runs failed and its 12-11 runs are in progress.
   - Until it lands, merges have only local validation: a 7 G cap, `LEAN_NUM_THREADS=2` (MR9 z4 recorded an OOM at 4 threads).
2. **Plans that exist only in the lead's scratch space (`~/iut-scratch/multiradial/`):**
   - MR7-plan, MR13-plan, MR3-plan, JAC-plan and MR22-plan are not in any repo. Fresh agents cannot read them.
   - T4 and T7 need them. Ask the lead to commit them to `Plans/` (or to the cj and tfg repos).
3. **Source texts not available:** [AbsAnab] (Lemma 1.3.8 is behind `DeltaCharacteristic` / `ArithQuotientPreservedPadic`), [GenEll], [NodNon], [QuCnf], [Lang], André's tempered paper. [LocAn], [GalSect], [TopSurr] are local, in the lead's scratch space.
4. **Decisions pending for Christian or the lead:**
   - (a) Widen `hDGC` to finite extensions of ℚ_p, or add a separate `BelyiCuspSpecLoc`. T2 needs this.
   - (b) Accept Phase I (§8.3 of the ROADMAP: MR30 conditional on `RelIsomDGC.Exists` and a fixed list of classical inputs). Without it, MR6/MR7 dominate the calendar: the existence debts S4–S7 need semistable models and arithmetic Chern classes, which nothing in the stack has.
   - (c) The MR19 Thm 6.4 (iv) last clause (arithmetically equivalent fields) is still open per `Plans/MR19Plan.md`.
5. **Research-level items:**
   - tfg M4 `WildEstrangement` is called "research-level; not targeted" by the tfg blueprint.
   - weil-curves W11 (weights for semistable curves) is "research-size".
   - Both sit under MR13 and MR3/MR9 (Cor 1.10 (c)). IUT may avoid Cor 1.10 (c) via (d′) or Rem 1.10.3 (ii) (MR9 plan).
6. **ROADMAP is stale:** §3.2 pins, §5 rows #34, #38, #43 and #44, and the missing rows for §2c. The cj Blueprint is stale for MR7.
