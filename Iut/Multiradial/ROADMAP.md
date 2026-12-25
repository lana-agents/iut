# ROADMAP — the full multiradial algorithm of IUT III, Theorem 3.11, with no interfaces and no shells

*Draft of 2026-10-14. Written by a session-2 research subagent. Read-only survey; no repository was changed.*

**Basis.**
- **iut:** the worktree `~/iut-wt-s2` at `2de72de`. That is `origin/main` `43e1e54` plus one pin bump of local-class-field-theory to `e7e2ff3`.
- **Dependency packages:** `~/iut-wt-s2/.lake/packages/*` at the pins of `lake-manifest.json`.
- **lana-agents repos:** `origin/main` heads read with `git ls-remote`.
- **Paper texts:** the local text files listed in Appendix A. Every statement number below was looked up in these texts. Where a text is not available, this is said explicitly.

**Placement.** `session2-instructions.md` (UPDATE 17) asks for this file at `~/iut/Iut/Multiradial/ROADMAP.md`, committed to main. This draft is in `~/iut-scratch/multiradial/ROADMAP.md`, as the subagent brief required. Moving and committing it is left to the session lead.

**Goal (Christian, Zulip #609).** "we should now focus on formalising the full multiradial algorithm of 3.11. formalise it completely, no interfaces, no shells. formalise all of the papers and all the required prerequisites." Zulip #612 adds: reuse and extend the lana-agents repositories.

---

## 0. Executive summary

1. **What exists.** We have IUT III Thm 3.11 as a theorem *about a model*. We do not have the algorithm. In `Iut/LogLink`, all of 3.11(i)–(iii) and 1.5(v) hold "in the model" (`thm311_full_model`). But the inputs of that model are local fields, number fields, and data records standing for strips, Kummer isomorphisms, coric strips and mono-theta environments. Two consequences:
   - the "algorithm output" is hard-coded as `lgp D S` (`HodgeTheater/Wall.lean:91`);
   - the Frobenioids in the prime-strips are toy Frobenioids over a one-point base (`Frobenioid/Global.lean:61`, `Pt`).
2. **Genuinely constructed and reusable:**
   - Frobenioid definitions and model Frobenioids;
   - the realified global Frobenioid with Thm 6.4(i);
   - the label combinatorics of IUT I §4/§6;
   - local mono-anabelian invariants of `G_K`;
   - log-shells, packets, procession-normalised log-volumes and hulls (`Iut/Concrete`);
   - Tate curves, θ, theta values and their Kummer classes;
   - genuine étale and tempered π₁ of the model orbicurves, and André's comparison;
   - LCFT reciprocity, Kummer theory and Belyi's theorem.
   Together these are about 30–40 % of the *objects* needed, but under 10 % of the *theorems*.
3. **Structure of the gap.** Taking the papers at their word, the gap is a 31-milestone DAG (§6). Its spine is IUT I §4–6 → IUT II §1–4 → IUT III §1–3. That spine rests on three large foundations:
   - **(F1)** Frobenioid theory [FrdI–II, EtTh §3–5];
   - **(F2)** tempered and mono-theta anabelian geometry [SemiAnbd §3/§6, EtTh §1–2], via GEA and estrangement in tempered-fundamental-groups;
   - **(F3)** mono-anabelian reconstruction [AbsTopI–III], via Belyi cuspidalisation.
4. **The dominant fact, verified in the texts.** The only "non-elementary" ingredient of [AbsTopIII] Thm 1.9 / Cor 1.10 is Belyi cuspidalisation ([AbsTopII] Cor 3.7). That corollary *assumes* the "rel-isom-DGC", i.e. Mochizuki's relative p-adic Grothendieck conjecture [LocAn] = [Mzk5], whose proof uses **p-adic Hodge theory** ([AbsTopIII], Introduction and Remark 1.11.3).
   - IUT uses Thm 1.9 for the κ-coric structures (IUT I Ex 5.1, Def 5.2(vi)), for Cor 5.3, and for the cyclotomic-rigidity compatibilities (IUT II Prop 1.3, Cor 1.11).
   - So "every prerequisite proved in Lean" includes **formalising enough p-adic Hodge theory to prove [LocAn]**.
   - Nothing in the lana-agents repos covers this. Mathlib at the pin has only the start of `B_dR` (`RingTheory/Perfectoid/BDeRham.lean`, `FontaineTheta.lean`).
   - This is library-scale, not new mathematics, and it sits on the critical path.
5. **Size.** The honest estimate is **0.7–1.5 million lines of Lean**, i.e. **650–1450 agent-days**.
   - Of that, 0.2–0.55 M lines belong to p-adic Hodge theory and [LocAn] (MR6, MR7).
   - At the observed fleet throughput (tempered-fundamental-groups reached 184 k lines in about 17 days), the calendar time is **4–15 months**. The global cap of about 4 concurrent Lean builds is the binding constraint.
   - These estimates are rough (method in §10). The p-adic Hodge item has the widest error bar.
6. **Staging recommended.** Phase I ends with the full 3.11 algorithm over genuine objects, *conditional on a short, explicit list of classical theorems stated about genuine objects*. Examples are [LocAn], Weil's RH for curves, and GEA. Phase II discharges them. This keeps the IUT-specific work from waiting a year for p-adic Hodge theory. Whether an intermediate theorem with named classical hypotheses is acceptable is **Christian's call** (§8.3). The final deliverable has none.
7. **Critical path:** MR6 (p-adic Hodge) → MR7 ([LocAn]) → MR8 (Belyi cuspidalisation) → MR9 ([AbsTopIII] Thm 1.9/Cor 1.10) → MR19 (global Frobenioids, κ-coric) → MR21 (Cor 5.3) → MR22 (Hodge theaters) → MR24 (Gaussian monoids) → MR25 (Θ-link) → MR27 (log-theta lattice) → MR28 → MR29 → MR30 (Thm 3.11).
   - **Near-critical chain:** MR12 (GEA) → MR13 (tempered anabelian) → MR14 (étale theta) → MR15 (mono-theta) → MR18 (tempered Frobenioids) → MR20.
8. **First wave (8 parallel tracks; §8.2):**
   - MR0+MR1: target spec and genuine Θ-data (iut);
   - MR2: π₁ of hyperbolic curves (pi1/oka);
   - MR3: Weil RH for curves (new repo);
   - MR4: LCFT completion (local-class-field-theory);
   - MR6a: Tate's p-divisible groups / Hodge–Tate, scoping (new repo);
   - MR10: Aut-holomorphic spaces;
   - MR12: GEA (formal-schemes);
   - MR16: FrdI category-theoreticity.
9. **What finishing 3.11 does and does not do.** It does not decide Cor 3.12, Step (xi).
   - In every model built so far, Step (xi) is equivalent to the Scholze–Stix inequality (`xi_iff_ss`, `WallEquiv.nonDerivability`).
   - A genuine 3.11 would turn that from a statement about our models into a statement about IUT's actual objects. It would not prove or refute SS.
10. **Already eliminable.** About 45 current interfaces and shells must disappear (§5). Most are removed by MR20–MR30. Six are already eliminable in the first wave (MR1, MR4).

---

## 1. The target theorem

### 1.1 Genuine input

The only input is initial Θ-data `D : InitialThetaData.{0}` (IUT I, Def 3.1), *after* the tightening in MR1:
- `LocalThetaData.decomp` must be the actual decomposition groups;
- `IsThetaRootModel` must be [EtTh] Def 2.5, not a definitional alias.

Everything else is a `def` computed from `D`:
- the tempered and étale fundamental groups, the prime-strips, the Frobenioids and the Hodge theaters;
- the Θ- and log-links, the LGP-Gaussian log-theta-lattice, and the Kummer isomorphisms;
- the mono-theta environments and the output.

### 1.2 Statement shape (target for MR30, in `Iut/Multiradial/Main.lean`)

```lean
namespace Iut.Multiradial
variable (D : InitialThetaData.{0})

-- constructed objects (defs, no Prop fields carrying theorems)
def lattice : LGPLogThetaLattice D                 -- IUT III Def 3.8(iii), built from D
def coricProc (n : ℤ) : Procession (DVdashStrip D) -- Prc(n,∘D⊢_T), IUT I Prop 6.9(ii)
-- the algorithm: input an abstract procession of D⊢-prime-strips (any isomorph),
-- output the data (a)–(c) of Thm 3.11(i), as an orbit under (Ind1)×(Ind2)
def alg (P : Procession (DVdashStrip D)) : MRRep P  -- n,∘R^LGP
def kummer (v : ℤ × ℤ) : KummerIso (lattice D) v    -- IUT II Cor 4.6(iii), 4.8; III Prop 3.5(i), 3.10(i)

theorem thm311_i  : ∀ {P P'} (f : P ≅ P'), alg D P' = (alg D P).transport f  -- functoriality
                    ∧ (étale-picture permutation symmetries, bi-coricity compatibility)
theorem thm311_ii : ∀ v, (kummer D v) relates the Frobenius-like data of (lattice D).H v to
                    alg D (coricProc D v.1) with: (a) ⊆ upper semi-compatibility (Ind3),
                    log-volume compatibility; (b) splitting monoids up to μ (no indeterminacy);
                    (c) M_MOD compatibility (not mod)
theorem thm311_iii : (a)–(d) compatibility with the Θ×μ_LGP-links (horizontal arrows)
```

Here `MRRep`, `Procession`, `KummerIso` and `LGPLogThetaLattice` are new *types of objects*. They are not structures with `Prop` fields that encode theorems.

### 1.3 "No shells" as a checkable criterion (part of MR0, enforced at MR30)

- `#print axioms` for each of `thm311_i/ii/iii` must give only `propext`, `Classical.choice` and `Quot.sound`.
- **(L1) No Prop fields standing for theorems.** No structure in the import closure of `Iut/Multiradial/Main.lean` has a `Prop`-valued field that is a property of IUT objects proved in the papers. Defining axioms of a mathematical notion, such as `IsFrobenioid` (FrdI Def 1.3), are allowed and must be listed in an allowlist.
- **(L2) No IUT-constructed data as input.** No field or argument of type "strip / Kummer iso / environment / link / lattice" is supplied by the user. The only free variable of the main theorems is `D`.
- **(L3) No stand-ins.** No local field or number field stands in for a Frobenioid. The prime-strip components are the Frobenioids of [FrdI–II] / [EtTh] §3 over the genuine bases `B^temp(Π_v)^0`, `B(Π_v)^0` and the Aut-holomorphic orbispaces.
- **Tooling.** A script `scripts/shell_lint.sh` extracts all `structure`s with `Prop` fields in the closure and diffs them against the allowlist. Writing it is part of MR0.

---

## 2. How the pieces fit (one paragraph per paper)

- **IUT III Thm 3.11** (iut3.txt l.10335–10865). Its proof is one sentence: "follow immediately from the definitions and the references quoted in the statements" (l.10862). Its content therefore *is* its citations:
  - IUT III: Def 1.1–Thm 1.5, Prop 2.1–Cor 2.3, Prop 3.2–3.10;
  - IUT II: Cor 4.6, 4.7, 4.8, 4.10, 4.11 and their chains through Prop 1.2–Cor 1.12 and Prop 3.1–Prop 4.4;
  - IUT I: Def 3.1, Ex 3.2–3.5, Ex 5.1, Def 5.2, Cor 5.3, Prop 6.9, Cor 6.10.
- **One level down** sit [AbsTopIII] Thm 1.9, Cor 1.10, Prop 3.2, 3.3, Cor 5.5, Prop 5.7, 5.8 and Cor 5.10.
- **[EtTh]** contributes Thm 1.6, Thm 1.10, Cor 2.18, Cor 2.19, Prop 5.1, Prop 5.5, Thm 5.6, Thm 5.7 and Thm 5.10.
- **[FrdI–II]** contribute FrdI Thm 3.4, Cor 4.10, Cor 4.11, Thm 5.1, Thm 5.2, Prop 5.3, Thm 6.4, and FrdII Thm 1.2, Def 2.1, Thm 2.4, Ex 3.3.
- **Two levels down** sit [AbsTopII] Cor 3.3 and 3.7 (elliptic and Belyi cuspidalisation), [SemiAnbd] §3 and §6, [LocAn], [GalSect], [AbsAnab], [CanLift], and the classical theory.

§4 lists everything with status.

---

## 3. Inventory of what exists

### 3.1 `iut` (`~/iut-wt-s2/Iut`, about 84 k lines; no `sorry`, no axiom)

| Dir (lines) | What is genuinely constructed | What is model / shell / data | Status for 3.11 |
|---|---|---|---|
| `Frobenioid/` (3.5 k, P15) | FrdI Defs 1.1–1.3 (`IsFrobenioid`, `Defs.lean:243`); model Frobenioids, Thm 5.2(ii) (`Model.isFrobenioid`, `ModelFrobenioid.lean:302`); realified global Frobenioid `GlobalRealified` (`Global.lean:288`) with Thm 6.4(i) (`GlobalPic.lean`, `picDegEquiv`); `B^temp(Π)^0` as `OrbitObj` (`TemperedBase.lean:43`); pilots `isEmpty_iso_thetaPilot_qPilot` (`Wall.lean:242`) | Every concrete Frobenioid sits over the one-point base `Pt` (`Global.lean:61`): `PAdic` (`PAdic.lean:125`), `Arch` (`Arch.lean:84`). Tempered Frobenioid monoids are data (`TemperedFrobenioidData`, `Tempered.lean:73`) and combinatorial (theta divisors, `thetaData` l.293); units are an arbitrary group `U` (`TateTheta.lean:39`). FrdI Thm 3.4 / Cor 4.11 only *stated* (`Theoreticity.lean:63,75`). No poly-Frobenioids, no non-realified global Frobenioid, no `Prime(C^⊩) ≅ V`, no `ρ_v` | **partial** (definitions yes; theory and genuine instances no) |
| `HodgeTheater/` (3.4 k, P18) | Label layer of IUT I §4/§6: `F_ℓ^*`, `F_ℓ^{⋊±}`, processions (`Procession.lean`, Prop 4.11, 6.9(iii)); bridges `DThetaBridge`, `DNFBridge`, `DThetaPmBridge`, `DThetaEllBridge` and the label HT `DThetaPmEllNFHT` with the iso-counting of Props 4.8, 4.9, 6.6, 6.8; gluing 6.6(iv) | Object layer: since MR20 T8 (2026-11-03) the strip fields of `ThetaPmEllNFHT` are the genuine prime-strips of `Multiradial/PrimeStrip/` (`FStrip`, `FRlfStrip`, `FMuStrip`; the old `HodgeTheater/PrimeStrip.lean` with `Kind`, `padicModel`, `galModel` and the trivial `O^{×μ}`-action is deleted). `ThetaPmEllNFHT` (`HodgeTheater.lean:150`) = labels + **independent** strip fields; no object-level bridges. `theaterAlg` out `:= lgp D S.1` (`Wall.lean:91`), `theaterKummer := 1` (l.115), `chain` constant (l.144) | **label layer exists; object layer is a shell** |
| `ThetaLink/` (1.3 k, P19) | Concrete splitting / Gaussian / q monoids at bad places of `D.Kt` (`Gauss.lean`: `splitMonoid` l.72, `gaussGen` l.262, `gaussLink` l.292); Kummer statements over a field (`Kummer.lean`) | `ThetaLinkIso` (`Link.lean:71`) = full poly-iso of `RlfMuStrip`s (`PrimeStrip.lean:159`: unit = shell `FMuStrip`, val = wall `ValBPS` pilots); `ThetaLinkLGP := ThetaLinkIso` (l.75); `unitIdent := refl` (l.253); `FrobeniusPicture` chosen data (l.214); `LinkedChain.logShell` Prop field (`Wall.lean:166`) | **shell** (Gauss monoids reusable) |
| `LogLink/` (5.5 k, P20 + items 7, 8, 10, step 4) | On a local field: log-links `LocalLogLink` (`Local.lean:150`), Prop 1.2(ii)–(v), unit-inducedness, log-shell invariance; columns and upper semi-compatibility (`Column.lean`); archimedean (`Arch.lean`, `GaloisArch.lean`: `archPolyIso_iff_*`); Galois-induced ⇒ unit-induced (`Galois.lean`, `GalKummer.lean`); splitting / LGP monoids, Prop 3.5(ii)(c) (`Split.lean`); Prop 3.10(ii)/(iii) on number fields (`Global.lean`: `nonInterference`, `divisor_trivial_iff`) | Scope decisions 1–8 of its README: local fields instead of Frobenioids; copies of one field; Kummer isos, strips, coric strips and environments as data (`LogColumn.kum` `Column.lean:63`, `LogThetaLattice.loc` `Lattice.lean:98`, `LatticeKummer.unit` `Kummer.lean:252`, `BiCoricKummer` `Thm311Rest.lean:164`, `MonoThetaKummer` l.270, `LGPColumn.kum_gen` `Split.lean:308`); `Thm311`, `Thm311LGP`, `Thm311iii`, `Thm15v` are Prop-structures proved in the model | **partial**: the local-field lemmas are reusable *after* MR21 identifies the Frobenioid data with field data through Kummer isomorphisms. The lattice, Kummer and Thm 3.11 layers are a shell |
| `EtaleTheta/` (4.1 k, P16 + step 2) | θ̈ as a power series and its Kummer classes on `G_K` (`Theta.lean`, `KummerClass.lean`, `ThetaValues.lean`); Heisenberg group and the algebraic core of Cor 2.19(i) (`Heisenberg.lean`); EtTh Prop 2.15 discrete rigidity (`DiscreteRigidity.lean`); `Π^tp_Y`, `Π^tp_Ÿ` as stabilisers, `Π_X/Π_Y ≅ ℤ` unconditional (`TemperedCovering.lean`, `TemperedDouble.lean`); Prop 2.11 on the envelope | `MonoThetaEnv` (`MonoTheta.lean:220`) is abstract, not built from `Π^tp_Y[μ_N]`; the theta class is in `H¹(Π^tp_Ÿ, μ_n)`, with C1 proved for the theta system (`levelsDominated_tate`, 2026-12-23; `ThetaTemperedClass.lean`, 2026-10-26; `ThetaClass.lean`, `CyclotomicRigidity.lean` deleted); `tempSlim_piY` needs `VerticialTempSlim` (`TempSlimPiY.lean`); `prop214` needs `hG` (`ArithEnv.lean:170`). Thm 1.6, Thm 1.10 (group-theoretic part), Cor 2.18(i), Cor 2.19 for genuine environments missing (README "research-level") | **partial** |
| `Reconstruction/` (6.1 k, P17 + items 11/13) | Local mono-anabelian invariants from `G_K` (genuinely group-theoretic, invariant under `≃ₜ*`): `p`, `[K:ℚ_p]`, `e`, `f`, inertia, Frobenius, Weil group, `G^ab ≅ 𝒪^××Ẑ`, `K^× ≃* K'^×` with valuation, `μ_{p^k}`, H²-cyclotomic rigidity, log-shell constants and volumes (`Local/*`); outer semidirect products, the elliptic cuspidalisation step (b) (`Cusp/Elliptic.lean`) | cuspidal inertia groups of curves over number fields genuine and Belyi cuspidalisation [AbsTopII] Cor 3.7, 3.8 consumed from curves-jacobian (`Cusp/BelyiSpec.lean`, MR8.8; input: existence half of the rel-isom-DGC = MR7); weights as hypotheses (`Cusp/Weights.lean:121`); [AbsTopIII] Thm 1.9 steps (b)–(e), Cor 1.10(ii)(iii), `μ_{ℚ/ℤ}(G)` via transfer: missing | **partial** (local: largely exists; global/Belyi: skeleton) |
| `Anabelian/` (5.1 k) | Model orbicurves (`Model.lean:66`), genuine étale π₁ (`Genuine/*`, `etaleEquiv` = SGA1 V.8.2), cores (`genuineHasCore`, `canLift27`), tempered π₁ and the André equivalence at `K_v` (`Tempered.lean`, `TemperedAndre.lean`, `AdicCompletion.lean`); existence of Θ-data (`Existence.lean`) | `IsThetaRootModel` is [EtTh] Def 2.5/2.1 only in the record model (`Local.lean`, MR1 2026-12-22; genuine-π₁ form open); orbicurves are records `(E, ℓ, M, ±)`, not schemes | **exists** (needs MR1 tightening) |
| `Cor312/`, `Concrete/` (8.4 k + 14.7 k) | `InitialThetaData` (`Cor312/ThetaData/Basic.lean:81`) with Tate parameters, `qroot`, `TateFamily`; complete local theory: tensor packets, `(R_I)^∼`, log-shells (`LocalConstruct/LogShell`, `ArchLogShell`), `componentVol`, hulls, `processionVol`, IUT IV Props 1.1–1.5, 1.7; the q-pilot side `QPilotData` | The Θ-pilot region is an *input* (`RHSData.thetaPilot`, `Cor312/RightHandSide.lean:88`), filled by the hand-built `thetaPilotOn` (`Concrete/ThetaRegion.lean:273`); `IndAut` deliberately enlarges Ism; `LocalThetaData.decomp` arbitrary (`ThetaData/LocalConditions.lean:203`; fixed by MR1: now `decompGroup`) | **exists** for log-volume and packet targets (reuse in MR29) |
| `Arakelov/` (1.9 k, P14) | Arithmetic line bundles, degrees, IUT III Prop 3.9(iii) for the concrete container, q-pilot divisor (`QPilot.lean`) | Idelic stand-ins for `F^⊛_mod` | **partial** (reuse in MR19, MR29) |
| `Wall/`, `WallEquiv/` (4.3 k + 2.6 k) | The wall (Step (xi)) and 18 equivalent formulations; `gap_pos`; `nonDerivability` | `EtaAlg` interface (`Wall/EtaAlg.lean:95`), `MultiContainer` (`MultiContainer.lean:100`), `GMData` (`BPS.lean:69`), `Thm311Package` (`NonDerivable.lean:106`) | **out of scope** for 3.11 (Cor 3.12 track); the shells there are superseded, not repaired |
| `Tripod/`, `Tower/`, `Implication/`, `Abc/`, `Torsion/`, `Iut4Sec1` | The ABC side: `classicalABC_of_variant : Cor312VariantHolds → ClassicalABC` (`MainTheorem.lean:36`) with every other hypothesis discharged | — | not needed for 3.11 |

### 3.2 lana-agents dependency repositories

**Pinned versus origin/main.** The table gives the pin in `iut`'s `lake-manifest.json` and the `origin/main` head on 2026-10-14.

| Repo | Pin | origin/main | Size | Relevant content | Gaps / interfaces relevant to 3.11 |
|---|---|---|---|---|---|
| tempered-fundamental-groups | `d5719ce` | **`10f1b91`** (6 commits ahead: M4 Tate work) | 614 files, 184 k | `temperedPi1`; semistable reduction (Arzdorf–Wewers, `SemistableReduction/StrongAProof.lean:43`); André's Theorem A, `andreEquiv'` (`Andre/TheoremAFinal.lean:28`), an *internal* comparison with André's group read off semistable models, not the Berkovich one; Theorem B `nondegenerate_of_normalForm`; Ÿ → Y; tree-tower combinatorial GC `isGraphic_iff_isGroupTheoreticallyVerticial` (`SemiAnbd/CombGC.lean:72`) | Interfaces: `Estranged` (`SemiAnbd/TreeTowerCompact.lean:199`), `VerticialTempSlim` (`Andre/TempSlim.lean:70`), `PSCAdj` (`SemiAnbd/TreeTower.lean:327`); on origin/main also `WildEstrangement`/`TameEstrangement` (`Andre/WildEstrangement.lean:59,65`), `TateWildFin` (`Andre/TateWildFin.lean:157`). Missing: M2 (tame specialisation, needs GEA), M4 wild part, profinite combinatorial anabelian geometry, SemiAnbd §3/§6 reconstruction, injectivity of `Π^tp → Π̂` |
| local-class-field-theory | `e7e2ff3` | `e7e2ff3` | 102 files, 25 k | Reciprocity `PadicField.artin` (`Reciprocity/Artin.lean:133`), `abRecEquiv`, existence theorem, `galAbEquiv : Gal(K^ab/K) ≃ₜ* 𝒪^××Ẑ`; Brauer group `invEquiv`; `h2MuEquiv : H²(K, μ_n) ≃ ℤ/n` (`Brauer/KummerH2.lean:284`); Tate duality for `ℤ/n`, `μ_n` | Stated, not proved: `LocalTateDuality` (`Duality/Statements.lean:209`), `LocalEulerCharacteristic` (l.233), `LocalH3Vanishing` (`Duality/H3Vanishing.lean:211`), `H3FiniteLevelVanishing` (`Duality/H3Inflation.lean:187`). No transfer / Verlagerung compatibility of the Artin map |
| continuous-kummer-theory | `98b67df` | `98b67df` | 19 files, 3.4 k | `kummerEquiv : K^×/(K^×)^n ≃* H¹(G_K, μ_n)` (`Kummer/Equiv.lean:94`), `kummerZHatEquiv` (`Kummer/ZHat.lean:124`), cores/res | No Kummer theory for curves/function fields over π₁ |
| tate-curves-theta | `d1fba94` | `d1fba94` | 79 files, 23 k | θ, functional equations, triple product, Tate uniformisation `tateUniformization` (`TateCurve/TateUniformization.lean:105`), theta values `theta_sqrt_zpow`, `kummer_thetaUnit_sqrt` | No étale theta function on `Π^tp`, no rigid/formal Ÿ |
| belyi | `1d84db9` | `1d84db9` | 140 files, 27 k | `Belyi.belyi_iff` (`Belyi/Main.lean:142`), both directions; marked and noncritical Belyi maps | No Belyi *cuspidalisation*; no `IsCurveField` ↔ `IsCurveOver` bridge |
| pi1 | `7647d28` | **`94acf94`** | 60 files, 14 k | Étale π₁ as a Galois category, orbifolds, `CanLift27` via Lefschetz (`Pi1/Orbicurve/LefschetzMain.lean:283`) | No structure theory of π₁ of hyperbolic curves (surface-group presentation, slimness, cusp inertia) |
| orbicurve-cores | `21ce4b7` | **`d08559e`** | 81 files, 20 k | [CanLift] Prop 2.7 over ℂ | — |
| oka | `405aadd` | **`31c0576`** | 801 files, 240 k | GAGA, Riemann existence, `etaleFundamentalGroupEquivCompletion` (`Analytification/Pi1/General.lean:45`) | Base for MR2, MR10 |
| formal-schemes | `9d40f4d` | `9d40f4d` | 592 files, 168 k | EGA I formal schemes, `tateCurveModel` | No Grothendieck existence / formal GAGA |
| elliptic-curves | `bebec3f` | **`8e2b208`** | 438 files, 138 k | Reduction, formal group, Weil pairing, Tate module | README: many results hypothesis-gated; no Hasse–Weil bound |
| padic-log-volume | `9a190da` | `9a190da` | 0.8 k | `padicLog`, trace duality | — |
| heights, genl | `f4379db`, `179e26f` | same | 19 k, 2 k | ABC side | not needed for 3.11 |

**Not pinned by iut** (origin/main): configuration-spaces `718631b` (topological Fadell–Neuwirth; étale exactness partial), cm-globalization `137d6b4` ([AbsTopIII] Appendix CM1, proved), generalized-albanese `597a7fb` (interfaces `CuspidalPresentation`, `CurveDivisorData`, `BoundaryEvaluation`), elliptic-reduction `d33f935` (empty), conjugacy-separability `96a9a6c`, prime-counting `5dab04d`.

**Stale local clones.** Before assigning work, compare against origin/main (memory note *check-main-before-assigning*):
- `~/tempered-fundamental-groups` is on `wp-tate-wild` = origin/main.
- `~/orbicurve-cores`, `~/belyi`, `~/formal-schemes`, `~/genl`, `~/heights`, `~/oka` and `~/pi1` sit 20–48 commits *behind* the iut pins.

**Sorry / axiom.** None of the packages has a real `sorry` or `axiom` outside comparator `Challenge.lean` files.

### 3.3 Mathlib (pin `81a5d25`)

- **Present:** `RingTheory/Perfectoid/{BDeRham,FontaineTheta,Untilt}.lean`, divided powers, and `NumberTheory/LocalField`.
- **Not present** (to my search): Hodge–Tate decompositions, Tate's theorem on p-divisible groups, the Hasse–Weil bound or RH for curves over finite fields, and any anabelian results.

---

## 4. What the papers require, with status

Status keys:
- **E** = exists (path);
- **P** = partial;
- **M** = missing;
- **→MRk** = milestone that delivers it.

Line numbers refer to the text files of Appendix A.

### 4.1 IUT III (iut3.txt, May 2020)

| Result | Content | Status |
|---|---|---|
| Def 1.1 (l.1388) | `F^⊢`, `F^{⊢×μ}`, log-shells, the log-link `†F →log ‡F` at `V^non` (on `O^{×μ}_{k̄}` with `Π_v`-action), `V^arc` (mod `Ψ^{μ_N}`), global | P (`LogLink/Local.lean`, local-field model) → **MR26** |
| Prop 1.2 (l.1915) (i)–(ix) | log-links between F-prime-strips: coricity, ring and volume compatibility, Kummer, holomorphic / mono-analytic log-shells, Ism (vi), order-2 automorphisms (vii); external [AbsTopIII] Cor 5.10, Prop 5.8, 5.7, Cor 5.5 | P (model) → **MR26** (+MR11) |
| Prop 1.3 (l.2738), Def 1.4 (l.2966) | log-links of Θ^{±ell}NF-HTs; log-theta-lattice | **partial (WP-Λ, PR #81)**: `Lattice/` (`HTLogLink` over `Ξ` with classes of `F`-strip log-links, `toD_bijective` = Prop 1.3 (i), (ii); `ht`, `vert`, `horiz` from `D`; `LogLine.lean`); Prop 1.3 (iii) not done; no model left |
| Thm 1.5 (l.3172) (i)–(v) | vertical / horizontal coricity, bi-coric `F^{⊢×μ}`-strips, log-shells, `D^⊩` | **partial (WP-Λ, PR #81)**: (i) proved under `Phase1StripHyp`; (ii) restates WP-T; (iii) horizontal part only (`horizCoric`), vertical part and Kummer isos open; (iv) weak (functoriality of WP-A1 log-shells); (v) not done. The model `Thm15v` is deleted |
| Prop 2.1 (l.3855), Thm 2.2 (l.4273), Cor 2.3 (l.4771) | Kummer theory of theta monoids, multiradiality of theta monoids, étale-picture, the data `n,∘R` | M → **MR28** |
| Def 2.4 (l.5778) | `O^⊥ ⊆ O^▷`, `F^{⊩⊥}`, `F^{⊩▶}` | M → **MR20** |
| Prop 3.2 (l.6466), Prop 3.4 (l.6796) | local mono-analytic tensor packets; packet Frobenioids | P (packets in `Concrete/LocalConstruct/Packet`, not as Frobenioids) → **MR29** |
| Prop 3.5 (l.6893) | vertically coric LGP-monoids; upper semi-compatibility (a) `V^non`, (b) `V^arc`, (c) splitting monoids | P (model: `Column.lean`, `Arch.lean`, `Split.lean`) → **MR29** |
| Ex 3.6 (l.7073), Prop 3.7 (l.7292) | global packet Frobenioids `F_MOD`, `F_mod`, `C^⊩_LGP`, lgp | M → **MR19**, **MR29** |
| Def 3.8 (l.7536) | Θ- and q-pilot objects; Θ×μ_LGP-link; LGP-Gaussian log-theta-lattice | P (pilots in `Frobenioid/Wall.lean`) → **MR29** |
| Prop 3.9 (l.7795) | packet- and procession-normalised log-volumes; (iii) degree; (iv) log-link compatibility | P/E (`Concrete`, `Arakelov`; needs Frobenioid / Galois form) → **MR29** |
| Prop 3.10 (l.9864) | global Kummer theory, non-interference ((ii) cites [Lang] p.144, not available) | P (`LogLink/Global.lean`, number-field level) → **MR29** |
| **Thm 3.11** (l.10335) | (i) multiradial representation; (ii) log-Kummer correspondence; (iii) Θ×μ_LGP-link compatibility (a)–(d) | P (statement in the model) → **MR30** |
| Remarks 3.11.1–3.11.4 | (IPL), (SHE), (APT); Remark 3.11.4(i) "forgetting the labels" ⇒ data up to roots of unity | needed to *fix the formal statement* (MR0) |

### 4.2 IUT II (IUT II.txt, Dec 2020)

| Result | Content | Status |
|---|---|---|
| Prop 1.1–1.5; Cor 1.10 (l.2621), 1.11 (l.2745), 1.12 (l.3070) | mono-theta environments from tempered Frobenioids and from `Π`; cyclotomic rigidity (multiradial); MLF-Galois-pair cyclotomic rigidity; constant multiple rigidity. Cite [EtTh] Cor 2.18, 2.19, Thm 1.6, Prop 5.1, 5.5, Thm 5.10; [AbsTopIII] Thm 1.9, Cor 1.10, Prop 3.2 | P (abelian models `EtaleTheta/CyclotomicRigidity.lean` deleted 2026-10-26; nonabelian algorithm `EtaleTheta/Env/CycRigidity.lean`) → **MR23** |
| §2 (evaluation points), Prop 3.1, 3.3, 3.4, Cor 3.5, 3.6 | Hodge–Arakelov-theoretic evaluation: theta monoids, Gaussian monoids, labels `j ↦ q^{j²}` | P (values exist: `ThetaValues.lean`, `ThetaLink/Gauss.lean`; not as group- or Frobenioid-theoretic monoids) → **MR24** |
| Prop 4.2 (l.7789), 4.4 (l.8210) | Gaussian monoids at good / archimedean places | M → **MR24** |
| Cor 4.5 (l.8385), 4.6 (l.8769), 4.7 (l.9045), 4.8 (l.9641) | group- and Frobenioid-theoretic monoids of Θ^{±ell}-, ΘNF-HTs; conjugate synchronisation; κ-sol pseudo-monoids; `M_mod` | M → **MR24** (+MR19) |
| Def 4.9 (l.9969), Cor 4.10 (l.10247), 4.11 (l.10649) | `F^{⊩▶×μ}`-strips; Frobenius-pictures; Θ×μ-links; étale-pictures | P (shell `RlfMuStrip`, `ThetaLinkIso`) → **MR25** |

### 4.3 IUT I (IUT I.txt, May 2020)

| Result | Content | Status |
|---|---|---|
| Def 3.1 (l.3106) | initial Θ-data; cites [GenEll] Def 3.3 (**text not available**), [EtTh] Def 2.1, Prop 2.2, Def 2.3, 2.5, [CanLift] Rem 2.1.1 | E with two weak spots → **MR1** |
| Ex 3.2 (l.3596), 3.3, 3.4, 3.5 | Frobenioids at bad / good / archimedean places; global realified | P (`Pt`-models) → **MR17**, **MR18**, **MR19** |
| Def 4.1–Cor 4.12, Def 6.1–Cor 6.12, Def 6.13 | D-prime-strips, NF / Θ / Θ± / Θell bridges, D-Θ^{±ell}NF HTs, processions (Prop 4.11, 6.9), étale-pictures (Cor 4.12, 6.10) | P (label layer E) → **MR20**, **MR22** |
| Ex 5.1 (l.6905) | global Frobenioids; (v) κ-coric structures **via [AbsTopIII] Thm 1.9** | M → **MR19** (needs MR9) |
| Def 5.2 (l.7662), Cor 5.3 (l.8228), Def 5.5, Cor 5.6 | F-prime-strips; isomorphism lifting (cites [AbsTopIII] Thm 1.9, Prop 3.2(iv), 5.8; [EtTh] Thm 5.6, 5.7, Prop 3.2, 5.1, 5.3, 5.5; [FrdI] Thm 5.2(iv), 6.4(i), Cor 5.7, Prop 5.6) | P (MR21, `Multiradial/PrimeStrip/`: Cor 5.3 (ii) bijective at `V^non`, (iii) surjective over all of `V`; `F ↦ F^⊢`, `F ↦ F^⊩` on isomorphism classes of strips; Cor 5.3 (ii) bijective over all of `V` (`PrimeStrip/ArcRigid.lean`), `V^bad` (iv) open; Θ-Hodge theaters (Def 3.6) and Cor 5.6 (i) in `HodgeTheater/ThetaHT.lean` with the tempered `F_v` as an abstract slot and Cor 5.3 (iv) a named input; Cor 5.6 (ii), (iii) open) → **MR21** |

### 4.4 [AbsTopI–III] (`~/iut-scratch/abstop/*.txt`)

| Result | Content | Status |
|---|---|---|
| [AbsTopIII] Thm 1.9 (l.1871) | NF-portion of the function field via Belyi cuspidalisation over sub-p-adic fields: steps (a) Belyi cuspidalisation ([AbsTopII] Cor 3.7), (b) `I_z ≅ μ_Ẑ(Π_U)` (Prop 1.4(ii)), (c) cuspidal principal divisors (Prop 1.6), (d) Kummer classes of NF-functions (Prop 1.8), (e) additive structure (Prop 1.3) | P (skeleton: `Reconstruction/Cusp/*`) → **MR8**, **MR9** |
| [AbsTopIII] Cor 1.10 (l.2086) | reconstruction of the function field for MLFs; (c) `μ(G_k) ≅ μ(Π_X)` | P → **MR9** |
| [AbsTopIII] Thm 1.11, Rem 1.11.3 | elementary birational reconstruction for Kummer-faithful fields; Rem 1.11.3: "the only non-elementary portion … is Belyi cuspidalization", which depends on [Mzk5] "e.g., in their use of p-adic Hodge theory" | context for Risk R1 |
| [AbsTopIII] §2: Def 2.1, Prop 2.2, Cor 2.3, Prop 2.5, 2.6 (l.2862), Cor 2.7 (l.2925) | Aut-holomorphic spaces; local linear holomorphic structure via elliptic cuspidalisation | M → **MR10** |
| [AbsTopIII] Def 3.1 (l.3281), Prop 3.2 (l.3580), 3.3 (l.3741), Cor 3.6 (l.4005) | MLF-Galois pairs, monoid cyclotomes, Kummer maps, unit Kummer maps, log-Frobenius compatibility | P (local invariants: `Reconstruction/Local`) → **MR9**, **MR11** |
| [AbsTopIII] Cor 5.5 (l.7306), Prop 5.7 (l.7868), 5.8 (l.8012), Cor 5.10 (l.8443) | log-shells, mono-analytic reconstruction, log-volumes | P/E (`Reconstruction/Local/LogShell*`, `Concrete`) → **MR11** |
| [AbsTopII] Cor 3.3, Def 3.5, Cor 3.7 (l.4217), 3.8 | elliptic / Belyi cuspidalisation. **Cor 3.7 hypothesis: "the rel-isom-DGC holds"** ([AbsTopI] Def 4.6(ii)) | P (elliptic step (b)) / M → **MR8** (needs **MR7**) |
| [AbsTopI] Lemma 4.5; [AbsAnab] Prop 1.2.1, Lemma 1.3.8 (**[AbsAnab] text not available**) | weights; group-theoreticity of `p`, the cyclotomic character, `Π_X ↠ G_k` | P (weights as hypotheses) → **MR3**, **MR9** |
| [LocAn] = [Mzk5] in AbsTopIII (`~/iut-scratch/papers/txt/The Local Pro-p Anabelian Geometry of Curves.txt`; Thm A l.104, truncated Thms A′, A′′ l.162, 174, isomorphism version in the Appendix l.5125) | relative p-adic Grothendieck conjecture (Hom form, sub-p-adic) | M → **MR6**, **MR7** |
| [TopSurr] Thm 4.12 (`~/iut-scratch/papers/txt/Topics Surrounding the Anabelian Geometry of Hyperbolic Curves.txt` l.2208–2220; proof sketch l.2221–2316, "entirely similar to the proof of Theorem A in [Mzk2]" = [LocAn], once one has Cor 4.10) | isomorphism version of the GC over generalized sub-p-adic fields: `Isom(X₁, X₂) → Isom_{Γ_K}(Π_{X₁}, Π_{X₂})/Inn` bijective. Source of the rel-isom-DGC in [AbsTopI] Ex 4.8 (i) (AbsTopI l.3032; "the rel-isom-DGC follows from [Mzk5], Theorem 4.12", l.3040–3041; [Mzk5] of AbsTopI is [TopSurr], bibliography l.4341) | M → **MR7** |

### 4.5 [EtTh] (`~/iut-scratch/wall/txt/The Etale Theta Function…txt`, Dec 2008)

| Result | Content | Status |
|---|---|---|
| Lemma 1.2, Prop 1.3, 1.4 (l.1306), 1.5 (l.1369) | coverings `Ÿ_N`, the étale theta function and its relation to the classical θ, theta cohomology | P (θ as series; Kummer classes of values only) → **MR14** |
| Thm 1.6 (l.1482) | tempered anabelian rigidity of the étale theta function; proof cites [SemiAnbd] Thm 6.5(iii), 6.6, 6.8, Cor 6.11, 6.12, [CanLift] Thm 2.4, Prop 2.7 | M → **MR14** (needs **MR13**) |
| Prop 1.8, Thm 1.10 (l.1941) | characteristic nature of coverings; constant multiple rigidity | P (algebraic core `normalized_iff`) → **MR14** |
| Def 2.1–2.13, Prop 2.4, 2.11, 2.12, 2.14, 2.15, Cor 2.9 (l.3162, labels of cusps) | mono- and bi-theta environments, symmetries, cusp labels | P (Prop 2.15, 2.11, 2.12 algebraic) → **MR15** |
| Cor 2.18 (l.4484), 2.19 (l.4942) | group-theoretic construction of mono-theta environments (proof via Props 1.8, 2.4, Cor 2.9, [AbsAnab] Lemma 1.3.8, 2.3); cyclotomic, discrete and constant multiple rigidity | P (abelian models) → **MR15** |
| §3–§5: Def 3.6, Prop 5.1, 5.5, Thm 5.6, 5.7, 5.10, Cor 5.12 | tempered Frobenioids; Frobenioid-theoretic theta environments and cyclotomic rigidity; category-theoreticity | P (shape only) → **MR18** |

### 4.6 [FrdI], [FrdII] (`~/iut-scratch/frd/*.txt`)

| Result | Status |
|---|---|
| FrdI Def 1.1–1.3 | **E** (`Frobenioid/Defs.lean`) |
| FrdI Thm 5.1, 5.2 | P (5.2(ii) and 5.1(i) for models; 5.2(iv) missing) → **MR16** |
| FrdI Thm 6.4(i) | **E** (`GlobalPic.lean`) |
| FrdI Thm 6.4(ii) | **E** for `C^⊩(K)` over `Pt`, every equivalence (`Frobenioid/Thm64.lean`, `GlobalRealified.thm64ii`); over `B(G)⁰`: MR16/MR19 |
| FrdI Prop 2.1 (naive Frobenius functor), Cor 4.10, 4.11 (l.4860, 4903), Thm 3.4, Prop 5.3, 5.6, Cor 5.7, Ex 6.3 | P: Thm 3.4(ii)–(v) **E** for model Frobenioids over `B(G)⁰` with torsion of every order (`Model.thm34_galois`, `thm34_galois_preservesBase`) and for `C^⊩`, archimedean over `Pt` (`GlobalRealified.thm34_full`, `Arch.thm34`); Cor 4.11(iii),(iv) **E** for `C^⊩` (`Cor411Rlf.lean`), as ordered sets for models (`DivOrder.lean`); Prop 2.1(i),(ii) **E** for models, (iii) for `C^⊩` (`NaiveFrob.lean`); Ex 6.3 over `Pt` **E** (`GlobalNonRlf.lean`: `GlobalFrobenioid`, `O^▷ = O^× = μ(K)`), Prop 5.3 for it (`realify`), `Prime(C^⊩) ≅ V` and `Ψ_Prime` (`GlobalPrime.lean`); Cor 4.10, Prop 5.6, Cor 5.7, Thm 3.4 for non-models / finite torsion: M → **MR16**; Thm 6.4(iii) **E** (`Thm64iii.lean`, with `Iut/NumberTheory` Lemma 6.5); Thm 6.4(iv): M (needs Thm 3.4 for the non-realified Frobenioid) |
| FrdII Thm 1.2, Ex 1.1/1.3 (p-adic Frobenioids over Galois bases), Def 2.1, Thm 2.4 (Kummer and reciprocity maps category-theoretic), Ex 3.3 (archimedean Frobenioids) | P: Ex 1.1(ii) over `B(G_K)⁰` **E** (`Frobenioid/PAdicGalois.lean`: `C^⊢_v` with `Φ = ℤ_{≥0}`, `C_v` with `Φ = ℚ_{≥0}`, `B(G/H) = (K̄^H)^× ×_{ord} Γ`; general `GaloisModel.lean`), `O^▷`, `O^×` (Thm 1.2), Thm 3.4(ii),(iii) for them (`PAdicGalois.thm34`); `G_E` slim and Thm 3.4(v) **E** (`PAdicSlim.lean`); Def 2.1 / Thm 2.4(i) Kummer part **E** at the level of cocycles (`KummerFrob.lean`: Frobenioid-theoretic Kummer cocycles = `kummerFun`, preserved by every equivalence); `G ≅ G'` (topological, up to inner) from `B(G)⁰ ≌ B(G')⁰` for profinite `G`, `G'` **E** (`Frobenioid/GaloisRecon.lean`: `OrbitObj.exists_continuousMulEquiv`); for `C^⊢(E) ≌ C^⊢(E')` the base functor is an equivalence and `G_E ≅ G_{E'}` **E** (`BaseEquiv.lean`, `PAdicRecon.lean`: `PAdicGalois.exists_continuousMulEquiv`); Kummer classes in `H¹(H, μ_n(A))` (`ContH1`, `H ⊆ Aut_C(A)`, factoring through `H_A`) and their compatibility with equivalences **E** (`KummerClass.lean`, `KummerClassFrob.lean`); identification with the Galois/LCFT Kummer class `KummerTheory.kummer` **E** (`KummerGalois.lean`); remaining: (N,H)-saturation (inflation `H_A → H`, LCFT `FiveTerm.inf₁/inf₂`), `F_N(A)`, the reciprocity map (`cupH1`, `pairingH1`) and its transport, Thm 2.4(ii), the reciprocity map and `F_N(A)` (transport of `PadicField.pairingH1`), Ex 3.3 angular-region Frobenioid over `Pt` (`K = ℂ`) **E** (`Frobenioid/Angular/`: `Angular.isFrobenioid` with all Def 1.3 clauses proved directly, Lemma 3.2(iv),(v), Ex 3.3(ii) object types, `O^▷(A) ≅ O^▷_ℂ`, Kummer structure into the MR10 field `RecField`); remaining for Ex 3.3: `C^pf`, `C^rlf`, the angular Frobenioid `A`, angloids `N`, `R`, Prop 3.4, 3.5, Thm 3.6 |
| FrdII §5 poly-Frobenioids | M → **MR17** (only as much as IUT uses) |

### 4.7 [SemiAnbd], [CombGC], [CanLift], [GalSect]

| Paper | Results used | Status |
|---|---|---|
| [SemiAnbd] (`~/iut-scratch/p13/semianbd.txt`) | Ex 3.10 (l.2053) pointed stable curves over p-adic fields; Thm 6.6 (l.3725), 6.8 (l.3917), 6.5(iii), Cor 6.11, 6.12 (used by [EtTh] Thm 1.6). §6 relies on [GalSect] (Thm 1.2, 1.3, Cor 2.6, 2.8, 3.2, Lemma 3.1) and [AbsAnab] Lemma 2.3 | P (tfg tree-tower CombGC, conditional) → **MR13** |
| [CombGC] (`p13/combgc.txt`) | Prop 1.2, 1.5, Thm 1.6 (graphicity). Cited in IUT I/II §2-type material, not in IUT III | P (tree-tower version) → **MR13** |
| [CanLift] (`~/orbicurve-cores/references/canlift.txt`) | Prop 2.7 / Rem 2.1.1 (cores): E (orbicurve-cores, `Anabelian/CanLift.lean`). Thm 3.6 (only in IUT II Remark 1.11.x): not needed | E |
| [GalSect] (`~/iut-scratch/papers/txt/Galois Sections.txt`; Thm 1.2 l.204, Thm 1.3 l.263) | needed for [SemiAnbd] §6, hence [EtTh] Thm 1.6, hence IUT II Cor 1.12 | M → **MR13** (needs MR7: [GalSect] uses [LocAn] "in essence", per [SemiAnbd] §6; to be verified now that the text is available) |

### 4.8 Classical prerequisites

| Item | Where needed | Status |
|---|---|---|
| Tempered π₁ and André's results | everywhere at `V^bad` | P (tfg; internal comparison only; no Berkovich comparison; temp-slimness and estrangement open) → **MR13** |
| Tate curves, θ, uniformisation, formal model | [EtTh] §1 | E (tate-curves-theta, formal-schemes `tateCurveModel`) |
| Étale θ on the formal Ÿ | [EtTh] §1 | M → **MR14** |
| LCFT incl. duality | local mono-anabelian, `μ_{ℚ/ℤ}(G)` | P (reciprocity E; general duality / H³ / transfer M) → **MR4** |
| Belyi's theorem | Belyi cuspidalisation | E (belyi) |
| Belyi cuspidalisation, elliptic cuspidalisation | [AbsTopIII] Thm 1.9, Cor 2.7 | M/P → **MR8** |
| p-adic GC [LocAn], p-adic Hodge theory | [AbsTopII] Cor 3.7; [GalSect] | M → **MR6**, **MR7** |
| Neukirch–Uchida | — | **not needed** ([AbsTopIII] Rem 1.9.5(i), l.1992: Thm 1.9 "does not logically depend on the theorem of Neukirch-Uchida") |
| GEA / formal GAGA | tame specialisation M2 (estrangement) | M → **MR12** |
| Stable / semistable reduction | tempered π₁, dual graphs | E (tfg `strongA`) |
| Galois cohomology (continuous `H¹`, `H²`, inflation-restriction, cd) | throughout | P (continuous-kummer-theory, LCFT) → **MR4**, **MR5** |
| Weil RH for curves over `F_q` / ℓ-adic weights | [AbsTopI] Lemma 4.5 weights; cusp vs. graph reconstruction | M → **MR3** |
| Structure of `π₁^et` of hyperbolic curves (`Π̂_{g,r}`, slim, centre-free, cusp inertia `≅ Ẑ(1)`) | everywhere | P (oka comparison E; `CuspidalPresentation` interface in generalized-albanese) → **MR2** |
| Kronecker ("integral everywhere ⇒ root of unity") | Prop 3.10(ii) | E (`nonInterference` via Mathlib) |
| [CM1] CM globalisation | [AbsTopIII] Appendix | E (cm-globalization; not pinned) |

---

## 5. Every current interface or shell, and the milestone that removes it

Classes:
- **(P)** a Prop field or hypothesis standing for a deep theorem;
- **(D)** data that IUT constructs, passed in;
- **(S)** a local-field or other stand-in for a Frobenioid or orbispace;
- **(W)** a weakened definition.

All paths are relative to `~/iut-wt-s2/Iut` unless a repo is named.

| # | file:line | Name — fields | Kind | Removed by |
|---|---|---|---|---|
| 1 | `Wall/EtaAlg.lean:95` | `EtaAlg` — `out` (l.107), `ind12_acts_on_S` (l.111), `etUnitOnly` (l.116), `realisation` (l.122), opaque `Side`, `model` | D+P | MR30 (superseded by `Multiradial.alg`; Wall stays as the Cor 3.12 track) |
| 2 | `HodgeTheater/Wall.lean:91,115,144` | `theaterAlg` (`out := lgp D S.1`), `theaterKummer := 1`, `chain` constant | D | MR30, MR27 |
| 3 | `Wall/MultiContainer.lean:100` | `MultiContainer` — `kum : Side → Scaling D`; `VCh := Region D` (l.114) | D+S | MR29, MR30 |
| 4 | `Wall/BPS.lean:69,175` | `GMData` (`G`, `M` arbitrary types); `ValBPS` (abstract line with pilots) | S | MR20, MR25 |
| 5 | ~~`HodgeTheater/PrimeStrip.lean:65,141–142`~~ | **removed (MR20 T8, 2026-11-03)**: `Kind` and `HodgeTheater/PrimeStrip.lean` are deleted. The `F`-/`F^⊢`-strip constituents are Frobenioids with base category, divisor monoid and structure functor (`Multiradial/PrimeStrip/Strip.lean` `FrobCat`, `SplitFrobCat`); isomorphisms are equivalences with base equivalences and `Φ`-isomorphisms compatible with pull-backs and with the structure functors (`FrobCat.Iso.commP`). Left: Cor 5.3 bijectivity (MR21); `PreservesBase` is proved for slim Galois bases (MR16), not for `Π_v` (slimness, MR13) | S | MR16 + MR20 |
| 6 | ~~`HodgeTheater/PrimeStrip.lean:281`~~ | **removed (MR20 T8, 2026-11-03)**: `galModel` is deleted; `G_v` of the strips is `Gal(\bar{ℚ}_p/ι K_v)` (`Multiradial/PrimeStrip/Local.lean` `Gv`), the base of `D^⊢_v = B(G_v)⁰`. Left: the identification with the decomposition group `decomp ⊆ Gal(F̄/K)` (H1, needed for `D^⊚`-poly-morphisms) | W | MR1, MR20, MR22 |
| 7 | ~~`HodgeTheater/PrimeStrip.lean:293,297`~~ | **removed from the prime-strips (MR20 T8, 2026-11-03)**: `padicModel`, `archModel` are deleted; `C_v`, `C^⊢_v` are Galois-model Frobenioids over `B(Π_v)⁰`, `B(G_v)⁰` (`Components.lean`), `C_v` at `V^arc` the angular-region Frobenioid with `κ_v` (`Arc.lean`). Left: H4 (`C_v` at `V^bad` = base-field hull of MR18's tempered Frobenioid of `X_v`), H5 (archimedean `D_v` on the fixed lattice `ℤ+ℤi`); the `Pt`-model `PAdic` is no longer used by any prime-strip (MR21's legacy `StripLift.lean` was deleted 2026-11-22) | S | MR17, MR18, MR20 |
| 8 | `HodgeTheater/FRlfGlobal.lean` (`DCirc`, `DCircPm`); `HodgeTheater/Wall.lean` (`gmToWall`) | **`FRlfStrip`, `OxMu` with `trivialMulDistribMulAction` removed (MR20 T8, 2026-11-03)**: `ThetaPmEllNFHT.Frlf` is the genuine `F^⊩`-prime-strip (`Multiradial/PrimeStrip/FRlf.lean`: `ρ_v` into the realified divisor monoids `Φ^rlf_{C^⊢_v}` of its `F^⊢`-strip), `Fmu` the `F^{⊢×μ}`-prime-strip with the natural Galois action (`Mu.lean`, `Full.lean`). **`DCirc`/`DCircPm` removed (MR22 T2, 2026-11-21)**: `ThetaPmEllNFHT.Dcirc`/`DcircPm` are categories equivalent to `B(C̲_K)⁰`, `B(X̲_K)⁰` (`Multiradial/Theater/Global.lean` `DCircCat`, `DCircPmCat`), isomorphisms are equivalences. Left: the wall's compact structure `compact := univ` (`gmToWall`, shell #4) | W | MR25 |
| 9 | `HodgeTheater/HodgeTheater.lean:150,174` | `ThetaPmEllNFHT` — `labels`, `F`, `Fsucc`, `Fgt`, `Dcirc`, `DcircPm`, `Frlf`, `Fmu` independent; `Iso` componentwise without compatibilities. **D-part replaced (WP-H1, 2026-12-22, `Multiradial/Theater/DHT.lean`)**: `DHT D` has the capsules `†D_T`, `†D_J` of `D`-prime-strips, `†D^⊚`, `†D^⊚±` and the `D-NF`- and `D-Θ^ell`-bridges as poly-morphisms of Galois categories, with the defining condition (conjugate to the model `phiNFStarEps`, `phiEllT` by isomorphisms, transport `Theater/Pull.lean`); `DHT.Iso` is compatible with both bridges; `ofThetaData` (index group = cusps of `X̲_K`), `nonempty_iso`, transported equivariance. Left for the D-part: `V^arc`, the `D-Θ^±`-bridge, the gluing `†D_J`/`†D_T` (Prop 6.7), chart independence and automorphism groups (Prop 6.6 (iii)) at object level; `ThetaPmEllNFHT` itself (F-part) is unchanged (WP-H2) | D | MR22 / WP-H1, WP-H2 |
| 10 | `HodgeTheater/HodgeTheater.lean:51`; `PmBridge.lean:83`; `Labels.lean:452,629` | `DThetaPmEllNFHT.lab : StarTorsor`; `LStrip := V → PmGroup` (labels as data, not computed from π₁) | D | MR22 (+MR15: EtTh Cor 2.9) |
| 11 | ~~`HodgeTheater/StripLift.lean:428,432`~~ | **removed (MR21 session 5, 2026-11-22)**: `StripLift.lean` (with `RigidDGalStrip.kappa`, rigidification as data) is deleted; Cor 5.3 (ii), (iii) are proved on the genuine prime-strips (`Multiradial/PrimeStrip/Cor53Bij.lean`, `Cor53Vdash.lean`). The κ-coric rigidification itself is R8 | D | MR21 |
| 12 | ~~`ThetaLink/PrimeStrip.lean`~~ | **removed (WP-Λ, PR #81, 2026-12-25)**: `RlfMuStrip`, `qStrip`/`gauStrip`, `unitIdent := refl` are deleted; superseded by WP-T's `Multiradial/ThetaLink/PilotStrip.lean` (pilot strips built from `D`) | S+D | done |
| 13 | ~~`ThetaLink/Link.lean`~~ | **removed (WP-Λ, PR #81)**: `ThetaLinkIso`, `ThetaLinkLGP`, `FrobeniusPicture` are deleted; the genuine link is WP-T's `thetaLink D C := Set.univ`, the horizontal arrows of the lattice `Iut.Multiradial.horiz`. Consumers moved: `ThetaLink/Wall.lean` (`LinkedChain` without a Frobenius-picture), `WallEquiv/Basic.lean` (`Lana91` over `thetaLink D 1`), the model `Thm311*` (fields dropped) | S+D | done |
| 14 | `ThetaLink/Wall.lean:160,166` | `LinkedChain.logShell : ∀ n, LogShellCompat D (kum n)` | P | MR29 (derived from constructed Kummer isos) |
| 15 | `LogLink/Local.lean:150` | `LocalLogLink` — `φ : k ≃+* k` on one local field | S | MR26 |
| 16 | `LogLink/Column.lean:59,61,63` | `LogColumn` — `link`, `kum` (holomorphic Kummer isos) as data | D+S | MR26, MR27 |
| 17 | ~~`LogLink/Lattice.lean`~~ | **removed (WP-Λ, PR #81)**: `LogLinkHT`, `LogThetaLattice` deleted. Genuine replacement: `Multiradial/Lattice/` (`HTLogLink`, IUT III Prop 1.3; `ht`, `vert`, `horiz` built from `D`; Thm 1.5 (i) proved under `Phase1StripHyp`). The model statements keep the local columns as `ModelColumns D` (`LogLink/ModelColumns.lean`, data of shell #16) | D | done |
| 18 | `LogLink/Arch.lean:128,169` | `ArchLogLink`, `ArchColumn` (ℂ instead of Aut-holomorphic orbispaces) | S | MR10, MR26 |
| 19 | `LogLink/Kummer.lean:248,252` | `LatticeKummer` — `kum`, `unit` (Prop: unit-inducedness) | D+P | MR29, MR30 |
| 20 | `LogLink/GalKummer.lean:361,368` | `AnabelianKummer` (`kum`, `anab`), `GalKummer` (`kum`, `gal`); "Kummer identifications are scalings" (README answer 3') | D+P | MR21, MR30 |
| 21 | ~~`LogLink/StripKummer.lean:168–178`~~ | **removed (MR21 session 5, 2026-11-22)**: `StripKummer` (`strip`, `coric`, `link`, `kum`, `scale`; a leaf of the P20 model) is deleted | D+P | MR21 |
| 22 | `LogLink/GalKummerAll.lean:535,544` | `FullKummer` (`non`, `arc`), `FullGalKummer`; archimedean radial normalisation as input | D+P | MR10, MR26 |
| 23 | `LogLink/Split.lean:303,308`; `Thm311LGP.lean:93` | `LGPColumn` (`gen`, `strict`, `kum_gen`), `LGPLattice` (`arc`, `kum_gen`) | D+P | MR28, MR29 |
| 24 | ~~`LogLink/Thm311Rest.lean:164–173`~~ | **removed (WP-Λ, PR #81)**: `BiCoricKummer` deleted with shell #13 (and `Thm15v`, `Thm311iii` (a), (b)); Thm 1.5 (iii) for the genuine lattice: horizontal part only (`horizCoric`) | D | done (vertical part of Thm 1.5 (iii) open, WP-Λ remainder) |
| 25 | `LogLink/Thm311Rest.lean` (`MonoThetaKummer`) | `MonoThetaKummer` — `envF`, `envD` (`MonoThetaEnv`), `inF`, `inD` (inputs of the Cor. 2.19(i) algorithm), `kum`, `perm`; `Compatible` (inputs respected; [EtTh] Cor. 2.18(i)) as hypothesis | D | MR23, MR28 |
| 26 | `LogLink/Thm311.lean:141`; `Thm311LGP.lean:126`; `Thm311Rest.lean:481,519` | `Thm311`, `Thm311LGP`, `Thm15v`, `Thm311iii`: Prop-structures (statements about the model) | (statements) | MR30 (replaced by theorems about constructed objects) |
| 27 | `LogLink/Thm311.lean:203` | `XiPrinciple` (Cor 3.12 Step (xi)) | P | **not in scope** (Cor 3.12); must not enter MR30 |
| 28 | `EtaleTheta/CyclotomicRigidity.lean` (`Env`, abelian model) | **removed (MR15 + MR14, 2026-10-26)**: `MonoThetaEnv` is [EtTh] Def. 2.13(ii) itself (allowlist entries retagged `def`); its model `Env.modelEnv` is constructed from the theta setting (`Env/Model.lean`), and LogLink (`Thm311Rest.MonoThetaKummer`) uses `MonoThetaEnv` with the nonabelian algorithm (`Env/CycRigidity.lean`, `Env/Inputs.lean`). The abelian `ModelAut`, `ModelTower`, `ArithEnv` were deleted by MR15; the abelian `Env` (`CyclotomicRigidity.lean`, allowlist entries `Env.Iso.map_D/map_S`) was deleted with shell #30 (MR14 run 7). The genuineness of the theta setting (`monoThetaEnv (Π^tp_X) ≅ modelEnv`) is MR15 Layer B (plan item 9) | D+S | MR15 (with MR14 for #30) |
| 29 | **P-PiYFIOpen (2026-12-23): the finite-index form is deleted.** The consumers of [EtTh] Prop. 2.11(ii) (`Env/CycRigidity.lean` `MonoThetaEnv.mu` = `openCentralizers`, `mem_openCentralizers_envY`; `Env/Reduction.lean` `muPow`, `quotD`; `Env/AutKernel.lean` `apply_mem_range_inlY_iff` for `≃ₜ*`, `PreservesMu`; `Env/Tower.lean` `muPow_eq_ker_redY`; all downstream files) recover `μ` from the centralizers of **open** subgroups and use only isomorphisms of topological groups (mono-theta environment isomorphisms are `≃ₜ*`). Their hypothesis is `TempSlim PY`. `EtaleTheta/TempSlimPiX.lean`: `TempSlimPiX` ([SemiAnbd] Ex. 3.10, published) ⇒ `TempSlim Π^tp_Y` (`tempSlim_piY_of_tempSlimPiX`) and Prop. 2.11(ii) / Cor. 2.19(i) (first step) for `Π^tp_Y[μ]`; `Env.tempSlim_piYU` gives `TempSlim Π^tp_Y̲` from `TempSlim Π^tp_X`. `FISlim`, `PiYFIOpen` (unpublished, possibly false) and the generic `fiSlim_of_*` reductions are deleted. `TempSlim (piYTemp hv)` for the genuine `Π_v` follows from `TempSlimPiX` at `X̲_v` (`tempSlim_piYTemp`, `MonoTheta/Genuine.lean`). `hG` of Prop. 2.14(i) **discharged** for `G = G_K` (`Env/Prop214.lean`) | hypotheses-as-arguments | P | MR13, MR15 |
| 30 | `EtaleTheta/ThetaClass.lean` | theta class as a model cocycle on a discrete group — **removed (MR14 run 7, 2026-10-26)**: `ThetaClass.lean` deleted; the class is `thetaClassTemp n ∈ H¹(Π^tp_Ÿ, μ_n)` (`EtaleTheta/ThetaTemperedClass.lean`), `Π^tp_Ÿ = Π^tp_Y ∩ Π^tp_{Ÿ'_2} ⊆ temperedPi1` of `X = E_q ∖ {O}` (`piYddotX`), the restriction of the tempered Kummer classes `κ^tp_n(η_j)` of the theta level units, independent of the level (`thetaClassTemp_eq`) and compatible in `n` (`transTemp_thetaClassTemp`), with the tempered naturality in the level from `ThetaTempered.lean`. C1 `LevelsDominated` (`Π^tp_Ÿ ≤ Π^tp_{Ÿ'_{N_j}}`) is **proved** for the Tate curve (`levelsDominated_tate`, `EtaleTheta/TemperedNGonInput.lean`, from the 2N-gon models `zM`, TFGD runs 6–9; P-LevelsDominated 2026-12-23: debts.txt line deleted) | S | MR14 |
| 31 | `Frobenioid/Global.lean:61`; `PAdic.lean:125`; `Arch.lean:84` | base `Pt` for all concrete Frobenioids. The `p`-adic Frobenioids over `B(G_K)⁰` now exist (`PAdicGalois.lean`); `padicModel` is gone from the prime-strips (MR20 T8); `PAdic.lean` is used only by `Frobenioid/Arch.lean`, `Counterexample.lean` (MR21's legacy `StripLift.lean` deleted 2026-11-22). `Pt` is IUT's own base for `C^⊩_mod` (IUT I Ex 3.5(i)) and `C_v`, `v ∈ V^arc` (IUT I Ex 3.4(i)); the archimedean `C_v` should be the angular-region Frobenioid of [FrdII] Ex 3.3, not the model of `Arch.lean` | S | MR17, MR19, MR20 |
| 32 | `Frobenioid/Tempered.lean:73`; `Tempered/EllB.lean` (`ActCompat`) | `TemperedFrobenioidData` (monoids as data); formerly `unitThetaGrp χ hs U` (`U` arbitrary). **Part 1 done (MR18 T7b, 2026-11-01):** `Φ₀` is `PrimeDiv.divMonoid` on the elliptic prime set `ℤ ⊕ Cusps` with `ℚ`-coefficients ([EtTh] Prop 3.2(i), Ex 3.9(iii)), and the theta divisors are the genuine divisors `BAn.ellDiv` of `Θ̈`, `Ü`, `q^{1/2}` (`Tempered/EllDiv.lean`); the old `ℤ`-valued `divMonoid χ` is deleted. **T10 preparation (2026-11-01):** `Tempered/EllB.lean`: `radData` with `B₀(G/H)` = the `H`-fixed log-meromorphic radicals, `radDiv` into `PrimeDiv.divMonoid`, kernel `O_K^×` (`radDiv_eq_zero_iff`), with the actions of `G` on `P` (`ρ : G →* Deck t`) and on `R` as explicit inputs and their compatibility `ActCompat` as a named hypothesis (a theorem for the deck action on `Mero K`, `actCompat_deck`). **Part 2 done (2026-11-01, run 11):** `thetaGrp`/`unitThetaGrp` deleted; `thetaData χ hval hs` (`Tempered/EllTheta.lean`) is `radData` for the deck action on `R = Mero K`, so `B₀` consists of genuine log-meromorphic functions (kernel `O_K^×`), `Θ̈`, `Ü`, `q^{1/2}` are elements of `B₀(Y)`, [EtTh] Prop 1.4(ii) holds in `B₀` (`pb_deck_bTheta`), and the former theta-monomial divisors are exactly the image of the theta monomials (`eq_div_thetaMono_of_isThetaShape`). **`ActCompat` discharged for the genuine analytic action (run 11):** `Tempered/EllGal.lean`, `actCompat_galDeck` for any `γ : G →* GalDeck t = Deck t ⋊ IsoAut t` (Galois on coefficients × deck scalings), so the only remaining input is `γ` itself. `L`-descent: `Tempered/EllDescent.lean`, `radDataL` (`B_L` = elements defined over `L`, kernel `O_L^×`, `radDivL_eq_zero_iff`) for actions defined over `L` (`IsLRat`). **Radical layer `n > 1` (run 12):** `Tempered/EllRad.lean`, `actCompat_galDeckRad` for `G` acting through `γ : G →* ExtGalDeck t R` (the group of all extensions of the Galois × deck action to the radical field; onto `GalDeck t`, kernel `Gal(R/Mero K)`: the extension is not canonical), `l`-th roots of `Θ̈` (`deck_thetaRoot`), `L`-radicals with kernel `yⁿ ∈ O_L^×` (`radDivRadL_eq_zero_iff`). **T7c iut side (run 13):** `Tempered/EllTate.lean` (tfg pin ≥ 9550c1f): Tate parameter of `TateObject.Data` (`IsTateParam`, unique), deck part `tateDeck : Π^tp_X →* Deck t` from `character₂` (index `-χ`), `tateGalDeck σ hσ`, a genuine `gammaChi τ : Π^tp_X →* ExtGalDeck t R` through `χ`, and the `Π^tp`-equivariant comparison `tatePrimeMap : TateCompC ⊕ CuspSet → EllPrime t` (bijective on components; only the `C`-sheets of tfg's `Bool × ℤ` are components). **Analytic–schematic comparison on `X'` (run 14):** `Tempered/TateMero.lean` (Tate's `x(U)`, `y(U)` in `Mero K`, `K(E_t) ↪ Mero K`, deck invariance, the `2`-torsion point `U = s`, the analytic Kummer function `√(x - e)`) and `Tempered/EllTateAn.lean` (`tateDeck g` fixes `K(E_t)` and acts on `√(x - e)` by the `ℤ/2`-part of `character₂ g`; for decomposition-group elements this is their Galois action on `√c`; `gammaMero`, a genuine Tate lift on `RR = Mero K`). **Run 15:** `Tempered/TateStab.lean` (`Deck t` and `s^ℤ` are exactly the scalings fixing `K(E_t)`, resp. `K(E_t)(√(x - e))`: `scale_comp_tateFieldHom_iff`, `scale_fix_X'_iff`) and `Tempered/TateGalMero.lean` (Galois equivariance `gal_comp_tateFieldHom` of `K(E_t) → Mero K`; `σ` fixing `φ(F)` fixes the `F`-curve of `D`, `gal_dataRingHom`; the Tate action of `Π^tp_X` on `K(X') ⊆ Mero K`, `galDeckHom_tateGalDeck_kumM`/`_tateFieldHom`). **The Galois part `σ` is constructed (run 15):** `Tempered/TateGalSigma.lean`, `sigmaTemp = galToIsoAut ∘ piToGk ∘ tempToPi` for `K` the completion of `k̄` (isometric extension of `G_k`), `tateGalDeckK`; `Π^tp_X` fixes the `k`-curve of `D` inside `Mero K` (`galDeckHom_tateGalDeckK_dataRingHom`); `Tempered/TateFrobK.lean`: the action is defined over `k` (`isLRat_tateGalDeckK`), so `tateFrobK = radDataL` is the tempered Frobenioid data on `Π^tp_X` over `k` (unramified layer, kernel `O_k^×`); `Tempered/TateThetaK.lean`: `Θ̈`, `Ü`, `q^{1/2}` are elements of `B₀(Ÿ)` of `tateFrobK` (`bThetaK`, `bUK`, `bOneK`), and [EtTh] Prop 1.4(ii) holds for the Tate action (`galDeckHom_tateGalDeckK_thetaDd`). Open: a lift to radical layers (needs the comparison of all tempered coverings), and the cusp hypothesis `CuspDecompFix` ("CuspSet = geometric cusps") | D+S | MR18 |
| 33 | `Frobenioid/Theoreticity.lean:63,75` | `PreservesFrobeniusStructure`, `PreservesBase`: conclusions of FrdI Thm 3.4, unproved | P | MR16 |
| 34 | `Reconstruction/Cusp/Belyi.lean:44,46` | `CuspData.inertia` given — **removed (MR8.8, 2026-10-23)**: `Cusp/BelyiSpec.lean` gives the genuine cusp data `arithCuspData` (cuspidal inertia groups `arithCusps` of `Π_U`, `CuspData.Iso.ofExtIso`), filling a closed point = the group-theoretic filling (`ker_fillMap_eq_closure_kernel`), and `belyiCuspSpec`, `belyiCuspSpec_oncePunctured` ([AbsTopII] Cor 3.7 (a), (b), Cor 3.8 from curves-jacobian's `belyiCusp_spec`). Also `ellipticCuspSpec_oncePunctured` ([AbsTopII] Cor 3.3 (iii)(a), `N = 2`; step (a) of `Cusp/Elliptic.lean`). Debt: `hDGC : ∀ k, RelIsomDGC.Exists k` (the existence half of the rel-isom-DGC, [LocAn] Thm A / [TopSurr] Thm 4.12) as the only theorem argument, removed by MR7 (uniqueness is proved in curves-jacobian da434f1); open: [AbsTopI] Lemma 4.5 (v) (an isomorphism `Π_X ≃ₜ* Π_{X'}` over `G_K` preserves cusps), needed for functoriality in all `≃ₜ*` | D | MR8, MR9 |
| 35 | `Reconstruction/Cusp/Weights.lean:121` | `powEquiv_mul_of_weights (hu hl : IsQCyclotomic …)` | P | MR3, MR9 |
| 36 | `Reconstruction/Local/LogVolumeLCFT.lean:54`, `LogLink/Galois.lean` | `hball` (two norms have the same unit ball) — **removed (MR11)**: it is a theorem for every field carrying both structures (`Reconstruction/Local/UnitBall.lean`, `hball_auto`; no continuity assumption), and the main results have hypothesis-free versions (`LogShellMono.lean`: `measure_logShell_eq_auto`, `logVolume_logShell_eq_auto`, `image_logTensor_monoLogShell_auto`) | P (mild) | MR11 |
| 37 | `Anabelian/Local.lean` | `IsThetaRootModel := IsTypeOneZModPM` (stand-in for [EtTh] Def 2.5) — **refined (MR1, 2026-12-22)**: now `IsTypeOneEllTors ℓ X ∧ X.M = S.graphLine ℓ` ([EtTh] Def 2.5(i) + Def 2.1 in the record model; `isThetaRootModel_iff_resid_ker` with the graph character `TateStructure.resid`). Left: the form on the genuine tempered π₁ (`Π^tp_{X̲} = ` preimage of `ℓℤ` under the graph character `Π^tp_X → ℤ`, `Δ_X^ell ≅ E[ℓ]`), which needs a comparison of the finite étale level with the tempered `ℤ`-covering of the Tate curve (an input of the same kind as C1 `LevelsDominated`, which is proved for the Tate curve by explicit `2N`-gon models, `levelsDominated_tate`) | W | MR13/MR14 |
| 38 | `Cor312/ThetaData/LocalConditions.lean:203` | `LocalThetaData.decomp` (arbitrary closed subgroup) — **removed (MR1)**: `decomp := decompGroup` is a definition, `LocalThetaData.decomp_eq` | W | MR1 |
| 39 | ~~`Anabelian/Existence.lean:382`~~ | `orbicurveData (hcore : …HasCoreUniversally F E)` — **removed (MR1, 2026-12-22)**: the existence construction takes `j(E) ∉ excJ` and derives the core condition (`hasCoreUniversally_of_j`, from `OrbicurveCores.canLift27`) | P | MR1 |
| 40 | `Cor312/RightHandSide.lean:88`; `Concrete/ThetaRegion.lean:273` | `RHSData.thetaPilot` (input); `thetaPilotOn` hand-built | D | MR30: prove the possible images of the constructed Θ-pilot under `alg` lie in `thetaPilotOn` ("VCI-check" in Lean). The comparator challenge stays unchanged |
| 41 | `WallEquiv/NonDerivable.lean:106` | `Thm311Package` (abstract numeric package) | D | superseded at MR30; kept as a meta-result |
| 42 | tfg `SemiAnbd/TreeTowerCompact.lean:199`, `Andre/TempSlim.lean:70`, `SemiAnbd/TreeTower.lean:327`; origin/main `Andre/WildEstrangement.lean:59,65`, `Andre/TateWildFin.lean:157` | `Estranged`, `VerticialTempSlim`, `PSCAdj`, `WildEstrangement`, `TameEstrangement`, `TateWildFin` | P | MR12, MR13 |
| 43 | LCFT `Duality/Statements.lean:195,209,233`, `Duality/H3Vanishing.lean:211`, `Duality/H3Inflation.lean:187` | `TateDualityFor`, `LocalTateDuality`, `LocalEulerCharacteristic`, `LocalH3Vanishing`, `H3FiniteLevelVanishing` | P | MR4 |
| 44 | generalized-albanese `Pi1/Profinite.lean` | `CuspidalPresentation` (π₁^et(Y_k̄) ≅ Π̂_{g,n}), `CurveDivisorData`, `BoundaryEvaluation` | P | MR2 |
| 45 | `Concrete/LocalConstruct/IndAut`; `LocalLogShell` (`(2p)⁻¹ log(1+𝔪)`); arch container (`WallEquiv/VcI.md`: exceeds IUT IV Step (vii) by `((m−1)/2)·log 2` per packet) | deliberate deviations from Ism / `(p*)⁻¹ log 𝒪^×` / IUT's archimedean container | W | MR29 (match IUT III's definitions exactly; `logShell_eq_range_logU` already shows equality of the two log-shells) |

**Not shells; these stay:**
- `IsFrobenioid` (`Frobenioid/Defs.lean:243`), a definition with clause-fields;
- `GMIso.equivariant` / `compact`;
- `IsInitialThetaGlobalData` and `AdmissiblePrimeData`, which are the *defining* conditions of Θ-data;
- pi1 `CanLift27` and orbicurve-cores `CanLift27Genuine`, which are discharged;
- `Anabelian/Genuine/Theory.lean:38` (`SgenC` junk in char p), harmless because IUT is char 0.

---

## 6. Milestones

**Columns.**
- **Size:** k lines of merged Lean (low–high) / agent-days (low–high). Method in §10.
- **Repo:** where the code belongs (UPDATE 17a). "new" means the session lead must ask Christian through `QUESTION:` before creating a repo.
- **Done when:** the Lean statement shape, with no `sorry`, standard axioms only, and lint (§1.3) clean for the milestone's files.

### 6.0 Infrastructure

**MR0 — Target spec and shell lint.**
- **Content:**
  - a precise Lean specification of the output types: `MRRep`; the (Ind1)/(Ind2) action as a group action and `MRRep` as its orbit type; (Ind3) as an upper-semi relation on regions.
  - The spec must fix what "algorithm functorial in processions" and "up to (Ind1)–(Ind3)" mean formally. Remarks 3.11.1–3.11.4 are read for this. Remark 3.11.4(i) ("forgetting the labels" ⇒ "up to roots of unity").
  - Also: `scripts/shell_lint.sh` with its allowlist, and `Plans/MultiradialTarget.md`.
- **Refs:** IUT III Thm 3.11 (l.10335–10865), Rem 3.11.1–3.11.4, Cor 3.12 Steps (iv), (x).
- **Depends on:** none. **Status:** M. **Size:** 1–2 k / 2–3.
- **Repo:** iut (`Iut/Multiradial/Spec.lean`, `Plans/`).
- **Done when:** `Iut/Multiradial/Spec.lean` compiles with the *types* (`structure MRRep`, `def Ind12Action`, `def UpperSemi`) and the lint runs in `.orchestra/validation.sh`.

**MR1 — Genuine initial Θ-data.**
- **Content:**
  - require `LocalThetaData.decomp v` to be the decomposition group of `v`;
  - replace `IsThetaRootModel` by [EtTh] Def 2.5 / Def 2.1 (type `(1, ℓ-tors)^±`) in the record model `(E, ℓ, M, ±)` (done: `IsTypeOneEllTors ∧ M = graphLine`); the form on the genuine tempered π₁ (shell #37) is **moved to MR13/MR14**;
  - derive `hcore` from `canLift27`;
  - keep the comparator challenge unchanged; add a bridge lemma if the Concrete proofs need the old fields.
- **Refs:** IUT I Def 3.1 (l.3106); [EtTh] Def 2.1 (l.2382), 2.5 (l.2756).
- **Depends on:** none. **Status:** P. **Size:** 3–6 k / 3–5.
- **Repo:** iut (`Cor312/ThetaData`, `Anabelian`).
- **Done when:** `theorem LocalThetaData.decomp_eq (v) : L.decomp v = decompositionGroup v` without hypotheses beyond `D`; `hcore` derived from `canLift27` (shell #39 gone); `IsThetaRootModel` is [EtTh] Def 2.5(i) in the record model (`Orbicurve.isThetaRootModel_iff_resid_ker`). Shells #6, #38, #39 are gone; shell #37 is refined and its genuine-π₁ form (`IsThetaRootModel_iff_EtTh : … ↔ EtTh.IsType1EllTorsPm …` on `temperedPi1`) is moved to MR13/MR14.

### 6.1 Classical foundations (mostly outside iut)

**MR2 — π₁ of hyperbolic curves in characteristic 0.**
- **Content:**
  - `π₁^et(X_{k̄}) ≅ Π̂_{g,r}` (via oka's `etaleFundamentalGroupEquivCompletion` and invariance under extension of algebraically closed fields);
  - slimness, centre-freeness, cuspidal inertia `≅ Ẑ(1)`;
  - the exact sequence `1 → Δ_X → Π_X → G_k → 1` with outer action;
  - `Π_X ↠ G_k` group-theoretic for MLFs and NFs (as used in [EtTh] Cor 2.18 via [AbsAnab] Lemma 1.3.8);
  - discharge `CuspidalPresentation`.
- **Refs:** [AbsTopI] §0–§2, [AbsAnab] Lemma 1.3.8 (text not available).
- **Depends on:** none. **Status:** P. **Size:** 15–30 k / 15–30.
- **Repo:** pi1 (+oka, generalized-albanese).
- **Done when:** `theorem Pi1.hyperbolic_presentation (X) : Nonempty (geomPi1 X ≃ₜ* surfaceGroupCompletion g r)`, `isSlim`, `cuspInertia_equiv_ZHatOne`, and `theorem quotient_G_k_groupTheoretic`, an algorithm `Π ↦ Δ` commuting with all `≃ₜ*`.

**MR3 — Weights.**
- **Content:**
  - RH for curves over finite fields (eigenvalues of Frobenius on `T_ℓ Jac` have absolute value `√q`; Weil, via Jacobians or Bombieri–Stepanov);
  - ℓ-adic weight filtration of `Δ_X^ab` for curves over p-adic fields with semistable reduction;
  - discharge of `Weights.lean:121`.
- **Refs:** [AbsTopI] Lemma 4.5; [AbsTopIII] Thm 1.9(b) / Prop 1.4(ii).
- **Depends on:** MR2. **Status:** M (no Hasse–Weil anywhere). **Size:** 25–50 k / 25–50.
- **Repo:** **new** (`weil-curves`) or elliptic-curves; QUESTION.
- **Done when:** `theorem Weil.abs_eigenvalue (C : SmoothProjCurve 𝔽_q) : ∀ α ∈ frobEigen C ℓ, ‖α‖ = √q` and `theorem weights_cusp_vs_compact (X/k) : IsQCyclotomic … 2 ∧ … 1`.

**MR4 — LCFT completion.**
- **Content:**
  - `H³ = 0` (Tate's `H³(Gal(L/K'), L^×) = 0`), hence cd 2;
  - general local Tate duality and the Euler characteristic;
  - the transfer (Verlagerung) compatibility of the Artin map, for `μ_{ℚ/ℤ}(G) = lim (H^ab)_tors`.
- **Refs:** [AbsTopIII] Thm 1.9 remarks ([NSW] Thm 7.1.8); [AbsAnab] Prop 1.2.1 (not available).
- **Depends on:** none. **Status:** P. **Size:** 8–15 k / 6–12.
- **Repo:** local-class-field-theory.
- **Done when:** `PadicField.localTateDuality : LocalTateDuality`, `localEulerCharacteristic`, `localH3Vanishing` proved; `artin_transfer : artin L ∘ … = transfer …`. Shell #43 is gone.

**MR5 — Kummer theory for curves.**
- **Content:**
  - `H¹(Π_U, μ_Ẑ(Π_U))`;
  - injectivity of the Kummer map on `K^×` of the function field for Kummer-faithful bases;
  - cuspidal principal divisors and Kummer classes of NF-functions and NF-constants ([AbsTopIII] Prop 1.4, 1.6, 1.8);
  - Kummer theory on tempered coverings (for MR14).
- **Refs:** [AbsTopIII] Def 1.5, Prop 1.4, 1.6, 1.8.
- **Plan:** continuous-kummer-theory `Plans/MR5Plan.md` (dependency direction curves-jacobian → CKT → pi1).
- **Progress (CKT main b4003d6):** [AbsTopIII] Def 1.5 (torally Kummer-faithful; ℚ, number fields, `p`-adic fields), Prop 1.6(i), the cusp-residue part of Prop 1.6(iii), Prop 1.8(ii) (`s_x^*κ_U(u) = κ_k(u(x))` given `D_A ↠ Gal(κ(A)/k)`).
- **Depends on:** MR2. **Status:** P. **Size:** 15–25 k / 12–20.
- **Repo:** continuous-kummer-theory.
- **Done when:** `theorem kummer_injective (U/k Kummer-faithful) : Function.Injective (kummerMap U)`; `theorem principalDivisor_iff : c ∈ P_U ↔ …` (AbsTopIII Prop 1.6(ii)).

**MR6 — p-adic Hodge theory sufficient for [LocAn].**
- **Content:** Tate's theorem on p-divisible groups (Hodge–Tate decomposition of `T_p` of abelian varieties with good reduction), the Hodge–Tate decomposition of `H¹_et` of curves over p-adic fields, and whatever further comparison input [LocAn] uses.
  - **Scoping first (MR6a):** list the exact inputs of [LocAn] (text now local: `~/iut-scratch/papers/txt/The Local Pro-p Anabelian Geometry of Curves.txt`).
- **Refs:** [LocAn] = Mochizuki, Invent. Math. 1999 ([Mzk5] in AbsTopIII bibliography l.9468); [AbsTopIII] Rem 1.11.3.
- **Depends on:** none (Mathlib `B_dR` start). **Status:** M. **Size:** 150–400 k / 150–400.
- **Repo:** **new** (`padic-hodge`); QUESTION.
- **Done when:** `theorem hodgeTate_curve (X/K) : H¹_et(X_K̄, ℚ_p) ⊗ ℂ_p ≃ (H⁰(Ω¹) ⊗ ℂ_p(−1)) ⊕ (H¹(𝒪) ⊗ ℂ_p)` Galois-equivariantly, plus the further statements listed by MR6a.

**MR7 — Mochizuki's relative p-adic GC.**
- **Content:** the Hom / Isom version for hyperbolic curves over sub-p-adic fields, in the form "rel-isom-DGC holds" ([AbsTopI] Def 4.6(ii)) that [AbsTopII] Cor 3.7 assumes.
- **Refs:** [LocAn] Thm A (`papers/txt/The Local Pro-p Anabelian Geometry of Curves.txt` l.104); [TopSurr] Thm 4.12 (`papers/txt/Topics Surrounding…txt` l.2208), the isomorphism version cited by [AbsTopI] Ex 4.8 (i) (l.3040–3041); [AbsTopI] Def 4.6; [AbsTopII] Cor 3.7 (l.4217).
- **Depends on:** MR6, MR2, MR3. **Status:** M. **Size:** 60–150 k / 60–150.
- **Repo:** curves-jacobian, `CurvesJacobian/LocAn/` (Christian, Zulip #924). `RelIsomDGC` is split into `Exists ∧ Unique` (belyi 7206d78); the uniqueness half is proved (inner rigidity, curves-jacobian da434f1), and MR8/iut assume only `RelIsomDGC.Exists`.
- **Done when:** `theorem relIsomDGC (k sub-p-adic) : RelIsomDGC k`, where `RelIsomDGC` is a `def … : Prop` stating that open outer isomorphisms over `G_k` come from scheme isomorphisms, uniquely.

**MR8 — Elliptic and Belyi cuspidalisation.**
- **Content:**
  - group-theoretic construction of `Π_U ↠ Π_Y` for `U = Y ∖ {NF-points}` and of NF-point decomposition groups;
  - complex / Aut-holomorphic version of elliptic cuspidalisation for MR10;
  - removes `CuspData.inertia` as input.
- **Refs:** [AbsTopII] Cor 3.3 (l.3956), Def 3.5 (l.4142), Cor 3.7 (l.4217), Cor 3.8; [AbsTopI] Def 4.6, Thm 4.7.
- **Depends on:** MR7, MR2, belyi (E). **Status:** P (elliptic step (b)). **Size:** 20–40 k / 15–30.
- **Repo:** belyi (cuspidalisation) + iut `Reconstruction/Cusp`.
- **Done when:** a `def belyiCusp (Π : ExtGSAFG) : …` with `theorem belyiCusp_spec (X strictly Belyi) : belyiCusp (Π_X) ≅ (Π_U ↠ Π_Y, {D_x})`, functorial in `≃ₜ*`. Shell #34 is gone.
- **Status (2026-10-23):** MR8.5/8.6 done in curves-jacobian (`belyiCusp_spec`, `cor38_exists`, `cor38_unique`, Cor 3.7 (c) `cor37c`; only input `hDGC` = MR7, now `RelIsomDGC.Exists` only). MR8.8 done: iut pins curves-jacobian (da434f1 since 2026-10-23, with belyi 7206d78) and `Reconstruction/Cusp/BelyiSpec.lean` consumes `belyiCusp_spec`, `belyiCusp_spec_oncePunctured`, `ellipticCusp_spec_oncePunctured`; shell #34 removed; the only input is `RelIsomDGC.Exists` (MR7). Functoriality is in isomorphisms of cuspidal extensions (cusp-preserving by definition); [AbsTopI] Lemma 4.5 (v) is open. MR8.7 (Cor 3.3) in progress in curves-jacobian.

**MR9 — Mono-anabelian reconstruction.**
- **Content:** [AbsTopIII] Thm 1.9 steps (a)–(e) (NF-portion of the function field), Cor 1.10 (MLF function field, `μ(G_k) ≅ μ(Π_X)`), Prop 1.3 (additive structure), Prop 3.2, 3.3 (monoid cyclotomes, unit Kummer maps, `Isom(MLF pairs) ↪ Isom(Π, Π*)`), [AbsTopI] Lemma 4.5 weights, `μ_{ℚ/ℤ}(G)`.
- **Refs:** above, plus [AbsAnab] Prop 1.2.1 (not available).
- **Plan:** `Plans/MR9Plan.md` (exact [AbsTopIII] §1 statements with T3 line numbers — Thm 1.9 is at l.2109, Cor 1.10 at l.2352 —, dependency map, step list U1–T2).
- **Progress:** U1, Uchida's lemma (Prop 1.3), algorithm side and functoriality (`Reconstruction/Uchida/Basic.lean`, `Iso.addRel_iff`); U2, its correctness for function fields over algebraically closed `k` (`Reconstruction/Uchida/FunctionField.lean`, `ofFunctionField.addRel_iff`, `addRel_iso_iff`; curve side in weil-curves `FunctionField/LinearSystem`, now an iut dependency); C1, the maximal cuspidally central quotient and its transgression, with the Θ-approach (`Reconstruction/Cusp/CuspCentral.lean`, `CuspTransgression.lean`); L1, Cor 1.10(a), (b), (d) at the MLF level (`Reconstruction/Local/Cor110*.lean`); C1 bridge to geometry: the model `F̂ ↠ SurfGrp g` with `cl⟨rel⟩`, `relSub`, `cuspCentralKer` is the geometric `π₁(X ∖ {x}) ↠ π₁(X)` with `I_x`, the kernel and `cl⁅ker, π₁⁆` (`Cusp/SurfaceGeom.lean`, `exists_fhat_equiv`, from curves-jacobian's MR5 S1d); after the coordinated pin train (2026-10-22: pi1, belyi, oka, tfg, orbicurve-cores, CKT, formal-schemes, elliptic-curves, curves-jacobian a258c15), the model `Π̂_{g,0}` is `pi1`'s (`Cusp/SurfacePi1.lean`, `surfPi1Equiv`). Thm 1.9 (c) (`Thm19/CuspPrincipal.lean`, unconditional over number fields and `p`-adic fields since the cj pin 995a389), (d) (`Thm19/NFKummer.lean`, Prop 1.8 as equivalences) and (e) for the NF-portion (`Thm19/NFAdditive.lean`: `F_NF` is a function field over `k̄_NF`, Uchida on it, `ord` at NF-points agrees with `F k̄`).
- **Depends on:** MR3, MR4, MR5, MR8. **Status:** P (`Reconstruction/Local/*`, `Reconstruction/Uchida`). **Size:** 25–45 k / 20–35.
- **Repo:** iut `Reconstruction`.
- **Done when:** `def recFunctionField (Π) : Field` with `theorem recFunctionField_equiv (X/k) : recFunctionField Π_X ≃+* K_X^NF` (Thm 1.9) and `recMLF … ≃+* k̄` (Cor 1.10), each functorial (`map` over `≃ₜ*` with `map_id`, `map_comp`, and compatibility with base change). Shell #35 is gone.

**MR10 — Aut-holomorphic spaces and the archimedean reconstruction.**
- **Content:** Aut-holomorphic spaces and orbispaces; reconstruction of the local linear holomorphic structure via elliptic cuspidalisation; archimedean Frobenioids [FrdII] Ex 3.3; angular and radial log-volumes; radial normalisation (removes the input of `FullKummer`).
- **Refs:** [AbsTopIII] Def 2.1, Prop 2.2, Cor 2.3, Prop 2.5, 2.6, Cor 2.7–2.9; IUT I Ex 3.4, Def 5.2(viii); IUT III Prop 1.2(vii), Rem 1.2.1(ii).
- **Depends on:** oka (E). **Status:** M. **Size:** 20–40 k / 15–30.
- **Repo:** oka (complex analysis) + iut `Multiradial/Arch`.
- **Done when:** `def AutHol.recField (X : AutHolSpace) : …` with `theorem recField_equiv : … ≃ ℂ` (up to conjugation) for elliptically admissible `X`. Shells #18, #22 (arch) are gone.
- **Status (2026-10-24):** planar part done (`Iut/AutHolomorphic/`); Cor 2.7 (c)–(e) for the complex torus (`Elliptic/`, main `e8dce3b`); [AbsTopIII] Prop 2.2 (i) and Cor 2.3 (i) for open subsets of `ℂ` (`Disc/`, `LocalRC.lean`, main `10a5ee0`; elementary proof of the normaliser statement instead of Cartan, Riemann mapping from oka). Next: Cor 2.3 (i) in torus charts, the group law on `OnePoint E` (Cor 2.7 (b)/(c)), `A_p` for an abstract `(E, A) ≅ E_Λ`; see `Plans/MR10Plan.md` §6.

**MR11 — Log-shells in Galois / Frobenioid form.**
- **Content:**
  - log-shells and mono-analytic log-volumes on `O^{×μ}_{k̄}` with the `G_v`-action, not only the `G_v`-invariants;
  - Ism at the `O^{×μ}_{k̄}` level;
  - the log-Frobenius compatibility (log-Frobenius functor).
  - Most of this is a re-packaging of `Reconstruction/Local/LogShell*` and `Concrete/LocalConstruct`.
- **Refs:** [AbsTopIII] Cor 3.6, Cor 5.5, Prop 5.7, 5.8, Cor 5.10.
- **Depends on:** MR4. **Status:** P/E. **Size:** 8–15 k / 6–10.
- **Repo:** iut `Reconstruction` + padic-log-volume.
- **Done when:** `def monoLogShell (G : ProfiniteGroup) (hG : IsMLFGroup G)` with `theorem monoLogShell_equiv : … ≃ logShell k` equivariantly, and `logVol_monoLogShell`. Shell #36 is gone.
- **Status (Done-when met):** `Reconstruction/Local/LogShellMono.lean`: for every `ψ : G ≃ₜ* Gal(Ω/k)` (the MLF-Galois input), `monoLogEquiv ψ : ℚ ⊗ 𝒪^×(G) ≃+ k`, `monoLogShellEquiv ψ : monoLogShell G ≃ logShell k p`, equivariant for `Aut(G)` (`monoLogEquiv_unitsQEquiv`, through `galLogEquiv`), `monoLogVol G` (group-theoretic) and `logVol_monoLogShell` (= normalised Haar log-volume, [AbsTopIII] Prop 5.8 (iii)). `Reconstruction/Local/LogShellGalois.lean`: `log_k : k∼ = ℚ ⊗ 𝒪^{×μ}_Ω ≃+ Ω` ([AbsTopIII] Def 3.1 (i)), natural in `ℚ_p`-embeddings (`logEquivMu_kTildeMap`: log-Frobenius functor ≅ id, Def 3.1 (iv)) hence `G_k`-equivariant; `(k∼)^{G_E} ↔ E`; lattices and log-shells `logShellTilde E` with `log_k(logShellTilde E) = 𝓘_E` for all finite `E`; `Ism p Ω k` (IUT II Ex 1.8 (iv), without the continuity condition) preserves all `𝓘_E`, the subfields `E`, commutes with `G_k`, contains the inversion (acting by `−1`); `image_galoisMonoLog`: `𝓘(G)` sits in `(k∼)^{G_k}` as `logShellTilde k`. `PadicValued.lean`: canonical complete `Valued ℤᵐ⁰` structure (norm = spectral norm) on every finite `K/ℚ_p`; every `ℚ_p`-embedding is continuous. Shell #36 removed. `𝒪^×_{k̄}(G)` from `G` alone: `Reconstruction/Transfer.lean` (transfer as a product over any section, **transitivity** `transfer_transfer`, naturality under isomorphisms, **continuity** for open subgroups, `verAb : H^ab → K^ab` with `verAb_verAb`, `verAb_self`), `Reconstruction/Local/UnitsColimit.lean` (`AbBar G = lim→_U U^ab` along the transfer, `unitsBar G` generated by the images of `abUnits U`, functoriality `barMap`/`barEquiv` for `G ≃ₜ* G'` preserving `unitsBar`, the `G`-action `barConj`, `U` acts trivially on the image of `U^ab`), `Reconstruction/Local/UnitsColimitGalois.lean` (for `G_k`: `verAb_units` — the transfer maps `abUnits U` into `abUnits V` compatibly with `𝒪^×_{E_U} ⊆ 𝒪^×_{E_V}`, from `PadicField.artin_transfer`; `unitsBarEquiv : unitsBar G_k ≃* 𝒪^×_Ω`). `unitsBarEquiv` is `G_k`-equivariant (`unitsBarEquiv_barConj`, via LCFT `PadicField.artin_naturality`).

**MR12 — Grothendieck existence / formal GAGA and tame specialisation (M2).**
- **Content:** GEA for proper formal schemes over complete Noetherian rings (for curves at least); specialisation of tame admissible coverings (the M2 of tfg).
- **Refs:** EGA III 5.1.4; [SemiAnbd] §3 (used for estrangement).
- **Depends on:** formal-schemes (E). **Status:** M. **Size:** 30–60 k / 30–60.
- **Repo:** formal-schemes → tfg.
- **Done when:** `theorem FormalSchemes.grothendieckExistence (X/Spf A proper) : Coh X ≌ Coh X̂` (curves suffice) and tfg `tameSpecialisation` discharging the M2 part of `Estranged`.

**MR13 — Tempered anabelian geometry.**
- **Content:**
  - estrangement (M2 tame + M4 wild: `TateWildFin`, `WildEstrangement`), temp-slimness (discharge `VerticialTempSlim`);
  - group-theoretic reconstruction from `Π^tp_X` of the dual semi-graph, verticial subgroups and cuspidal decomposition groups ([SemiAnbd] Ex 3.10 / §3);
  - tempered vs. profinite outer isomorphisms ([SemiAnbd] Thm 6.5(iii), 6.6, 6.8, Cor 6.11, 6.12, needing [GalSect]);
  - profinite combinatorial GC ([CombGC] Thm 1.6);
  - injectivity of `Π^tp ↪ Π̂`.
- **Refs:** [SemiAnbd] (`p13/semianbd.txt` l.2053, 3725, 3917); [CombGC] (l.690); [GalSect] (`papers/txt/Galois Sections.txt`).
- **Depends on:** MR12, MR2, MR3; MR7 for the [GalSect]-dependent §6 part (to be verified when [GalSect] is obtained). **Status:** P (conditional tree-tower CombGC). **Size:** 40–80 k / 40–80.
- **Repo:** tempered-fundamental-groups.
- **Done when:** `theorem tempSlim (X/K) : TempSlim (temperedPi1 X)`, `theorem dualGraph_groupTheoretic (X/K) : ∀ φ : Π^tp_X ≃ₜ* Π^tp_X', inducesGraphIso φ`, and `theorem tempered_profinite_outer : …` ([SemiAnbd] Thm 6.6), all unconditional. Shells #29, #42 are gone.

**MR14 — The étale theta function.**
- **Content:**
  - the coverings `Ÿ_N` and the theta function `Θ̈` on the formal / rigid Ÿ (from tate-curves-theta + formal-schemes `tateCurveModel`);
  - its Kummer class `η^Θ ∈ H¹(Π^tp_Ÿ, Δ_Θ)` (needs Kummer theory on tempered coverings, i.e. comparing `H¹` of `Π^tp` with Kummer classes of functions on the analytic or formal covering);
  - [EtTh] Prop 1.4, 1.5; Thm 1.6 (tempered anabelian rigidity); Prop 1.8; Thm 1.10 (constant multiple rigidity, group-theoretic part).
- **Refs:** [EtTh] Lemma 1.2, Prop 1.3–1.5 (l.1306, 1369), Thm 1.6 (l.1482), Thm 1.10 (l.1941).
- **Depends on:** MR13, MR5, tate-curves-theta (E). **Status:** P. **Size:** 30–60 k / 25–50.
- **Repo:** tate-curves-theta (θ on Ÿ) + tfg (`H¹` of tempered groups) + iut `EtaleTheta`.
- **Done when:** `def etaleThetaClass (D v) : H1 (temperedPi1 Ÿ) Δ_Θ` with `theorem etaleThetaClass_eq_kummer : … = kummer Θ̈` and `theorem tempered_rigidity` ([EtTh] Thm 1.6 statement). Shell #30 is gone.
- **Status (2026-10-26, run 7):** shell #30 is gone: `thetaClassTemp n ∈ H¹(Π^tp_Ÿ, μ_n)` (`EtaleTheta/ThetaTemperedClass.lean`) is the restriction of the tempered Kummer classes `κ^tp_n(η_j)` of the theta level units (`η_j = F_{N_j}`, whose values are `Θ̈`: `exists_etaleThetaSystem`), independent of the level and compatible in `n`, modulo the named hypothesis C1 (`Π^tp_Ÿ ≤ Π^tp_{Ÿ'_{N_j}}`; **since proved** for the theta system: `zM`, TFGD runs 6–9, `levelsDominated_tate`, 2026-12-23). Open: Thm 1.6, the point statement in the tempered form (R4), the ℤ-action part of Prop 1.5(iii).
- **Item moved from MR1 (shell #37):** `theorem IsThetaRootModel_iff_EtTh : … ↔ EtTh.IsType1EllTorsPm …` on the genuine `temperedPi1` (cover `X̲ → X` of the quotient `Π^tp_X ↠ ℤ` modulo `ℓ`, `Δ_X^ell ≅ E[ℓ]`), needing the comparison of the finite étale level with the tempered `ℤ`-covering of the Tate curve (same kind as C1). The record-model version is proved (MR1).

**MR15 — Mono-theta environments.**
- **Content:** construction of `Π^tp_Y[μ_N]`, mono- and bi-theta environments from `Π^tp_X` (group-theoretic, [EtTh] Cor 2.18(i)–(iv)); symmetries Prop 2.14; cyclotomic, discrete and constant multiple rigidity Cor 2.19(i)–(iii) for the *genuine* environments; labels of cusps Cor 2.9.
- **Refs:** [EtTh] Def 2.5–2.13, Prop 2.4, 2.11, 2.12, 2.14, 2.15, Cor 2.9 (l.3162), Cor 2.18 (l.4484), Cor 2.19 (l.4942).
- **Depends on:** MR14, MR13, MR2. **Status:** P (abelian models). **Size:** 20–40 k / 15–30.
- **Repo:** iut `EtaleTheta`.
- **Done when:** `def monoThetaEnv (Π : TopGroup) : MonoThetaEnv`; `theorem monoThetaEnv_equiv : monoThetaEnv (Π^tp_X) ≅ model D v N`; `theorem cyclotomicRigidity_genuine`, `discreteRigidity_genuine`, `constMultRigidity_genuine`, functorial in `≃ₜ*`. Shells #10 (labels, with MR22), #28, #29 are gone.

### 6.2 Frobenioids

**MR16 — General Frobenioid theory as used by IUT.**
- **Content:** FrdI Prop 1.4–1.14 → Thm 3.4 (category-theoreticity of the base, `Div`, Frobenius degree), Cor 4.10, 4.11, Thm 5.1 (divisorial descriptions), 5.2(iv), Prop 5.3 (realification), 5.6, Cor 5.7, Thm 6.4(ii), the naive Frobenius functor (Prop 2.1).
- **Mitigation if Thm 3.4 in full generality is too long:** prove it only for the Frobenioid types IUT uses (model Frobenioids of isotropic, standard, FSMFF type). The README of `Frobenioid/` calls the general case "research-level"; it is long, not new.
- **Refs:** [FrdI] l.993–6334.
- **Depends on:** none. **Status:** P. **Size:** 30–60 k / 25–50.
- **Repo:** iut `Frobenioid` (or **new** `frobenioids`; QUESTION).
- **Done when:** `theorem Frobenioid.thm34 (F : C₁ ⥤ C₂) [IsEquivalence F] (h₁ : IsFrobenioid C₁ …) (h₂ …) : PreservesFrobeniusStructure F ∧ PreservesBase F` for the types used. Shells #5, #33 are gone.

**MR17 — p-adic and archimedean Frobenioids over Galois bases.**
- **Content:** p-adic Frobenioids over `B(G_v)^0` with `O^▷(K̄^H)` equivariantly ([FrdII] Ex 1.1, Thm 1.2); Kummer and reciprocity maps category-theoretic ([FrdII] Def 2.1, Thm 2.4); archimedean Frobenioids ([FrdII] Ex 3.3, IUT I Ex 3.4); the poly-Frobenioid parts of [FrdII] §5 that IUT uses.
- **Refs:** [FrdII]; IUT I Ex 3.3, 3.4.
- **Depends on:** MR16, MR10, MR4. **Status:** P. **Size:** 15–30 k / 12–25.
- **Repo:** same as MR16.
- **Progress:** archimedean Frobenioid of angular regions (FrdII Ex 3.3(i),(ii); IUT I Ex 3.4(i) `C_v`, `O^▷(C_v) ≅ O^▷_{K_v}`, `κ_v`) in `Iut/Frobenioid/Angular/` (`Angular.isFrobenioid`).
- **Hand-off:** `Plans/MR17Handoff.md` (state, angular Frobenioids plan, remaining Thm 2.4 ingredients).
- **Done when:** `def padicFrobenioid (G) : Frobenioid (GaloisBase G)` with `theorem padicFrobenioid_isFrobenioid` and `theorem kummer_categoryTheoretic` (FrdII Thm 2.4). Shells #7, #31 are gone.

**MR18 — Tempered Frobenioids.**
- **Content:** the tempered Frobenioid at `v ∈ V^bad` (log-meromorphic functions on the coverings of `X_v`, divisor monoids from stable models, units `O^×` as kernel); Frobenioid-theoretic theta environments; cyclotomic rigidity; category-theoreticity.
- **Refs:** [EtTh] Def 3.6, Prop 5.1 (l.6900), 5.5 (l.7107), Lemma 5.9, Thm 5.6, 5.7, 5.10 (l.7508), Cor 5.12; IUT I Ex 3.2.
- **Depends on:** MR16, MR14, MR15. **Status:** P. **Size:** 25–50 k / 20–40.
- **Repo:** iut `Frobenioid`.
- **Progress (2026-11-22, run 16, T10):** `HodgeTheater/TempSlotModel.lean`: MR21's abstract slot `TempSlot` is filled by `tempSlot T` (model Frobenioids `tempFrob T v` over the genuine base `D_v = B^temp(Π_v)⁰`, hull `C_v`). **IUT I Cor 5.3 (iv)** `tempSlot_cor53iv` follows from `ResInputs`, `FrobCat.AutRigid (tempFrob T v)` and the named input `TempAutLift` ([AbsTopIII] Thm 1.9 + functoriality). `PrimeStrip/ModelAutRigid.lean` gives `modelFrob_autRigid`: injectivity for any model Frobenioid follows from IUT's proof steps (rational functions fixed, `FixesRat`; cuspidal compatibility, `CuspCompat`; generation of divisors, `DivGen`; torsion-freeness, discharged for prime log-divisors). The data `T` is still a parameter: identifying `Π_v` (Galois presentation of `X̲_v`) with tfg's Tate-object group needs the comparisons of `Cor312/ThetaData/TateTheoremB.lean`. `CuspDecompFix` and T7c are unchanged (no upstream input yet).
- **Progress (2026-11-22, run 17, T10):** the tempered data are attached to the genuine `Π_v`. `Anabelian/Genuine/TateChar.lean`: in characteristic `0` `Π_v` is by definition the tempered group of the Galois presentation `Genuine.orbifold` (`Orbicurve.temperedPi1EquivGalois`), so no geometric-vs-Galois comparison is needed; change of Weierstrass model for the generic point (`equation_variableChange`, `xR`, `yR`, `tateData`); tfg's `DoubleData` (`x − e ∈ R^×`) fails for `X̲_v`, so the `ℤ/2`-part is the Kummer character `tempSign` of the étale cover `√(x − e)` (inertia fixes `√c`: `fix_sqrt_of_mem_S`). `PrimeStrip/PivTate.lean`: `chiTemp`, `epsTemp`, `psiV = (χ_v, ε_v) : Π_v → ℤ × ℤ/2` with open kernel, from the Tate structure of `X̲_v` and `q_v^{1/2}` (`qRootExists`). `PrimeStrip/PivTateFrob.lean`: **`tempFrobV`**, tempered Frobenioid data on the genuine `Π_v`. **Open parameter:** the analytic field `𝕂` (complete, `NormedAlgebra K_v 𝕂`, dense `k̄ → 𝕂`, `ValueGroupRat`; to be built as the spectral completion of `k̄`); `T` in `tempSlot T` is not yet replaced by `tempFrobV` (the slot also ranges over `V^good`); the `EllTateAn`/`TateThetaK` theorems are still stated for `character₂` (refactor to `ψ` pending).
- **Progress (2026-12-12, wave 1 T5):** the analytic field `𝕂` is built. `Frobenioid/Tempered/KbarCompletion.lean`: for a complete nonarchimedean `k` and `k̄ = kbar k Ω`, `KbarSp k Ω` (`k̄` with the spectral norm) and `KbarCompl k Ω` = its completion, a complete, ultrametric, nontrivially normed field with `NormedAlgebra k 𝕂`; the dense `k`-embedding `kbarToCompl : k̄ →ₐ[k] 𝕂` (`denseRange_kbarToCompl`, `norm_kbarToCompl`); `valueGroupRat_kbarCompl` (`ValueGroupRat` from the values of `k^×` lying in `‖q₀‖^ℚ`) and `adicCompletion_logb_rat` (this holds for `K_v`, whose norm is `N(v)^ℤ`). `PrimeStrip/PivTateFrob.lean`: `tempFrobV hv` is the data over `𝕂_v = CKv D v` and takes no analytic parameter (`valueGroupRat_CKv`); the version for an arbitrary `𝕂` is `tempFrobVK`. Open: `CuspDecompFix` (`EllTate.lean`), the cusp dictionary for `tateGalDeckK` (`TODO(MR18)` there).
- **Progress (2026-12-23, P-CuspDecompFix-ActCompat):** **`ActCompat` is discharged**: it is a property of an action, a theorem for every action through `GalDeck t`, `ExtGalDeck t R`, `Deck t` (`actCompat_galDeck`, `actCompat_galDeckRad`, `actCompat_deck`); every use supplies one of these; at the genuine `Π_v` it is `PrimeStrip.actCompat_tempFrobV` (a specialisation, nothing new proved); debts.txt line removed. **`CuspDecompFix` is not proved** but reduced exactly (`Frobenioid/Tempered/EllTateCusp.lean`): for the Tate action `tateGalDeck σ hσ` (so also `tateGalDeckK`) it is equivalent to `∀ i, cuspDecomp i ≤ ker tateDeck` (`cuspDecompFix_tateGalDeck_iff`; independent of `α`, `σ`), implied by `cuspDecomp i ≤ Π^tp_Ÿ`; and it is **false for arbitrary places** `W i` (tfg's `CuspSet` does not restrict them): at `W i = ⊤` it forces `χ = 1` (`not_cuspDecompFix_tateGalDeck_top`). The remaining input `N(I^tp_W) ≤ Π^tp_Ÿ` for `W` over the origin has no published statement in this form (commensurable terminality [AbsAnab] Lemma 1.3.7 / [SemiAnbd] Ex 3.10 proof (ii) + splitting of the origin in `Ÿ → X`) but is expected to be true; the *unrestricted* statement (arbitrary `W`) is false at `W = ⊤` and possibly false at places over the zero of `x − e`. Plan §3.2 updated.
- **Progress (2026-12-24, P-Cor53iv, PR #67): `Cor53iv` for the genuine slot `tempSlotV` (now `tempSlotDeck`) is false as formalised, given a trivial centre of `Π_v`.** New `PrimeStrip/TempDeckAut.lean`. `tempFrobV = radDataL …` has as rational functions only the `K_v`-rational log-meromorphic functions on `𝔾_m^an`, and `Π_v` acts on them and on `ℤ ⊕ Cusps` only through the abelian deck group `±s^ℤ` (the Galois part fixes `K_v` and the cusps). So `x₀ = (s_v, 1)` commutes with the action, and `deckTransIso` is an automorphism of the model over the identity of `D_v` (a construction, `FrobCat.Iso.ofTransport`: `PrimeDiv.transl` on `Φ₀`, `deckB` on `B₀`). It is not 2-isomorphic to the identity if every natural automorphism of `𝟭_{B^temp(Π_v)⁰}` is trivial (`IdNatTrivial`; `exists_natAut_of_rel`, `not_autRigid_radDataL`, `not_mem_orbit_tempFrobV`: at `H = χ_v⁻¹(2ℤ)` the component `0` goes to `-1`). `IdNatTrivial Π_v` follows from a trivial centre (`idNatTrivial_of_center`, proved for Hausdorff groups complete for a basis of open normal subgroups; at `Π_v` via `piv_temp`, `idNatTrivial_piv`). Hence `not_autRigid_tempFrobV(_of_center)` and, by `not_cor53iv_tempSlot_of_not_autRigid` (no inputs), `not_cor53iv_tempSlotV(_of_center)` (`Theater/HT.lean`). The trivial centre of `Π_v` is **not proved**: it is expected from temp-slimness, [SemiAnbd] Ex 3.10. It is a hypothesis of the refutation only, so it gets no debts line. `TempAutLift` is neither proved nor refuted. Consequence: Cor 5.3 (iv) needs a model of `F_v` that sees `Π_v` faithfully (radical layers, constants of all tempered coverings); `HT.isoToD_bijective(_phase1)` / `HT.nonempty_iso` are vacuous for `tempSlotV` under that hypothesis. Plan §3.2 updated.
- **Progress (2026-12-24, WP-H2d, PR #69): a faithful model `tempFrobVF` now fills the genuine slot `tempSlotV`.** `PrimeStrip/FaithfulTempFrob.lean`: `Π_v` acts on `M_v = Ω^{⟨⟨S⟩⟩}`, the function field of all finite étale coverings of `X̲_v` over their fields of constants, through `Π_v ≃ Π^tp → π₁^et ≅ H ⧸ ⟨⟨S⟩⟩` (tfg `temperedToEtale`, pi1 `equivPi1`). `B` = the fixed log-meromorphic units, `Φ` = `ℚ`-divisors on the cusp places (generic constructions `Frobenioid/Tempered/{FieldFrob,PoleOrder,GaloisFieldPrimes}.lean`). Still a model: no special-fibre components, no analytic functions of the infinite coverings. Faithful given the new Phase I input `TempToEtInjV` ([SemiAnbd] §6, l.3436–3442). `AutRigid(tempFrobVF)` is reduced by a proved generic Kummer argument (`FieldKummer.lean`, `ModelAutKummer.lean`; cyclotomic rigidity from the geometric Kummer coverings) to the divisor part `CuspDivFixed` (IUT-internal, possibly false for this model) and the Kummer inputs `KummerGeomV`, `ConstNoDivV` (classical, not proved). `ons` and `roots` are proved (`kummerRootsV`). PR #67's refutation is kept for the old slot (`tempSlotDeck`). `HT.isoToD_bijective(_phase1)` / `HT.nonempty_iso` are no longer known to be vacuous for `tempSlotV`; they remain conditional on Cor 5.3 (iv).
- **Done when:** `def temperedFrobenioid (D v) : Frobenioid (OrbitObj (temperedPi1 X_v))` with no data parameter; `theorem frobThetaEnv_equiv_groupThetaEnv` ([EtTh] Thm 5.10 shape). Shell #32 is gone.

**MR19 — Global Frobenioids and κ-coric structures.**
- **Content:** the non-realified global Frobenioid of `F_mod` ([FrdI] Ex 6.3, Thm 6.4); `Prime(C^⊩) ≅ V` and `ρ_v`; κ-coric functions `∞κ`, `∞κ×` via [AbsTopIII] Thm 1.9 (IUT I Ex 5.1(v)); IUT II Cor 4.7, 4.8 (κ-sol pseudo-monoids, `M_mod`); IUT III Ex 3.6 (arithmetic line bundles; reuse `Arakelov/`).
- **Refs:** IUT I Ex 3.5 (l.5485), Rem 3.1.7 (l.4316, κ-coric functions), Ex 5.1 (l.8234); IUT II Cor 4.7 (l.10441), 4.8 (l.11183); IUT III Ex 3.6 (l.7074) (line numbers in `~/iut-scratch/papers/txt/`; the earlier numbers 6905/9045/9641 came from a different extraction).
- **Plan:** `Plans/MR19Plan.md` (exact statements, what exists, what needs MR9, order of work).
- **Progress:** `Prime(Φ(F)) ≅ V(F)` for the non-realified [FrdI] Ex 6.3 Frobenioid, compatible with realification (`Frobenioid/GlobalPrimeZ.lean`); `ρ_v` with `ρ_v(log⊢(p_v)) = logΦ(p_v)/[K_v:(F_mod)_v]` and the volume interpretation `deg^arith = vol ∘ ρ_v` (`Frobenioid/GlobalRho.lean`); the global data of `F^⊩_mod` from Θ-data (`HodgeTheater/FRlfMod.lean`, `FRlfGlobal.ofThetaData`); IUT III Ex 3.6(ii) (`Frobenioid/GlobalFracIdeal.lean`: the fractional-ideal Frobenioid is isomorphic to the Ex 6.3 Frobenioid, identity on `F^×`); [FrdI] Thm 6.4(iv) over `Pt` (`Frobenioid/Thm64iv.lean`: `thm64iv_deg`, `thm64iv_galois`); [FrdI] Ex 6.3 over `B(Gal(F̃/F))⁰` with realification, base reconstruction and Thm 6.4(iv) there (`GlobalGalois*.lean`, `Thm64ivGal.lean`), last clause of 6.4(iv) for `F₁/ℚ` Galois (`Thm64ivCompat.lean`); `F^⊩` global data with derived `Prime ≅ V`, `ρ_v` and isomorphisms per IUT I Def 5.2(iv) (`HodgeTheater/FRlfIso.lean`); field-theoretic `globalFrobenioid D = F^⊛` and `F^⊛_mod ≌ C(F_mod)` (IUT I Ex 5.1(ii), (iii); `HodgeTheater/FStarMod.lean`); `F^⊛` over IUT's base `†D^⊛ = B(π₁(C_{F_mod}))⁰` (genuine `π₁` of `C_{F_mod}`, pull-back along `π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)`), `F^⊛_mod` over `†D^⊛` ≌ `C(F_mod)`, and the functors `†D^⊚ → †D^⊛`, `B(π₁(C_F))⁰ → †D^⊛` (`HodgeTheater/DStar.lean`, MR8); the realification `F^⊛ → F^⊛R`, `F^⊛R_mod` and `F^⊩`'s global data `FRlfGlobal.ofGlobalFrobenioid` over `†D^⊛` (`HodgeTheater/FStarRlf.lean`, `FStarRlfCompat.lean`: `modToRlfStarIso`, MR8); `π₁(†D^⊛)` group-theoretically ([AbsTopII] Cor 3.3 (i) for `C_{F_mod}`: `dStar_cor33i`, `dStar_reconstruct`, self-commensurability `piCmod_selfComm`, uniqueness of `†D^⊚ → †D^⊛` up to natural isomorphism `dCircToStar_unique`; inputs `hDGC` and the [CanLift] Prop 2.7 `j`-condition; `HodgeTheater/DStarCore.lean`, MR8).
- **Depends on:** MR16, MR9. **Status:** P. **Size:** 10–20 k / 8–15.
- **Repo:** iut `Frobenioid`, `Multiradial/Global`.
- **Done when:** `def globalFrobenioid (D) : Frobenioid …`; `def kappaCoric (D) : …` with `theorem kappaCoric_kummer : kummer ∘ … = recFunctionField …`; `primeEquiv : Prime (C^⊩) ≃ V`. Shell #8 (`FRlfStrip`) is gone.

### 6.3 IUT I

**MR20 — Genuine prime-strips.**
- **Content:**
  - `D`-prime-strips (`B^temp(Π_v)^0` at `V^bad`, `B(Π_v)^0` at `V^good`, Aut-holomorphic orbispaces at `V^arc`);
  - `D^⊢` (`B(G_v)^0`, …) and the mono-analyticisation `D ↦ D^⊢` (from MR2's group-theoretic `Π_v ↠ G_v`);
  - F-, F^⊢-, F^⊩-, F^{⊢×μ}- and F^{⊩▶×μ}-prime-strips with genuine Frobenioid components and their structure functors;
  - `O^{×μ}` with the genuine Galois action and Kummer structure.
- **Refs:** IUT I Def 4.1, 5.2 (l.7662); IUT II Def 4.9 (l.9969); IUT III Def 2.4 (l.5778).
- **Depends on:** MR1, MR13, MR10, MR17, MR18, MR19. **Status:** P (non-archimedean part E up to debts H3/H6, 2026-11-03). **Size:** 10–20 k / 8–15.
- **Progress (2026-11-03, main 815677b):** `Multiradial/PrimeStrip/Local.lean` (`G_v = Gal(\bar{ℚ}_p / ι K_v)`, `Π_v` tempered at `V^bad`, `piToG : Π_v →* G_v` by restriction to the constants), `Components.lean` (`D_v = B(Π_v)⁰`, `D^⊢_v = B(G_v)⁰`, `C_v`, `C^⊢_v` Galois-model Frobenioids, characteristic splittings `τ^⊢_v`), `Strip.lean` (Frobenioids with base and their isomorphisms, split Frobenioids, non-archimedean `D`/`D^⊢`/`F`/`F^⊢` constituents and strips, tautological strips, `F ↦ D`, `F^⊢ ↦ D^⊢`), `Mu.lean` (`O^{×μ}_{\bar{ℚ}_p}` with the genuine Galois action, `F^{⊢×μ}` constituents). Named debts: **H3** `PiToGQuotient` (`Π_v ↠ G_v` quotient map; needs the tempered/étale homotopy exact sequence at iut's base point), **H6** `QRootExists` (`q_v^{1/2l} ∈ K_v`). Open: archimedean constituents (Aut-holomorphic `X→_v`: period lattice of `E_v` missing), `F^⊩` with `ρ_v` into `Φ^rlf_{C^⊢_v}`, `D ↦ D^⊢` on abstract strips ([AbsAnab] Lemma 1.3.8), `F ↦ F^⊢`, `×μ`-Kummer structures, migration of consumers (T8) and removal of `HodgeTheater/PrimeStrip.lean`. See `~/iut-scratch/multiradial/MR20-plan.md`.
- **Progress (2026-11-03, session 2):** **H6 discharged** (`Components.qRootExists`: `E(K_v)[l]`, `E(K_v)[2]` rational, `TateStructure.exists_pow_eq_q`; `τ^⊢_v` at `V^bad` unconditional). `FrobCat` now carries `Φ` and `P : C ⥤ F_Φ`, isomorphisms carry `Φ`-isomorphisms. `Arc.lean`: `TM^⊢` (`TMVdash`, model `(O^▷_ℂ, (0,1])`), Aut-holomorphic once-punctured tori (`EllSp`), `F_v = (C_v, D_v, κ_v)` with `C_v` the angular-region Frobenioid and `κ_v = Angular.kummerEll`, isomorphisms compatible with the Kummer structures, `F^⊢_v`. `Full.lean`: `D`/`D^⊢`/`F`/`F^⊢`/`F^{⊢×μ}`-prime-strips over all of `V`, isomorphisms, tautological strips, `F ↦ D`. **Deviation H5 (temporary, lead decision):** the archimedean `D_v` is the once-punctured torus `E_{Λ₀}` of the fixed lattice `Λ₀ = ℤ + ℤi` (`PrimeStrip.lam0`), not the Aut-holomorphic orbispace `X→_v` of `E_v` — **follow-up item:** complex uniformisation / period lattice of `E_v` (MR10 side). `FRlf.lean` (T6): `Φ^rlf = Φ ⊗_ℕ ℝ_{≥0}`, `F^⊩`-data `(‡C^⊩, ‡F^⊢, ρ_v : Φ_{‡C^⊩,v} ≅ Φ^rlf_{‡C^⊢_v})` with isomorphisms compatible with the `ρ_v`, `F^⊩`-prime-strips (isomorphic to `F^⊩_mod`), the model `ρ_v` with `ρ_v(log⊢_mod(p_v)) = (1/[K_v:(F_mod)_v])·logΦ(p_v)` (`rlfCoord_rhoModelNon_logMod`, `rhoModelArc_logMod`) — the genuine replacement of shell #8's `FRlfStrip` (consumers still on the old file until T8). Named debt **H3** `PiToGQuotient` unchanged (gap: tfg `tempQuotGk` is proved at a base point over a `k`-rational point, iut's `Orbicurve.temperedPi1` is at the canonical base point).
- **Progress (2026-11-03, session 3):** `FrobCat.Iso` is compatible with the structure functors `P : C ⥤ F_Φ` (a square through the induced functor of elementary Frobenioids, both directions) and with the pull-backs of the divisor monoids. **T8 done:** `HodgeTheater/PrimeStrip.lean` deleted; `ThetaPmEllNFHT` carries `Multiradial.PrimeStrip.FStrip`/`FRlfStrip`/`FMuStrip`; `FRlfGlobal`, `Vp`, `DCirc`/`DCircPm`, `OxMu` moved to `HodgeTheater/FRlfGlobal.lean`; the wall's étale-unit BPS (`HodgeTheater/Wall.lean`), the `F^{⊩▶×μ}`-strips of `ThetaLink/PrimeStrip.lean`, `LogLink/Thm311Rest.lean` and MR21's legacy `StripLift.lean` use the new types (shells #5–#7 removed, #8 reduced).
- **Progress (2026-11-03, session 3, cont.):** `FRlfBlack.lean`: `F^{⊩▶×μ}`-prime-strips (IUT II, Definition 4.9 (viii)): `F^⊩`-data with an `F^{⊢▶×μ}`-strip, `ρ_v` into the realified `O^▶`-portions `M/M^×` of its constituents; model `O^▶ = τ^ℕ ≅ ℕ ≅ Φ_{C^⊢_v}` with `ρ_v(log⊢_mod(p_v)) = (1/[K_v:(F_mod)_v])·logΦ(p_v)`. Not yet: the pilot object, and replacing `ThetaLink/PrimeStrip.lean` `RlfMuStrip` (value-group BPS) by these strips (MR25).
- **Repo:** iut `Multiradial/PrimeStrip` (rewrite of `HodgeTheater/PrimeStrip`).
- **Done when:** `def DStrip.ofThetaData (D) : DStrip D` etc., *no* `iso_model` field; isomorphisms are the isomorphisms of the genuine categories (`≌` compatible with structure functors, justified by MR16). Shells #4, #5, #7, #8 are gone.

**MR21 — Isomorphism lifting (Cor 5.3, Cor 5.6) and Kummer structures.**
- **Content:** IUT I Cor 5.3(i)–(iii) at all places, with uniqueness; the Kummer structures `κ_v` *constructed* (from [AbsTopIII] Thm 1.9, Prop 3.2(iv) and [EtTh] Thm 5.6, 5.7); Cor 5.6.
- **Refs:** IUT I Cor 5.3 (l.8228), 5.6; [FrdI] Thm 5.2(iv), 6.4(i), Prop 5.6, Cor 5.7.
- **Depends on:** MR20, MR9, MR16, MR18. **Status:** P (genuine prime-strips, `V^non`; see the progress lines). **Size:** 10–20 k / 8–15.
- **Repo:** iut.
- **Done when:** `theorem cor53 (P Q : FStrip D) : (P ≅ Q) ≃ (P.toD ≅ Q.toD)` (bijection, i.e. existence *and uniqueness*) with `kappa` a def. Shells #11, #20, #21 are gone.
- **Progress (2026-11-03, MR21 session 1):** `Multiradial/PrimeStrip/PivTemp.lean`: at `v ∈ V^bad` the tempered `Π_v` is Hausdorff, has a basis of open normal subgroups and is complete for them (`PiTpONS.lean` instantiated at the Galois presentation of `X̲_v` over `K_v`); the mono-analyticisation input `TempRecon` (`MonoAn.lean`) is reduced to the countability debt `hctbl` (`PivCountable`). Plan: `~/iut-scratch/multiradial/MR21-plan.md`.
- **Progress (2026-11-21, MR21 session 2):** R1 `PrimeStrip/IsoClass.lean`: isomorphisms in the sense of IUT I §0 (`CatIsom`: classes of equivalences; `FrobCat.Iso.Hom2`: 2-isomorphisms of `FrobCat.Iso`; `FrobCat.IsoClass` groupoid), `F ↦ D` on classes (`FStripNon.isoClassToD`, the map of Cor 5.3 (ii)), injectivity reduced to `AutRigid` of the models `C_v`. R2 `PrimeStrip/Transport.lean`: model Frobenioids along an equivalence of bases (`Model.transportEquiv`, `FrobCat.Iso.ofTransport`), `B(G)⁰ ≌ B(G')⁰` along `σ : G ≃ₜ* G'` (`OrbitObj.equivOfIso`), **`GaloisModel.isoOf σ ψ`** (isomorphism of Galois model Frobenioids from a group isomorphism and an equivariant `ord`-preserving module isomorphism); surjectivity reduced to `AutLift` of the models. `PrimeStrip/Cor53.lean`: **Cor 5.3 (ii) surjectivity at `V^non`** from the named inputs `OrbitIsoRecon Π_v` (debt R4a: [Mzk2]/[SemiAnbd] Prop 3.2 in functorial form) and `KummerLift` (debt R4b: [AbsTopIII] Prop 3.2 (iv), `T = TM`). `PrimeStrip/OrbitIsoRecon.lean`: R4a discharged — self-equivalences of `B(Π_v)⁰` are isomorphic to `Π_v/H ↦ Π_v/σ(H)` (`OrbitObj.natIsoOfBasePoints` from the base points of [Mzk2]/[SemiAnbd] Prop 3.2), unconditional at `V^good`, from `PivCountable` at `V^bad`; **Cor 5.3 (ii) surjectivity** `FStripNon.isoClassToD_surjective_of_kummerLift` now needs only `KummerLift` and `PivCountable`.
- **Progress (2026-11-22, MR21 session 4):** R5 `PrimeStrip/Cor53Vdash.lean`: **IUT I Cor 5.3 (iii) at `V^non`** (`FVdashStripNon.isoClassToD_surjective`, unconditional): isomorphisms of Galois model Frobenioids from `ψ` on `ℓ⁻¹(Γ)` only (`GaloisModel.isoOfSub`, `splitIsoOfSub`), the `τ`-fixing correction `ψ₀(x) − n(x)(ψ₀(τ) − τ)` (`exists_subLift`) of MR9's `exists_mulLift`. R7 (good places) `PrimeStrip/VdashRes.lean` with `OrbitInner.lean` (isomorphic functors `B(G₁)⁰ ⥤ B(G₂)⁰` of isomorphisms differ by an inner automorphism, for Hausdorff ONS-complete `G₂`) and `TransportNat.lean`: **`vdashRes : Aut(C_v) → Aut(F^⊢_v)` on isomorphism classes**, functorial, compatible with `D ↦ D^⊢` (IUT I Ex 3.3 (iii)(d),(e)); `FComp.vdashClass` (`F ↦ F^⊢` on isomorphisms of constituents). Named input **`PFixedLift`** (lifts of automorphisms of `Π_v` fixing `p`: [AbsTopIII] Prop 3.2 (iii), Cor 1.10 (h)); bad places need `μ_{2l}`-orbit splittings (model change).
- **Progress (2026-11-22, MR21 session 5):** legacy `HodgeTheater/StripLift.lean` and `LogLink/StripKummer.lean` deleted (shells #11, #21; lead decision after session 4). Split Frobenioids carry a *collection* of splittings (IUT I Ex 3.2 (v)); `F^⊢_v` at `V^bad` carries the `μ_{2l}`-orbit of `q̲_v^ℕ` (`tauOrbit`, Ex 3.2 (iv)); Cor 5.3 (iii) adapted (`splitIsoOfSub` for orbits). **R7 at all of `V^non`**: `vdashRes` with `ResInputs = DeltaCharacteristic ∧ H3 ∧ (V^bad → PivCountable) ∧ TauLift`; `TauLift` follows from `PFixedLift` at `V^good` and is a named input at `V^bad` (Ex 3.2 (vi)(f), étale theta function).
- **Progress (2026-11-22, MR21 session 6):** R6 `PrimeStrip/ArcVdash.lean`: **`F ↦ F^⊢` at `V^arc`** (IUT I Ex 3.4 (ii)): for an automorphism of `F_v = (C_v, E_{Λ₀}, κ_v)`, Kummer compatibility in coordinates `μ(f(e)) = c(μ(e))` with `c ∈ {id, conj}` the automorphism induced on `A_{D_v}` (independent of the point), preservation of `τ^⊢_v` (isotropic and non-isotropic objects), **rigidity of the divisor monoid** (`f` is the identity on `Φ = ℝ_{≥0}`, Rem 5.2.1 (ii)), the `TM^⊢` part is id or conj; `vdashArc` is a functor; `FArcData.IsoClass`, `FVdashArcData.IsoClass`, `vdashArcClass`, `FArcComp.vdashClass`. `PrimeStrip/RlfClass.lean`: classes of `F`-, `F^⊢`-prime-strips and of `F^⊩`-data, **`FStrip.vdashClass`** and **`FStrip.rlfClass : Isom(‡F, ‡F') → Aut(F^⊩_mod)`** (Rem 5.2.1 (ii); representatives acting trivially on `Φ`, so the `ρ_v` are respected), functorial, `F^⊢`-part = `FStrip.vdashClass`; **Cor 5.3 (iii) over all of `V`** (`FVdashStrip.isoClassToD_surjective`; at `V^arc` isomorphisms of `F^⊢_v`-data are componentwise, Def 5.2 (iii)). No new inputs.
- **Progress (2026-11-22, MR21 session 7):** R8a `PrimeStrip/MvStr.lean`: **the `M_v` part of IUT I Def 5.2 (v), (vi)** at `V^non`: `M_v = O^▷ ⊆ \bar{ℚ}_p^×` with its `Π_v`-action (`Mv`), every `Π_v`-equivariant additive automorphism of `O^▷` is the identity (`mvAut_eq_refl`, from `KummerRigid` via the extension to `\bar{ℚ}_p^×` and the scaling of `ord`), `π₁(‡D_v) ↷ ‡M_v`-structures (`MvStr`) are unique up to a unique isomorphism (`MvStr.uniqueIso`), functorial action of `Aut(Π_v)` (`mvLift`, from `kummerLift`; `mvLift_trans`, `mvLift_refl`). No new inputs. The `κ`-coric pseudo-monoids (R8b) are MR9 scope. `PrimeStrip/ArcCor53.lean` with MR10-side `AutHolomorphic/Elliptic/EllNat.lean`: **naturality of `A_p ≅ ℂ` in the Aut-holomorphic space** (`Ell.ellEquiv_trans`, `Ell.ellTransport`), the **conjugation autoequivalence** of the Frobenioid of angular regions as a `FrobCat.Iso` (`conjFrobIso`), the cocycle `c_{S≫T} = c_T ∘ c_S`, and **IUT I Cor 5.3 (ii) surjectivity at `V^arc`** (`FArcComp.isoClassToD_surjective`) and over all of `V` (`FStrip.isoClassToD_surjective`). Injectivity at `V^arc` (`F ≅ 𝟭` rigidity of the angular Frobenioid) open.
- **Progress (2026-11-22, MR21 session 8):** `PrimeStrip/ArcRigid.lean`: **rigidity of autoequivalences of the Frobenioid of angular regions** (`Angular.isoIdOfRigid`: preserving degrees, `Div`, isotropy and the rotations of the linear endomorphisms of `S¹ × (0, 1]` forces `F ≅ 𝟭`; via `Angular.eq_of_rel`, rigidity of systems of angular parts with the same incidences `{u}·B^d ⊆ C`, using the maximal angular parts `S¹ ∖ {p}` and FrdII Lemma 3.2 (iv)), **IUT I Cor 5.3 (ii) injectivity at `V^arc`** (`FArcComp.isoClassToD_injective`) and **Cor 5.3 (ii) bijective over all of `V`** (`FStrip.isoClassToD_bijective`). No new inputs; H5 unchanged. `HodgeTheater/ThetaHT.lean`: **Θ-Hodge theaters (IUT I Def 3.6)** `ThetaHT D T` (`†F_>`, tempered constituents at `V^bad` in an abstract slot `TempSlot` with hulls, `†F^⊩_mod` linked to `F^⊩(†F_>)`), isomorphisms (§0 classes, compatible with hulls and `F ↦ F^⊩`), and **IUT I Cor 5.6 (i)** (`ThetaHT.isoToD_bijective`; inputs `ResInputs` and the named Cor 5.3 (iv) `TempSlot.Cor53iv`, owner MR18 T10); the `F^⊩`-classes form a groupoid.

**MR22 — Hodge theaters at object level.**
- **Content:**
  - the NF-, Θ-, Θ±- and Θell-bridges as poly-morphisms of D-prime-strips;
  - `LabCusp` reconstructed from `Π` (via [EtTh] Cor 2.9 and cuspidal decomposition groups from MR13/MR8);
  - `D^⊚ = B(C_K)^0`, `D^⊚±`; D-Θ^{±ell}NF and Θ^{±ell}NF Hodge theaters;
  - Props 4.7–4.11, 6.5–6.9 and Cor 4.12, 6.10, 6.12 at object level (reusing the label layer as the target of the label map);
  - `F^⊩` from the NF-part (Def 5.5).
- **Refs:** IUT I §4, §6 (Def 6.11, 6.13; Prop 6.9 l.9767; Cor 6.10 l.9859).
- **Depends on:** MR20, MR21, MR15, MR9, MR19. **Status:** P (label layer E). **Size:** 20–40 k / 15–30.
- **Repo:** iut `Multiradial/Theater` (object level; the label layer stays in `HodgeTheater/`).
- **Progress (2026-11-21, phase 2a):** T1 `Theater/OuterHom.lean` (outer homomorphisms; `mapFunctor` composition; rigidity `conj_of_isoFunctor_iso`; `OrbitEquivRecon` for profinite and tempered pairs), `Theater/GalMor.lean` (morphisms of Galois categories as transported outer homomorphisms, IUT I §0: `GalMor`, composites `exists_isComp`/`isComp_unique`, morphisms induced by equivalences `exists_induces`/`induces_unique`/`iso_of_induces`, poly-morphisms, full poly-isomorphisms); T2 `Theater/Global.lean` (`D^⊚`, `D^⊚±` as categories, migration of `ThetaPmEllNFHT`); T5 model side `Theater/LabCuspModel.lean` (`LabCusp(D^⊚)` as an `F_ℓ^⋇`-torsor of the nonzero cusps of `C̲_K` with `[ε] ↦ 1`, `LabCusp^±(D^⊚±)` as an `F_ℓ^±`-torsor of the cusps of `X̲_K`, the projection `±`-labels → `⋇`-labels; `OrbicurveData.QIso` is now additive). T3 `Theater/GenuineBaseChange.lean` (`genuinePi1BaseChange`: `π₁(X ×_k L) → π₁(X)` for `X` of type `(1, ℓ-tors)`, restriction of automorphisms along `Ω(E) → Ω(E_L)`), `Theater/LocalToGlobal.lean` (`Π_v → π₁(X̲_K) → π₁(C̲_K)`, the model morphisms `φ^NF_{•,v}`, `φ^{Θell}_{•,v}` as `GalMor`; at `V^good` with MR20's `Π_v = π₁(X̲_v)`, debt H7). Plan and debts: `MR22-plan.md`.
- **Done when:** `def theater (D) : ThetaPmEllNFHT D` with all bridges; `theorem labels_eq : (theater D).labelMap = …` computed; `theorem cor612 : Unique-up-to (F_ℓ^{⋊±} …)` (isomorphism counting at object level). Shells #9, #10 are gone.

### 6.4 IUT II

**MR23 — Mono-theta environments in the theaters.**
- **Content:** IUT II Prop 1.1–1.5 (environments from tempered Frobenioids and from `Π`, projective systems), Cor 1.10 (multiradial mono-theta cyclotomic rigidity), Cor 1.11 (MLF-Galois-pair cyclotomic rigidity with indeterminacies), Cor 1.12 (constant multiple rigidity).
- **Refs:** IUT II l.~1000–3200.
- **Depends on:** MR15, MR18, MR9, MR22. **Status:** P (`MonoThetaKummer` with `MonoThetaEnv` and the Cor. 2.19(i) inputs as data). **Size:** 15–30 k / 12–25.
- **Repo:** iut.
- **Done when:** `def envF (H : theater) : MonoThetaEnv` and `envD` as defs; `theorem cor110 : cycRigidity (envF H) = cycRigidity (envD H) ∘ kummer`. Shell #25 is gone (together with MR28).

**MR24 — Hodge–Arakelov-theoretic evaluation and Gaussian monoids.**
- **Content:** evaluation points and evaluation sections for the labels `j ∈ F_ℓ^*` (IUT II §2); theta monoids (Prop 3.1, 3.3, 3.4); Gaussian monoids (Cor 3.5, 3.6) built from Θ̈ values via MR14/MR15; good and archimedean Gaussian monoids (Prop 4.2, 4.4); Cor 4.5, 4.6 (conjugate synchronisation, `Ψ_cns`), 4.7, 4.8.
- **Refs:** IUT II l.7789–9641.
- **Depends on:** MR22, MR23, MR19. **Status:** P (`ThetaLink/Gauss.lean` values only). **Size:** 25–50 k / 20–40.
- **Repo:** iut.
- **Done when:** `def gaussMonoid (H) (v) : Submonoid …` with `theorem gaussMonoid_gen : … = {q_v^{j²}}` *derived* (not supplied); `theorem cor46_iii` (Kummer isomorphisms `Ψ_cns(F) ≃ Ψ_cns(D)` and the theta-value compatibility). Shell #23 (`kum_gen`) is derived here.

**MR25 — Θ-links, Frobenius- and étale-pictures.**
- **Content:** `F^{⊩▶×μ}`-strips from the Gaussian / q monoids; Θ×μ-link and Θ×μ_gau-link as the full poly-isomorphism; Frobenius-picture (Cor 4.10); étale-picture with permutation symmetries (Cor 4.11, IUT I Cor 6.10).
- **Refs:** IUT II Def 4.9, Cor 4.10 (l.10247), 4.11 (l.10649).
- **Depends on:** MR24. **Status:** P (shell). **Size:** 8–15 k / 6–12.
- **Repo:** iut.
- **Done when:** `def thetaLink (H H' : theater-type) : Type := FullPolyIso (gauStrip H) (qStrip H')` with both strips defs; `theorem etalePicture_symm`. Shells #12, #13 are gone.

### 6.5 IUT III

**MR26 — Log-links of Frobenioids.**
- **Content:** Def 1.1 and Prop 1.2(i)–(ix) on the genuine F-prime-strips (`O^{×μ}_{k̄}` with `Π_v`-action), at `V^non` and `V^arc`; Prop 1.3 for theaters. The local-field theorems of `LogLink/Local.lean`, `Arch.lean`, `Galois*.lean` are reused through the Kummer identification of MR21.
- **Refs:** IUT III l.1388–2966; [AbsTopIII] Cor 5.5, 5.10.
- **Depends on:** MR20, MR21, MR11, MR10, MR22. **Status:** P. **Size:** 10–20 k / 8–15.
- **Repo:** iut `Multiradial/LogLink`.
- **Done when:** `def logLink (F : FStrip) : FStrip` (the log-link codomain) as a construction; `theorem prop12_vi : Ism-induced ⇒ logShell-preserving` on genuine strips. Shells #15, #16, #18, #22 are gone.

**MR27 — Log-theta-lattice and Thm 1.5.**
- **Content:** the Gaussian log-theta-lattice built from `D` (Def 1.4): vertices `theater D` copies, vertical log-links, horizontal Θ-links; Thm 1.5(i)–(v) (vertical, horizontal and bi-coricity; bi-coric `F^{⊢×μ}`-strips, log-shells, `D^⊩`).
- **Refs:** IUT III l.2966–3855.
- **Depends on:** MR25, MR26. **Status:** P (model). **Size:** 5–10 k / 4–8.
- **Repo:** iut.
- **Done when:** `def lattice (D) : LogThetaLattice D` with no data; `theorem thm15 : …` (i)–(v). Shells #2, #16, #17, #24 are gone.

**MR28 — Kummer theory and multiradiality of theta monoids.**
- **Content:** IUT III Prop 2.1 (vertical coricity, Kummer theory of theta monoids), Thm 2.2 (Kummer-compatible multiradiality), Cor 2.3 (étale-picture, the data `n,∘R`).
- **Refs:** IUT III l.3855–5778.
- **Depends on:** MR23, MR24, MR27. **Status:** M. **Size:** 15–30 k / 12–25.
- **Repo:** iut.
- **Done when:** `theorem thm22 : …` and `def etaleR (n) : …` (Cor 2.3(ii)) as constructions. Shells #24, #25 are gone.

**MR29 — Packets, LGP-monoids, global packet Frobenioids, log-volumes.**
- **Content:** Prop 3.2 (local mono-analytic tensor packets: reuse `Concrete/LocalConstruct/Packet`, `LogShell`), Prop 3.4, Prop 3.5 (LGP-monoids, upper semi-compatibility), Ex 3.6, Prop 3.7 (global packet Frobenioids), Def 3.8 (pilot objects, Θ×μ_LGP-link, LGP-lattice), Prop 3.9 (packet- and procession-normalised log-volumes: reuse `Concrete`, `Arakelov`), Prop 3.10 (reuse `LogLink/Global.lean`). Also match IUT's exact definitions: Ism vs `IndAut`, the archimedean container (shell #45).
- **Refs:** IUT III l.6466–9864.
- **Depends on:** MR27, MR28, MR19, MR11. **Status:** P. **Size:** 15–30 k / 12–25.
- **Repo:** iut.
- **Done when:** `def lgpLattice (D) : LGPLogThetaLattice D`; `theorem prop35_ii_a/b/c`, `prop37`, `prop39`, `prop310` on the constructed objects. Shells #3, #13, #14, #19, #23, #45 are gone.

**MR30 — Theorem 3.11 and shell elimination.**
- **Content:**
  - `alg` (§1.2) as a construction from a procession of `D^⊢`-strips (IUT I Prop 6.9(ii));
  - `thm311_i`, `thm311_ii`, `thm311_iii`;
  - the comparison with the old `Cor312` Θ-pilot region (`thetaPilotOn`; shell #40);
  - removal / deprecation of the old shells (§5), README, lint, `#print axioms`, comparator target (a new challenge file for 3.11 alongside the existing one).
- **Refs:** IUT III Thm 3.11 (l.10335–10865).
- **Depends on:** MR29, MR28, MR21, MR22, MR0. **Status:** P (model). **Size:** 8–15 k / 8–12.
- **Repo:** iut `Multiradial/Main.lean`.
- **Done when:** §1.2 holds with `D` the only free variable and `shell_lint.sh` reports no unallowlisted Prop fields in the closure. Shells #1, #2, #3, #19, #20, #26, #40, #41 are gone; #27 is excluded.

### 6.6 Summary table

| ID | Short name | Depends on | Status | k lines | agent-days | Repo |
|---|---|---|---|---|---|---|
| MR0 | target spec, lint | — | M | 1–2 | 2–3 | iut |
| MR1 | genuine Θ-data | — | P | 3–6 | 3–5 | iut |
| MR2 | π₁ of hyperbolic curves | — | P | 15–30 | 15–30 | pi1/oka |
| MR3 | Weil RH, weights | MR2 | M | 25–50 | 25–50 | new / elliptic-curves |
| MR4 | LCFT completion | — | P | 8–15 | 6–12 | LCFT |
| MR5 | Kummer for curves | MR2 | P | 15–25 | 12–20 | continuous-kummer-theory |
| MR6 | p-adic Hodge theory | — | M | 150–400 | 150–400 | new |
| MR7 | [LocAn] p-adic GC | MR6, MR2, MR3 | M | 60–150 | 60–150 | new |
| MR8 | Belyi / elliptic cuspidalisation | MR7, MR2 | P | 20–40 | 15–30 | belyi + iut |
| MR9 | [AbsTopIII] Thm 1.9, Cor 1.10 | MR3, MR4, MR5, MR8 | P | 25–45 | 20–35 | iut |
| MR10 | Aut-holomorphic, arch | — | M | 20–40 | 15–30 | oka + iut |
| MR11 | log-shells (Galois form) | MR4 | P/E | 8–15 | 6–10 | iut |
| MR12 | GEA, M2 | — | M | 30–60 | 30–60 | formal-schemes → tfg |
| MR13 | tempered anabelian | MR12, MR2, MR3, (MR7) | P | 40–80 | 40–80 | tfg |
| MR14 | étale theta function | MR13, MR5 | P | 30–60 | 25–50 | tate-curves-theta + tfg + iut |
| MR15 | mono-theta environments | MR14, MR13, MR2 | P | 20–40 | 15–30 | iut |
| MR16 | FrdI theory | — | P | 30–60 | 25–50 | iut / new |
| MR17 | p-adic and arch Frobenioids | MR16, MR10, MR4 | P | 15–30 | 12–25 | iut / new |
| MR18 | tempered Frobenioids | MR16, MR14, MR15 | P | 25–50 | 20–40 | iut |
| MR19 | global Frobenioids, κ-coric | MR16, MR9 | P | 10–20 | 8–15 | iut |
| MR20 | prime-strips | MR1, MR13, MR10, MR17, MR18, MR19 | P | 10–20 | 8–15 | iut |
| MR21 | Cor 5.3 / Kummer structures | MR20, MR9, MR16, MR18 | P | 10–20 | 8–15 | iut |
| MR22 | Hodge theaters | MR20, MR21, MR15, MR9, MR19 | P | 20–40 | 15–30 | iut |
| MR23 | mono-theta in theaters | MR15, MR18, MR9, MR22 | P | 15–30 | 12–25 | iut |
| MR24 | Gaussian monoids, evaluation | MR22, MR23, MR19 | P | 25–50 | 20–40 | iut |
| MR25 | Θ-links, pictures | MR24 | P | 8–15 | 6–12 | iut |
| MR26 | log-links of Frobenioids | MR20, MR21, MR11, MR10, MR22 | P | 10–20 | 8–15 | iut |
| MR27 | log-theta-lattice, Thm 1.5 | MR25, MR26 | P | 5–10 | 4–8 | iut |
| MR28 | Prop 2.1, Thm 2.2, Cor 2.3 | MR23, MR24, MR27 | M | 15–30 | 12–25 | iut |
| MR29 | Props 3.2–3.10 | MR27, MR28, MR19, MR11 | P | 15–30 | 12–25 | iut |
| MR30 | **Thm 3.11** | MR29, MR28, MR21, MR22, MR0 | P | 8–15 | 8–12 | iut |
| | **Total** | | | **≈ 690–1500** | **≈ 650–1450** | |
| | of which MR6 + MR7 | | | 210–550 | 210–550 | |

---

## 7. The DAG

### 7.1 Mermaid

```mermaid
graph TD
  MR0[MR0 spec+lint]
  MR1[MR1 Θ-data]
  MR2[MR2 π1 hyperbolic curves]
  MR3[MR3 Weil RH / weights]
  MR4[MR4 LCFT completion]
  MR5[MR5 Kummer for curves]
  MR6[MR6 p-adic Hodge]:::xxl
  MR7[MR7 LocAn p-adic GC]:::xxl
  MR8[MR8 Belyi cuspidalisation]
  MR9[MR9 AbsTopIII 1.9/1.10]
  MR10[MR10 Aut-holomorphic]
  MR11[MR11 log-shells]
  MR12[MR12 GEA / M2]
  MR13[MR13 tempered anabelian]
  MR14[MR14 étale theta]
  MR15[MR15 mono-theta env]
  MR16[MR16 FrdI theory]
  MR17[MR17 p-adic/arch Frd]
  MR18[MR18 tempered Frd]
  MR19[MR19 global Frd, κ-coric]
  MR20[MR20 prime-strips]
  MR21[MR21 Cor 5.3]
  MR22[MR22 Hodge theaters]
  MR23[MR23 IUT II §1]
  MR24[MR24 IUT II §2-4 Gaussian]
  MR25[MR25 Θ-links]
  MR26[MR26 log-links]
  MR27[MR27 lattice, Thm 1.5]
  MR28[MR28 IUT III §2]
  MR29[MR29 IUT III §3 props]
  MR30[MR30 THM 3.11]:::goal
  MR6-->MR7; MR2-->MR7; MR3-->MR7
  MR2-->MR3; MR2-->MR5
  MR7-->MR8; MR2-->MR8
  MR3-->MR9; MR4-->MR9; MR5-->MR9; MR8-->MR9
  MR4-->MR11
  MR12-->MR13; MR2-->MR13; MR3-->MR13; MR7-.->MR13
  MR13-->MR14; MR5-->MR14
  MR14-->MR15; MR13-->MR15
  MR16-->MR17; MR10-->MR17; MR4-->MR17
  MR16-->MR18; MR14-->MR18; MR15-->MR18
  MR16-->MR19; MR9-->MR19
  MR1-->MR20; MR13-->MR20; MR10-->MR20; MR17-->MR20; MR18-->MR20; MR19-->MR20
  MR20-->MR21; MR9-->MR21; MR16-->MR21; MR18-->MR21
  MR20-->MR22; MR21-->MR22; MR15-->MR22; MR9-->MR22; MR19-->MR22
  MR15-->MR23; MR18-->MR23; MR9-->MR23; MR22-->MR23
  MR22-->MR24; MR23-->MR24; MR19-->MR24
  MR24-->MR25
  MR20-->MR26; MR21-->MR26; MR11-->MR26; MR10-->MR26; MR22-->MR26
  MR25-->MR27; MR26-->MR27
  MR23-->MR28; MR24-->MR28; MR27-->MR28
  MR27-->MR29; MR28-->MR29; MR19-->MR29; MR11-->MR29
  MR29-->MR30; MR28-->MR30; MR21-->MR30; MR22-->MR30; MR0-->MR30
  classDef xxl fill:#f99;
  classDef goal fill:#9f9;
```

### 7.2 ASCII (critical path in `==>`)

```
 FOUNDATIONS                                   IUT I            IUT II           IUT III
 MR6 p-adic Hodge ==> MR7 LocAn ==> MR8 Belyi-cusp ==> MR9 AbsTopIII 1.9 ==> MR19 global Frd ==+
 MR2 π1 --> MR3 weights ------------------------------^   ^                         |          |
 MR2 --> MR5 Kummer(curves) ------------------------------+   MR4 LCFT --> MR11 logshell  |      |
                                                                                    v          v
 MR12 GEA --> MR13 tempered --> MR14 étale θ --> MR15 mono-θ --> MR18 temp Frd --> MR20 strips ==> MR21 Cor5.3
 MR16 FrdI -----------------------------------------------^------> MR17 p-adic/arch Frd --^          ||
 MR10 Aut-hol ------------------------------------------------------------------------^             vv
 MR1 Θ-data -------------------------------------------------------------------------^      MR22 Hodge theaters
                                                                                               ||
                         MR23 IUT II §1 <--(MR15, MR18, MR9)-------------------------------------+|
                              |                                                                   vv
                              +------------------------------------------------------------> MR24 Gaussian
                                                                                                  ||
                                                                                             MR25 Θ-links
                                                                         MR26 log-links -->      ||
                                                                                             MR27 lattice
                                                                                                  ||
                                                                                             MR28 IUT III §2
                                                                                                  ||
                                                                                   MR0 -->   MR29 IUT III §3
                                                                                                  ||
                                                                                             MR30 THM 3.11
```

---

## 8. Critical path, first wave, staging

### 8.1 Critical path

**Calendar-critical chain.** Measured in sequential agent-days, the chain is:

**MR6 → MR7 → MR8 → MR9 → MR19 → MR21 → MR22 → MR24 → MR25 → MR27 → MR28 → MR29 → MR30**

with about 330–800 agent-days of *sequential* dependency. MR6 and MR7 can be parallelised internally, maybe 4–6 agents on sub-results, so the calendar length depends on how far that parallelisation goes.

**Near-critical chain:**

**MR12 → MR13 → MR14 → MR15 → MR18 → MR20 → MR21**

with about 175–360 agent-days. It merges into the critical path at MR21.

**What can start now without MR6.** Everything on the IUT I–III spine can be *developed* now:
- MR16–MR18 Frobenioids;
- MR20, MR22 and MR24–MR29 in their construction parts.

Phase I (§8.3) works as follows. Where a milestone needs MR7 / MR9 results, it uses a **single named hypothesis** about genuine objects, `RelIsomDGC k`. That is the classical theorem as a Prop, not an IUT shell. MR9's algorithms are proved relative to it.

### 8.2 First wave (8 tracks, each in its own worktree; at most 4 concurrent Lean builds)

| Track | Milestone | Repo / branch | Why now |
|---|---|---|---|
| 1 | MR0 + MR1 | iut `wp-mr-spec` | fixes the target; removes shells #6, #37–#39; needed by everything |
| 2 | MR4 | local-class-field-theory `wp-mr4` | small; clears 5 LCFT interfaces; feeds MR9, MR11, MR17 |
| 3 | MR2 | pi1 (+oka) `wp-mr2` | root of MR3, MR5, MR7, MR8, MR13 |
| 4 | MR16 (start: FrdI Props 1.4–1.14 → Thm 3.4 for model types) | iut `Frobenioid` or new repo | longest IUT-specific foundation, independent |
| 5 | MR12 | formal-schemes `wp-gea` | root of the tempered chain; known blocker of M2 |
| 6 | MR6a scoping, then Tate's theorem for p-divisible groups | new repo (needs `QUESTION:`) | dominant item; must start early; first obtain the [LocAn] and [GalSect] texts |
| 7 | MR3 | new repo or elliptic-curves | needed by MR7, MR9, MR13 |
| 8 | MR10 | oka + iut | independent; archimedean side of MR17, MR20, MR26 |

**Second wave**, starting as the first wave lands:
- MR5 (after MR2);
- MR11 (after MR4);
- MR17 (after MR16 and MR10);
- MR13 (after MR12 and MR2);
- MR19's non-κ part;
- MR20's `D`-strip part (after MR1 and MR13's `B^temp` base).

### 8.3 Staging proposal (decision for Christian)

- **Phase I: the full algorithm modulo classical theorems.** The deliverable is MR30 with `D` and a *short, fixed* list of hypotheses. Each hypothesis is a published classical theorem stated about genuine objects. Candidates:
  - `RelIsomDGC` ([LocAn], via MR7);
  - `WeilRH` (MR3), if MR3 is late;
  - `GrothendieckExistence` (MR12), if late.
  
  No IUT-specific content appears as a hypothesis. A lint whitelist pins the list. This could be reached in roughly **3–6 months** at current throughput.
- **Phase II: discharge.** Each Phase I hypothesis is proved (MR6/MR7 dominate). The end state is §1.2 with `D` as the only input.
- **Rule for both phases.** The "classical" status of a Phase I hypothesis requires an exact citation and a statement reviewed against the source text. No IUT result may be put on that list.

If Christian rejects intermediate hypotheses, Phase I is simply the internal schedule, and only Phase II's endpoint is reported as done.

---

## 9. Risks and research-level items (honest list)

- **R1 — p-adic Hodge theory and [LocAn] (MR6, MR7).**
  - Text-verified: [AbsTopIII] Rem 1.11.3 says Thm 1.9 depends on [Mzk5] "e.g., in their use of p-adic Hodge theory". [AbsTopII] Cor 3.7 takes "rel-isom-DGC holds" as a hypothesis.
  - This is not new mathematics, but it is a library-scale formalisation that nobody has done. Mathlib has only the beginnings of Fontaine rings.
  - The [LocAn] text is now local (`~/iut-scratch/papers/txt/`); its exact inputs are listed by MR6a/MR7 planning. The estimate of 150–400 k lines is the least reliable number in this document.
  - **No known bypass.** [AbsTopIII] Thm 1.11 avoids [LocAn] but only reconstructs function fields of Kummer-faithful fields, without cores. IUT needs Thm 1.9 for curves of strictly Belyi type: κ-coric functions (IUT I Ex 5.1(v)) and Cor 5.3.
- **R2 — Texts not available locally:** ([LocAn], [GalSect] and [TopSurr] are now in `~/iut-scratch/papers/txt/`) [AbsAnab], [GenEll], [NodNon], [QuCnf], [Lang], André's tempered paper.
  - [GalSect] and [AbsAnab] carry part of [SemiAnbd] §6 ([EtTh] Thm 1.6) and of [EtTh] Cor 2.18(i).
  - Until they are obtained, the dependencies MR13 → MR7 (dashed in §7.1) and the sizes of MR13 and MR15 are provisional. Memory note *verify-literature* applies: research subagents must fetch and cite these texts, not paraphrase them.
- **R3 — Terse proofs.** The proofs of IUT III Thm 3.11, Props 3.5, 3.7, 3.9, IUT II Cor 1.10, 1.11 and 4.5–4.11 are one line ("follow immediately from the definitions"). The formalisation must reconstruct all details.
  - Several statements are not formal statements as written. Examples: "an algorithm … functorial with respect to isomorphisms of processions"; "up to (Ind1)–(Ind3)"; "upper semi-compatible"; the meaning of poly-isomorphisms of categories "up to isomorphism".
  - MR0 must fix these. Different readings could make 3.11 trivial or false, so MR0's choices need review: Christian, and ideally the readings of Remarks 3.11.1–3.11.4.
- **R4 — FrdI Thm 3.4.** The `Frobenioid/` README calls it "research-level", meaning long: it depends on FrdI Props 1.4–1.14.
  - **Mitigation:** prove it only for the types used, or define prime-strip isomorphisms as structure-preserving equivalences. The latter deviates from IUT's "isomorphs of categories" and must then be documented as a faithfulness decision, not hidden.
- **R5 — Tempered research items.**
  - The step-2 handover (`~/tempered-theta-progress.md`) flags temp-slimness of `Π^tp`, [EtTh] Cor 2.18(i), full Cor 2.19(i)/(ii) for `Π^tp_Y[μ_N]` and Cor 2.19(iii) as "research-level, do not attempt without new inputs".
  - Those inputs are MR12, MR13 and [GalSect]. M4 is currently reduced to `TateWildFin` / `TateWildPart`, which is open.
- **R6 — Comparison of tempered groups.** tfg's `temperedPi1` is built from integral models. `andreEquiv'` compares it with André's group *read off semistable models*, not with Berkovich-analytic coverings.
  - [EtTh] uses the analytic / formal theta function on Ÿ. MR14 needs a bridge between Kummer classes in `H¹(Π^tp_Ÿ)` and functions on the formal Ÿ.
  - Formal GAGA for the relevant (non-proper, ℤ-covering) formal schemes may be needed. This is a likely hidden cost in MR14.
- **R7 — Archimedean side.** Aut-holomorphic structures ([AbsTopIII] §2) and the complex elliptic cuspidalisation (Cor 2.7) have never been formalised. Angular and radial log-volumes are not formalised either. Moderate risk.
- **R8 — Faithfulness drift in reused code.** The concrete layer deliberately deviates in three places:
  - `IndAut` enlarges Ism;
  - the archimedean container is larger than IUT IV's by `((m−1)/2)·log 2` per packet (`WallEquiv/VcI.md`);
  - the log-shell is written as `(2p)⁻¹ log(1+𝔪)`. This one is proved equal to `(p*)⁻¹ log 𝒪^×`, so it is harmless.
  
  MR29 must use IUT III's exact definitions, and MR30 must relate them to the comparator's concrete objects without changing the comparator challenge.
- **R9 — Universes and "inter-universality".** IUT's Θ-link is defined between objects of *different* universes, and its "species" / "mutations" formalism is in IUT IV §3. The algorithm itself only uses data up to isomorphism.
  - The current model works in `Type 0` with copies. A faithful reading may require stating the Θ-link between Hodge theaters in different universes, or proving that nothing depends on the choice.
  - This is a design question for MR0. It is not expected to be a mathematical obstacle, but it must not be silently trivialised.
- **R10 — 3.11 does not settle 3.12.** In every model so far, Step (xi) is equivalent to SS (`xi_iff_ss`, `WallEquiv.nonDerivability`). A genuine 3.11 is valuable because it turns the equivalence into a statement about IUT's real objects. It will neither prove nor refute SS.
  - The "redundant copies" dispute (EssLgc §1.2–1.3, "(RC-Θ)") concerns how 3.11's output is *used* in 3.12. That is out of scope here; `XiPrinciple` must not enter MR30.
- **R11 — Throughput and integration.**
  - About 4 concurrent Lean builds is the real cap.
  - Roughly 10 repos must be bumped in lockstep when Mathlib moves.
  - Several iut pins are already behind origin/main: tfg `10f1b91` vs `d5719ce`, pi1 `94acf94` vs `7647d28`, orbicurve-cores `d08559e` vs `21ce4b7`, elliptic-curves `8e2b208` vs `bebec3f`, oka `31c0576` vs `405aadd`. The first wave should include a pin bump.
- **R12 — Tightening Θ-data (MR1)** may force changes to `Concrete` proofs that the comparator challenge imports. The challenge must stay unchanged, so MR1 must keep the old fields derivable.

---

## 10. How the sizes were estimated

- **Calibration on this project's history:**
  - tempered-fundamental-groups grew to 184 k lines in 1015 commits over roughly 2026-09-27 → 10-13 (about 17 days, a fleet of agents). That is about 1.1–1.8 k lines per agent-day for foundational material.
  - `Iut/LogLink` (5.5 k lines, 15 files) and `Iut/HodgeTheater` (3.4 k) were built in about 2 days each by 1–3 agents. That is about 1–2 k lines per agent-day for IUT-specific material on top of existing foundations.
  - P13–P20 (3–6 k lines each) took 1–2 agent-days each.
- **Per-milestone sizing:**
  - **Line counts** were estimated as follows. First, count the results to be formalised in the cited sections, using the result lists of §4. Then multiply by an average of 0.3–1.5 k lines per paper-result. The lower factor is for definitional results, the upper for theorems whose proof leans on unformalised background. Finally, compare with the closest finished analogue: tfg for MR13, oka for MR10, LCFT for MR4, `Iut/LogLink` for MR26–MR29.
  - **Agent-days** use about 1 k lines per agent-day for foundations (MR2–MR16) and about 1.25 k for IUT-specific milestones. That includes review, rebases and validation.
- **Error bars.** Ranges are ±50 % at best. MR6/MR7 are order-of-magnitude only (estimated before the [LocAn] text was available). Milestones with "follow immediately from the definitions" proofs (MR24, MR28, MR29) carry an extra risk: the definitions themselves may need several iterations (R3).

---

## Appendix A. Texts used (exact files)

| Paper | File | Notes |
|---|---|---|
| IUT III | `~/review-iut3/iut3.txt` | May 2020; line numbers in §4.1 |
| IUT III (alt. OCR) | `~/iut-scratch/wall/txt/Inter-universal Teichmuller Theory III.txt` | Thm 3.11 at l.9069 |
| IUT I, II | `~/iut-scratch/wall/txt/Inter-universal Teichmuller Theory {I,II}.txt` | May 2020 / Dec 2020 |
| IUT IV | `~/iut-scratch/proofmap/iut4.txt` | |
| EtTh | `~/iut-scratch/wall/txt/The Etale Theta Function and its Frobenioid-theoretic Manifestations.txt` | Dec 2008 (`~/iut-scratch/etth/` holds only `papers.html`) |
| AbsTop I–III | `~/iut-scratch/abstop/Topics in Absolute Anabelian Geometry {I,II,III}.txt` | AbsTopIII Nov 2015 |
| FrdI, FrdII | `~/iut-scratch/frd/FrdI.txt`, `FrdII.txt` | |
| SemiAnbd, CombGC | `~/iut-scratch/p13/semianbd.txt` (use `grep -a`), `combgc.txt` | |
| CanLift | `~/orbicurve-cores/references/canlift.txt` | |
| EssLgc | `~/iut-scratch/wall/txt/Essential Logical Structure of Inter-universal Teichmuller Theory.txt` | for R10 only |
| LocAn ([Mzk5] of AbsTopIII), GalSect, TopSurr ([Mzk5] of AbsTopI) | `~/iut-scratch/papers/txt/{The Local Pro-p Anabelian Geometry of Curves,Galois Sections,Topics Surrounding the Anabelian Geometry of Hyperbolic Curves}.txt` | TopSurr: use `grep -a` |
| **Not available** | [AbsAnab], [GenEll], [NodNon], [QuCnf], [Lang], André (tempered) | must be obtained (R1, R2) |

## Appendix B. Source documents for the inventory

- `~/iut-wt-s2/Iut/*/README.md`, especially `LogLink/README.md` "What remains" (l.368–387) and "Not formalised" (l.338–343).
- `EtaleTheta/README.md` l.340–360 ("research-level") and `Reconstruction/README.md` l.142–144, 213–216.
- The lead's gap analysis, Zulip #485 (layers 1–6). It is recovered verbatim only from the lead's session transcript; no file copy exists. Layer mapping:
  - Layer 1 (Frobenioids) = MR16–MR19;
  - Layer 2 (extraction) = MR20–MR22;
  - Layer 3 (mono-theta) = MR13–MR15, MR23;
  - Layer 4 (global anabelian) = MR2–MR9;
  - Layer 5 (archimedean) = MR10;
  - Layer 6 (output) = MR24–MR30.
- Progress logs: `~/p18-progress.md`, `~/p19-progress.md`, `~/p20-progress.md`, `~/unitinduced-progress.md`, `~/tempered-theta-progress.md`, `~/s2-tempered-theta-progress.md`, `~/s2-lgp-progress.md`, `~/faithful-progress.md`, `~/session2-status.md`, `~/session2-instructions.md` (UPDATE 17, 17a).
- Wall documents: `~/iut-scratch/wall/report.md` (§9.2: the 13 modelling hypotheses), `roadmap.md`, `roadmap-v2.md`.

## Appendix C. Progress notes (append-only)

- **MR26, step 1 (wave 1, T8, 2026-12-12).** `Iut/Multiradial/LogLink/Local.lean`: the log-link on the genuine `F`-prime-strips at `V^non`. `logUnits` (`O^{×μ}_{\bar{ℚ}_p} → k∼`, `a ↦ 1 ⊗ a`; `G_v`-equivariant, multiplicative-to-additive, equal to the `p`-adic logarithm through `log_k`); `LogField` (`k∼` with the field structure transported along `log_k`), `logFrob D v = log(C_v)` (the Galois-model Frobenioid of `Π_v ↷ k∼^×`), `logFrobIso : log(C_v) ≅ C_v` over the identity of `D_v` (Prop 1.2 (i)); **`logLink : FStrip D → FStrip D`**, `LogLinkHom P Q := (logLink P).Iso Q` (Def 1.1 (iii)). Prop 1.2 (vi): `prop12_vi_ism` (`Ism` preserves the log-shells `𝓘_E` of the codomain for all finite `E/K_v`), `prop12_vi_inv`, `prop12_vi_containment` (log-shell containment of `O^×_{K_v}`), `prop12_vi_mono` (the mono-analytic `𝓘(G_v)` of MR11 is `𝓘_{K_v} ⊆ k∼`). Debts (`TODO(MR26)`): `log(†F_v)` is built from the model, not from the Kummer data of `†F_v` (MR21); the archimedean constituents are passed through (Def 1.1 (ii), MR10); shells #15, #16 still stand until `Iut/LogLink/*` is switched to `logLink`.
- **MR26, step 1, review fixes (wave 1, T8, PR #9 review, 2026-12-12).** The file now compiles (`oxMuEquiv_mk`: the torsion equality of `QuotientGroup.congr` is the named lemma `map_torsion_eq`; dead `first | rfl | …` fallbacks and unused binders removed). **`logLink` is constant at `V^non`**: `(logLink P).non.comp v` is `logFrob D v` for every `P` (a degenerate stand-in until MR21 provides the Kummer data of `†F_v`), and the archimedean constituents are `P.arc`. Prop 1.2 (vi) is now stated for the field of the log-link: `logLinkField P v` (the `Π_v`-field `k∼` underlying `(logLink P).non.comp v`, `logLink_ratFun`), its `Π_v`-action `logLinkFieldAct` (= the action on the rational functions of `logFrob`, `= galTilde ∘ piToG`), `logLinkUnits P v : O^{×μ} → logLinkField P v` (multiplicative-to-additive in the field, `Π_v`-equivariant, the `p`-adic log through `logRingEquiv`), `logLinkShell P v`, and **`logLink_prop12_vi`**: `O^×_{K_v}` of the domain lands in `logLinkShell P v`, which is fixed by `Π_v` and is carried by `log(†F)_v ≅ C_v` onto `𝓘_{K_v} ⊆ \bar{ℚ}_p`. `prop12_vi_ism`, `prop12_vi_inv`, `prop12_vi_containment`, `prop12_vi_mono`, `mono_invariant` remain MR11 statements specialised to `pv D v` (in `k∼`), not phrased through `logLink P`.

- **Hygiene refresh (wave 2, task hyg, 2026-12-15).** Supersedes the stale parts of §3.2 and §5 (those texts are left as written; append-only).
  - **§3.2 pins (iut `lake-manifest.json` on main after wave 1):** curves-jacobian `cb06131`; elliptic-curves `e70086a`; formal-schemes `e58ecf0`; continuous-kummer-theory `1d5194f`; weil-curves `1cadab4`; local-class-field-theory `a6655a8`; tempered-fundamental-groups `beadadc`; oka `7f2a624`; belyi `7206d78`; orbicurve-cores `d08559e`; pi1 `ed24c6c`; heights `f4379db`; genl `179e26f`; padic-log-volume `9a190da`; tate-curves-theta `d1fba94`; Mathlib `81a5d25`. The "origin/main" column of §3.2 (2026-10-14) is obsolete.
  - **#34:** the residual shell `CuspData.Iso.map_inertia` is gone. `CuspData.Iso` is now the subtype of `CuspData.IsoData` (group isomorphism and bijection of cusps) cut out by the *defining* predicate `IsoData.Compat` ("carries `I_c` onto `I'_{σ c}`"); `Iso.map_inertia` is a lemma. It is a definition of the notion, as for `CuspData.Iso.ofExtIso` (cusp-preserving by definition of isomorphisms of cuspidal extensions); [AbsTopI] Lemma 4.5 (v) (every `≃ₜ*` preserves cusps) stays open (MR8/MR9). The allowlist entry is removed.
  - **#38:** `LocalThetaData.decomp` is removed (MR1), but `bad_theta_model` (`Cor312/ThetaData/Basic.lean:234`, stand-in for `IsThetaRootModel` at `V^bad`, shell #37) is still a `shell`; removed by MR1.
  - **#43:** LCFT (`a6655a8`) now proves `localTateDuality` (`Duality/General.lean`), `localH3Vanishing` and `h3FiniteLevelVanishing` (`Duality/TateH3Local.lean`) and `TateDualityFor` for the simple modules `ℤ/ℓ`, `μ_ℓ` (`Duality/ZModPrime.lean`). The only open statement is `LocalEulerCharacteristic` (reduced to the simple modules by `localEulerCharacteristic_of_simple'`, `Duality/TateH3Local.lean:274`; the formula for the remaining simple modules is open). MR4.
  - **#44:** `CuspidalPresentation`, `CurveDivisorData`, `BoundaryEvaluation` (generalized-albanese) are not found in any package pinned by iut; the row is void unless generalized-albanese is pinned.
  - **New rows (tfg `TateS6`, MR13 step 7):** `SemistableReduction.TateS6.CovData.{hunr₀, hunr₁}` (`TateS6Cov.lean`; unramified residues (A1) of the Tate covers) and `TateS6.CovRational.{cusp, node}` (`TateS6Datum.lean`; rationality of nodes and cusps (R1)); class P, removed by MR13. They are `shell` entries of the allowlist.
  - **Table D (named hypotheses, STATUS.md §2c, not seen by the shell lint):** `hDGC` (MR7), `hEl` (MR9), `hAbs` (MR9), `TempSlimPiX` (MR13; `FISlim` deleted by P-PiYFIOpen), `CuspDecompFix`, `hKummer`, `TempRecon`/`PivCountable` (MR18), `PreservesBase`/`PreservesFrobeniusStructure` (MR16+MR13), `Cor53iv`/`TempAutLift`/`KummerLift`/`PFixedLift`/`TauLift` (MR18/MR21), `DeltaCharacteristic` (MR13/MR2), `hcore` and `IsThetaRootModel` (MR1), `IsQCyclotomic` (MR3). (`LevelsDominated`, formerly MR13/MR14, is proved for the Tate curve, `levelsDominated_tate`; line deleted 2026-12-23.) They are tracked by `scripts/debts.txt` (identifier, maximal number of lines, milestone); `scripts/shell_lint.sh --debts` fails if a count grows, and `--ratchet` runs it too.

- **MR26, step 2 (wave 2, T8b, 2026-12-15).** `Iut/Multiradial/LogLink/Prop12.lean`: IUT III Prop 1.2 (iii), (iv), (viii), (ix) for `logLink` at `V^non`, read in the completion `K_v = Kv D v` through `ι : K_v → \bar{ℚ}_p` and the Kummer isomorphism `log(†F)_v ≅ C_v` (`logRingEquiv`). `unitOfKv` (units `O^×_{K_v}` in the domain `O^{×μ}`), `logRingEquiv_logLinkUnits_unitOfKv` (the log-link is `ι ∘ log` on them). **`logLink_prop12_iii`**: `log` is an isometry on the deep units (`norm_padicLog_sub_padicLog`), maps each closed ball of deep units onto the ball of the same radius (`padicLog_image_closedBall`) and preserves its Haar measure (`measure_padicLog_image_closedBall`). **`logLink_prop12_iv`**: no monoid hom agrees with the log-link; a unit of `K_v` goes to `2p`, a non-unit under every ring endomorphism of `\bar{ℚ}_p`. **`logLink_prop12_viii`**: `𝓘(G_v)` → `logLinkShell P v` → `ι(𝓘_{K_v})`. **`logLink_prop12_ix`**: the normalised Haar log-volume of that log-shell in `K_v` is `monoLogVol G_v` (via `gvEquivKv : G_v ≅ Gal(\bar{ℚ}_p/K_v)`). Vertical line `logIter`, iterates `logIterSet`, and **`logIterSet_subset_logShell`** (upper semi-compatibility, Prop 3.5 (ii)(a), on the genuine log-links). Bridge to the model: **`taut_toFun_eq_logLink`** (`Iut.LogLink.LocalLogLink.taut` on `K_v` is the genuine log-link). Debts (`TODO(MR26)`): `logLink P` still `P`-independent at `V^non` (MR21); (vii) needs the archimedean log-link (MR10); (iii) only for balls, not all Borel sets; shells #15, #16 still stand, since `FrobCat.Iso` does not record the field structure that the model's `φ`/`kum` need (MR21 Kummer data).
- **MR23, step 2 (wave 2, T9b, 2026-12-15).** `Iut/Multiradial/MonoTheta/Rigidity.lean`. Proved: discrete rigidity for the Frobenius-like mono-theta environments of `MonoTheta/Env.lean` ([EtTh] Cor 2.19(ii); IUT II Prop 1.5, tentative numbering): `kummerN : envF (Θ n) ≅ modelN n`, **`discreteRigidity_envF`**, `frobSystem γ` / **`frobSystem_isoModel`** (any Frobenius-like projective system `(envF (Θ n), γ n)` is isomorphic to MR15's model system), from `Env.discreteRigidity_env`; also `envDCongr` and the `Cohomologous` equivalence/group lemmas. No new hypotheses (those of `kummer` levelwise, and `hlift` of `discreteRigidity_env`). Also proved, but **not** rigidity: normalisation lemmas `evalRes`, `IsNormalizedAt`, `isNormalizedAt_mul_kummer_iff_cohomologous_mem` (normalised constant multiples form a `Kμ`-coset), `isNormalizedAt_etaF_iff` (transfer along `hKummer`), `isNormalizedAt_etaF_mul_kummer_iff_cohomologous_mem`. They involve no environment, and `IsNormalizedAt` is not an invariant of the environment's isomorphism class. Open debts (`TODO(MR23)`): constant multiple rigidity ([EtTh] Cor 2.19(iii); IUT II Cor 1.12 per §6.4) at the level of environments; normalisation of the genuine theta class at the `√-1` points (the hypothesis `hn`; link to `ThetaValues.normalized_iff`); `Kμ` = Kummer image of `μ_{2l}`; Frobenioid-constructed transition maps, `Θ` on `tempFrobV`, `envD` from `Π_v`; shell #25 remains.

- **MR9 R8b step 3, part 1 + MR21 `PFixedLift` reduction (wave 2, R8b, 2026-12-15).** curves-jacobian pin `cb06131 → c3fe84d` (cj PR #2, `belyiCusp_spec_padic`; NF statements unchanged). New `Reconstruction/Cusp/BelyiSpecPadic.lean` (`BelyiCuspSpecPadic`, `belyiCuspSpecPadic` from `hDGCp`, `belyiCuspSpecPadic_completionAt` at `K_w`); `Thm19/DecompIso.lean` generalised to `[CharZero K] [IsSlimGk K Ω]` (`map_mem_ptDecomps_of_lift`, `ptDecompsBelyi`); new `Thm19/DecompIsoPadic.lean` ([AbsTopIII] Thm 1.9 (a) functoriality over `K/ℚ_p` and at `K_w`, from points with Galois Belyi data into all closed points). New `PrimeStrip/PFixedField.lean`: `pFixedLift_of_fieldLift` (`FieldLift` = [AbsTopIII] Cor 1.10 (h) at `v`: `Aut(Π_v)` compatible with continuous field automorphisms of `\bar{ℚ}_p`), `tauLift_of_fieldLift` (`V^good`). New debts in `scripts/debts.txt`: `hDGCp` (MR7, the DGC over finite extensions of `ℚ_p`), `HasGaloisBelyiData` (TODO(MR9), cj parallel task), `FieldLift` (reduction target; not consumed). **`PFixedLift`/`TauLift` are not discharged**; what remains (in order): `HasGaloisBelyiData` over `K_v`; NF-points map to NF-points; the bridge `π₁(X̲_v)` ↔ cj `arithmeticExt` over `K_v`; local `RecTripleIso` along `Aut(Π_v)` (1–3k lines); continuity/extension to `\bar{ℚ}_p` (Cor 1.10 (h)). Details: `Plans/MR9Plan.md`, "Wave 2 R8b".
- **MR26, step 3 (wave 3, MR26c, 2026-12-16).** Three files in `Iut/Multiradial/LogLink/`. `Prop12Borel.lean`: **`logLink_prop12_iii_borel`**, IUT III Prop 1.2 (iii) at `V^non` for **all Borel sets** of deep units of `K_v` (`μ(log A) = μ(A)` for every translation-invariant `μ` finite on `𝒪_{K_v}`, and `log_*(μ|_{deep}) = μ|_{closedBall 0 ‖2p‖}`), from general ultrametric lemmas (closed balls of positive radius form a generating π-system, `borel_eq_generateFrom_posClosedBalls`; an isometry of a closed ball onto a closed ball transports the restricted measure, `map_restrict_eq_of_isometryOn`; image version via Lusin–Souslin, `measure_image_of_isometryOn`). `Arc.lean`: **the Kummer part of Prop 1.2 (vii)** on the genuine `V^arc` constituents, `logLink_prop12_vii_kummer`: the readings `kummerRead` of `κ_v : O^▷ → A_{D_v}` through two isomorphisms `ψ, ψ' : D_v ≅ E_Λ` differ by an element of `ArchPolyIso` (`{±1} × Gal(ℂ/ℝ)`) preserving `closedBall 0 π`; logarithms of unit Kummer images lie in the log-shell and correspond modulo `2πiℤ`; `−1` is induced by inversion (`exp_neg_log_kummerRead`). `Column.lean`: the model column `logColumnKv v : LogColumn (K_v)`, an `abbrev` for the tautological column `Iut.LogLink.LogColumn.taut (K_v)` of the model layer (no second column), shown to be read off the genuine vertical line `logIter P` (`logColumnKv_link`: its links followed by `ι` are the genuine log-links of every level `n ≥ 0`), **`image_iter_subset_logIterSet`** (the model iterates lie in the genuine ones), `image_iter_subset_logShell`. Debts (`TODO(MR26)`): `logLink P` still `P`-independent at `V^non` (MR21), hence `logColumnKv` too; the archimedean log-link Frobenioid of Def 1.1 (ii) is still not constructed (`logLink_arc`: arc constituents passed through, MR10), so (vii) is proved for the Kummer structures only; shells #15, #16, #18 still stand (consumers quantify over arbitrary model links at the places of `F_mod`).

- **MR20 H3 at `V^bad` (wave 3, T6c, 2026-12-16).** Correction to the T6b note (`PivBad.lean`): `X̲_v` has `± = false` (`Xv_pm`), so `H_L = H` for its Galois data by definition (`DGv_HL`, `rfl`); no orbifold `Kummer.galA` is needed. New `PrimeStrip/FibreIso.lean` (formal): a compatible family over the pointed Galois objects of `Φ` with values in `Φ'` gives `Φ ≅ Φ'` (`natIsoOfCompatible`, needs cross-rigidity `IsRigidTo` both ways, (gal)/(dom) for `Φ'`, nonempty fibres); such a family exists along a chain if a sequence of pointed Galois objects of `Φ` dominates all of them and `Φ'`-fibre maps between Galois objects are surjective (`exists_compatibleTo`, `exists_natIso`); `FibreIso.conjEquiv`, `restrict_conjEquiv`. New `PrimeStrip/BasePoint.lean`: tfg's rigidity of `OrbGal.obj` holds across base points (`fibreMap_eq_of_eq₂`, `isRigidTo_galClassO`), `nonempty_fibre_galClassO`, **`exists_tempFibre_iso`** (`tempFibre V ≅ tempFibre V'` from `hctbl` at `V` and `GalFibreSurj`), `temperedToEtale_conjEquiv`. New `PrimeStrip/PivBadH3.lean`: `tempQuotient_of_ratPoint` (compact lift `Kummer.galA` at `V' ≤ A`, transported to `V`), the comparison of `piToG` with tfg's `piToGk ∘ tempToPi` (`pi1EquivOfEq_mk`, `pi1EquivC_mk`, `piToGX_piEquivGenuine_eq_one`, `quotient_of_ker`), **`piToGQuotient_of_pivCountable`**: H3 at `v ∈ V^bad` from `PivCountable D v`, `PivGalSurj D v` and `PivRatPoint D v`. New debts in `scripts/debts.txt`: `GalFibreSurj`/`PivGalSurj` (MR13: morphisms between orbifold Galois objects are surjective on fibres, i.e. tempered Galois theory for tfg's category) and `PivRatPoint` (MR20: a place over a `K_v`-rational point of `X̲_v`, e.g. the origin of `E_v/M`, cf. `EtaleTheta/Env/CuspBasePoint.lean`). `PivCountable` itself is **not** discharged (cofinal sequence: countably many covers up to domination and countably many semistable models; nothing new).

- **MR23, step 3 (wave 3, MR23c, 2026-12-16).** `Iut/EtaleTheta/Env/Normalized.lean`, `Iut/Multiradial/MonoTheta/ConstMult.lean`. Proved: the environment-level normalisation `MonoThetaEnv.IsNormalizedEnv M inc pr Kμ E` (some theta subgroup contains `inc(κ(pr e))·e` for all `e` in an evaluation splitting `E`, `κ ∈ Kμ`) and its invariance under isomorphisms compatible with `inc`, `pr` when `E` is transported (`Iso.isNormalizedEnv_iff`); for model environments `isNormalizedEnv_modelEnv_iff` (normalisation at `s^alg(x(G_K))` = `IsNormalizedAt`), `isNormalizedEnv_kummerIso_iff`; for `envD` the constant multiple statements with fixed evaluation splitting `isNormalizedEnv_envD_mul_kummer_iff` (under `hn`, exactly the `Kμ`-coset) and `isNormalizedEnv_envD_mul_kummer_unique` (no `hn`); on the Frobenius side `kummer_map_evalSplitF`, `isNormalizedEnv_envF_iff` (via `kummer`, `hKummer`); coset algebra for the normalised multiple relative to the hypothesis `hEvalKummer`, with `ThetaValues.normalized_iff` and `Kμ = kum(μ_m)` (`isNormalizedAt_mul_kummer_of_evalKummer`, `_rootOfUnity`, `_iff_of_evalKummer`). Not done (`TODO(MR23)`): the evaluation splitting is a datum, not constructed from the environment ([EtTh] Prop 1.8, Cor 2.19(iii)), so this is not yet Cor 2.19(iii); **`hn` is not discharged**: `hEvalKummer` is `hn` restated (cohomology of `x^*η` with `kum(Θ̈(i))` for an abstract `η`, an arbitrary homomorphism `kum` and an arbitrary `i`, with no `i^2 = -1`), not [EtTh] Prop 1.4(iii) / Thm 1.10, and discharging it needs MR15 Layer B (a genuine Kummer map and `thetaClassTemp`; genuine class: `exists_thetaClassTemp_points`); no result of this step is consumed elsewhere; shell #25 remains. `scripts/debts.txt`: new `hEvalKummer`, `hKummer` max raised (pass-throughs).
- **MR10 T7, step 1 (wave 3, 2026-12-16).** `Iut/AutHolomorphic/Elliptic/EllAut.lean`: automorphisms of `E_Λ` and the involution `[-1]`, towards [AbsTopIII] Cor 2.7 (a) ("the unique double cover `E → H`"). `isEllCusp_of_isIso` (an automorphism of any `(E, A)` is a cuspidalisation diagram with `U = E`); **`isIso_ellStr_iff`**: the automorphisms of the Aut-holomorphic space `E_Λ` are exactly the maps induced by `z ↦ a z`, `z ↦ a z̄` (`a ≠ 0`; via `exists_hom_rc_of_isEllCusp`, the coordinate form of the existing classification in `CuspModel.lean`, and `isMorphism_of_lift`); `rc_mem_lattice_of_isIso`. For abstract `(E, A) ≅ E_Λ` (`Fact (IsEllModel A)`): **`ellNeg A`** (`[-1]`), characterised model-implicitly as the inverse for `recAdd A` (`recAdd_ellNeg`, `eq_ellNeg_of_recAdd`), an automorphism (`isIso_ellNeg`), an involution, fixed points = `{x | x + x = 0}`, finite; **natural** in isomorphisms (`ellNeg_natural`) and central in `Aut(E, A)`; the quotient **`EllH A = E / [-1]`** with `toEllH` (continuous, surjective, fibres `{x, -x}`, two-to-one off the fixed points) and functorial `ellHMap`. Remaining for Cor 2.7 (a) (`TODO(MR10)` in the file): orbispace structure on `H`, the identification with the torsion-free index-2 subgroup of the orbifold `π₁`, and Cor 2.4 (cores of general elliptically admissible `X`). H5 (period lattice of `E_v`) and shells #18/#22 are untouched.

- **MR9 `HasGaloisBelyiData` + MR21 `FieldLift` continuous extension (wave 3, 2026-12-16).** curves-jacobian pin `c3fe84d → fead165` (cj PR #3, `hasGaloisBelyiData_bcExt_numberField`). `Thm19/DecompIsoPadic.lean`: `ptDecompsNF` (NF-points of `X = (X₀)_K`), `ptDecompsNF_subset`, `map_mem_ptDecomps_padic_numberField(')`, `map_mem_ptDecomps_padic_oncePunctured`, `map_mem_ptDecomps_completionAt_oncePunctured`: [AbsTopIII] Thm 1.9 (a) functoriality over `K/ℚ_p` at the NF-points with no Galois Belyi premise; the debt `HasGaloisBelyiData` is removed from `scripts/debts.txt`. New `PrimeStrip/QbarExtension.lean` (`dense_qbar`: `\bar{ℚ}` dense in `\bar{ℚ}_p`; `exists_continuous_extension`: continuous automorphisms of `\bar{ℚ}` extend to `\bar{ℚ}_p`) and `PrimeStrip/FieldLiftNF.lean` (`fieldLift_iff_fieldLiftNF`; `FieldLiftEt` for the profinite `π₁(X̲_v)`, equal to `FieldLiftNF` at `v ∉ V^bad`, implying it at `V^bad` given `TempAutExtends`; `pFixedLift_of_fieldLiftEt`, `tauLift_of_fieldLiftEt`). **`FieldLift`, `PFixedLift`, `TauLift` are not discharged**; the open input is `FieldLiftEt` (local Thm 1.9 (e) + continuity) and, at `V^bad`, `TempAutExtends`. Details: `Plans/MR9Plan.md`, "Wave 3".
- **MR21 `FieldLift`: continuity is automatic (wave 3b, 2026-12-19).** New `PrimeStrip/QbarContinuity.lean`: for `L/ℚ_p` finite, a field automorphism of `\bar{ℚ}` preserving `\bar{ℚ}^{G_L}` is continuous (`continuous_of_preserves_fixed`; the unit ball of `\bar{ℚ}^{G_L} = \bar{ℚ} ∩ L` is a henselian DVR, F. K. Schmidt's theorem from tfg `Setup/Schmidt`, integrality of the unit ball of `\bar{ℚ}`), and compatibility with `Aut(P)` along `π : P ↠ G_L` gives that preservation (`preserves_fixed_of_compat`). `PrimeStrip/FieldLiftNF.lean`: `fieldLiftNFOf_iff_fieldLiftAlgOf`, `FieldLiftEtAlg`, `fieldLiftEt_iff_fieldLiftEtAlg` ([AbsTopIII] Cor 1.10 (h), continuity; step (d) of the MR9 "Wave 3" plan). **`FieldLift`, `PFixedLift`, `TauLift` are not discharged**; the open inputs are now `FieldLiftEtAlg` (local Thm 1.9 (e) without continuity; new debt line) and `TempAutExtends` at `V^bad` (needs a profinite-completion statement for `temperedToEtale` in tfg, absent at `beadadc`). Details: `Plans/MR9Plan.md`, "Wave 3b".
- **MR9/MR21 `FieldLiftEtAlg`, step (a) (wave 4, 2026-12-19).** `Thm19/ArithBridge*.lean` generalised from number fields to `[CharZero K] [IsSlimGk K Ω]` (finite extensions of `ℚ_p`). New `PrimeStrip/LocalArithBridge.lean`: `piXArith` (`π₁(E ∖ {O})` genuine `≃ₜ*` `Π_U` of `arithmeticExt Ω (hypCurveE E)`, over `G_K`, matching `Δ`), `kbarHemi_piConstX`; `ConjConst X` (definition) with `fieldLiftAlgOf_piToGX_of_conj`, `fieldLiftEtAlg_of_conjConst`, `conjConst_oncePunctured_of_conj`. **`FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift` are not discharged**; remaining: (b) NF-points to NF-points, (c) local `RecTripleIso` (local `exists_conj_of_aut`), the passage from `π₁(E_v ∖ {O})` to the open subgroup `Π_v = π₁(X̲_v)`, and `TempAutExtends` at `V^bad`. Details: `Plans/MR9Plan.md`, "Wave 4".
- **MR9/MR21 `FieldLiftEtAlg`, step (a) completed up to one named input (wave 5, 2026-12-20).** New `Thm19/LocalBcExt.lean`: `exists_piEquiv_of_kIso` (a `K`-isomorphism of hyperbolic curves gives `Π_{U₁} ≃ₜ* Π_{U₂}` over `G_K` up to conjugation), `kIsoBc` (`E_K ∖ {O} ≅ (E ∖ {O})_K`, i.e. iut's `localize` is cj's `bcExt`), `exists_piEquiv_bc`. New `PrimeStrip/LocalOpenBridge.lean`: the open embedding `piToOnce : π₁(X̲_v) ↪ π₁(E_v ∖ {O})` with `piConstX_piToOnce`, `piToGX_piToOnce`; `exists_openEmbedding_piv_bcExt` (`Π_v` is an open subgroup of `Π_U` of `hypCurveXK K_v E_K`, matching `Δ`); the transfer `fieldLiftEtAlg_of_localNFConj`: `FieldLiftEtAlg D v` from three named inputs, `DeltaCharacteristicEt` (= `DeltaCharacteristic` at `v ∉ V^bad`, `deltaCharacteristicEt_of_deltaCharacteristic`), `PivAutExtends` (automorphisms of `π₁(X̲_v)` extend to `π₁(E_v ∖ {O})`: local `ExtendAut.exists_extend`, needs the local self-commensuration of `π₁(C_v)`) and `LocalNFConj` (step (c), local [AbsTopIII] Thm 1.9 (e) for `E_v ∖ {O}`). **No debt is discharged**: `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift` remain; steps (b), (c) are not attempted. Details: `Plans/MR9Plan.md`, "Wave 5".
- **MR9/MR21 `FieldLiftEtAlg`, step (b) first half; `LocalNFConj` restricted (wave 6 track B, 2026-12-20).** `Thm19/AutConj.lean`: `autG` over any `K` of characteristic `0` with slim `G_K`. New `Thm19/DecompIsoPadicAut.lean`: `map_mem_ptDecomps_padic_aut` (over `K/ℚ_p`, a `Δ`-preserving automorphism of `Π_U` of `(E ∖ {O})_K` maps NF-point decomposition groups to decomposition groups of closed points; input `hDGCp`). New `PrimeStrip/LocalNFPoints.lean`: `splits_Ψ₂Sq_XKu` (`E_K[2]` rational, from `SixTorsionRational`), `exists_aut_piU_ptDecomps` (every `α ∈ Aut(Π_v)` is the restriction along an open `j : Π_v ↪ Π_U` of a `Δ`-preserving `Φ ∈ Aut(Π_U)` mapping NF-point decomposition groups to point decomposition groups; inputs `DeltaCharacteristicEt`, `PivAutExtends`, `hDGCp`). **Not proved:** that the image points are NF-points (second half of step (b)). `LocalNFConj` is now restricted to curves `(E₀)_k` with `E₀` over a number field and `k/ℚ_p` finite (the unrestricted body is the plain definition `AutNFConj`); step (c) is **not discharged and not reduced**. No debt discharged or added; `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift` remain. Details: `Plans/MR9Plan.md`, "Wave 6".
- **MR9/MR21 `PivAutExtends` reduced to one named input, the self-commensuration of `π₁(C_v)` (wave 6 track A, 2026-12-20).** New `PrimeStrip/LocalCoreExtend.lean`: `coreOrb E = (E, 1, ⊥, ±) = C`, `piToCore : π₁(E ∖ {O}) ↪ π₁(C)` (`genuinePi1Cover (hemiCover E)`) with `index_range_piToCore` (index `2`, from cj's `hemi_orbiIncl`), `piConstX_piToCore`, `prCore`, `prOnce`; group theory `le_map_of_odd_relIndex`, `comm_aux`, `exists_restrict_of_maps_range`, `exists_extend_of_open` (`ExtendAut.exists_extend` along an open embedding); `isSlim_oncePunctured` (`π₁(E ∖ {O})` slim over any `K` with slim `G_K`, through `piXArith`); **`autExtendsOnce_of_core`**: `AutExtendsOnce X` from `π₁(E ∖ {O})` slim, `Gal(k̄/k)` slim, `ExtendAut.SelfComm (prCore X.E)` and `[π₁(E ∖ {O}) : π₁(X)]` odd. Proof by cases: if `π₁(C)` is slim, extend to `π₁(C)` and restrict, the index count replacing the "unique torsion-free index-2 subgroup of `Δ_C`" argument; otherwise some `z ∈ π₁(C) ∖ π₁(E ∖ {O})` centralises `π₁(E ∖ {O})` (`exists_central_of_not_isSlim`), so `π₁(E ∖ {O})` is itself self-commensurating (`selfComm_once_of_not_isSlim`). At `v`: `isSlim_pivOnce`, `pivAutExtends_of_core`. New `PrimeStrip/LocalCoverIndex.lean`: **`pivIndexOdd`** (proved: in the Galois model `σ ↦ σ(Q_ℓ) − Q_ℓ mod M̄` is a homomorphism onto a finite group of exponent `ℓ`, as all of `E(Ω)[ℓ]` is `K_v`-rational by elliptic-curves' `card_torsion_le_sq'` and `XKu_type`), hence **`pivAutExtends_of_selfComm`**: `PivAutExtends D v` from the single new named debt `PivCoreSelfComm D v` (`π₁(C_v)` is self-commensurating over `G_v`: [AbsTopII] Cor 3.3 (i) at `K_v`, the local form of the proved `HemiCore.hemi_selfComm`). **No debt is discharged**: `PivAutExtends` stays a named debt (now reduced; its consumers are unchanged), `DeltaCharacteristicEt` at `V^bad` is not attempted. Details: `Plans/MR9Plan.md`, "Wave 6 track A".
- **MR9/MR21 `FieldLiftEtAlg`, step (c) reduced; local NF-model (wave 7 track C, 2026-12-20).** New `PrimeStrip/LocalNFStage.lean`: `LocalNFConj` is proved from two new named debts: **`AutPreservesNFPoints`** (the `\bar{ℚ}`-descent of the image point: second half of step (b), given the proved first half) and **`LocalNFStageConj`** (`NFConj` for the NF-point permuting automorphisms, i.e. `LocalNFConj` restricted, formally weaker (implied by `LocalNFConj`, see `localNFStageConj_of_localNFConj`); it still contains the whole local NF-stage `RecTripleIso` chain), with `hDGCp` (`localNFConj_of_autPreservesNFPoints`; at `v`: `fieldLiftEtAlg_of_autPreservesNFPoints(_good)`). New `Thm19/NFModelE.lean`: the NF-model `\bar{ℚ}(x, y)` of `E ∖ {O}` over any field of characteristic `0` for `E` with algebraic coefficients (`nfModelE`, [AbsTopIII] Def. 1.7 for `(E₀ ∖ {O})_{K_v}`; `linearDisjoint_fnfE`, `adjoin_xFk_yFk_eq_top`), the first input of the local NF-stage chain. **Not proved:** the two new debts. No debt discharged; `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift` remain. Details: `Plans/MR9Plan.md`, "Wave 7".
- **MR9/MR21 `PivCoreSelfComm` discharged, hence `PivAutExtends` proved from `hDGCp` and the `j`-condition (wave 8 track A, 2026-12-20).** [AbsTopII] Cor 3.3 (i) for `C = [(E ∖ {O}) / ±1]` is now proved over any field `K` of characteristic `0` with slim `G_K` (in particular `K_v`), from the existence half of the rel-isom-DGC over the finite extensions of `K` and `j(E) ∉ excJ`, by the proof of MR8's `HemiCore.hemi_selfComm`. New `Cusp/CoverIsoDGCGen.lean` (Lemma G over `K`: `exists_ringIso_of_openSubgroup_iso_gen`), `Cusp/HemiArithGen.lean` (curves-jacobian's number-field-only `hemiPiXEmb`, `hemiPrC`, `hemiGkEquiv`, `hemi_hgen`, `isSlim_ker_hemiPrC₄` and iut's `hemiInv_conj`, repeated for `[CharZero K] [IsSlimGk K Ω]`), `Cusp/HemiSelfCommGen.lean` (`isSlim_hemiPiC`: `Π_C` slim; **`hemi_selfCommG`**), `PrimeStrip/LocalCoreSelfComm.lean` (transport to iut's `prCore`: `selfComm_prCore`; `relIsomDGC_finite_of_padic`; at `v`: `j_Xv_notMem`, **`pivCoreSelfComm_of_hDGCp`**, **`pivAutExtends_of_hDGCp`**, `fieldLiftEtAlg_of_autPreservesNFPoints_hj(_good)`: `FieldLiftEtAlg D v` without the input `PivAutExtends`). The `j`-condition `hj : ∀ c ∈ excJ, j(E_F) ≠ c` is an explicit hypothesis, as in MR8's `DStarCore`/`AutCK` (IUT I Def 3.1; `DStarCore.j_notMem_excJ` derives it from pi1's named `CanLift27ArithNonCM`, which is **UNPROVED** in pi1: a statement-only hypothesis, tracked in `debts.txt`). Debt `PivCoreSelfComm` removed from the ledger; `PivAutExtends` keeps its line (its consumers are unchanged) but is now a conclusion of `hDGCp` + `hj`. `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift` remain. Details: `Plans/MR9Plan.md`, "Wave 8 track A".
- **MR9/MR21 local NF-stage chain (wave 8 track B, 2026-12-20/21); `LocalNFStageConj` reduced to `LocalNFConstKummer`, not discharged.** New `Thm19/NFTestTransport.lean` (generic): `MapsNFDecomps` (an isomorphism of Galois models mapping NF-point decomposition groups to conjugates of NF-point decomposition groups), `isNFKummerTest_h1Congr` (the test of [AbsTopIII] Prop 1.8 (i) is carried along `h1Congr`), `exists_pow_eq_kummer_h1Congr` (Kummer classes of nonconstant NF-rational units, up to positive multiples, are carried along, given `P_U ↦ P_{U'}`). New `Thm19/StagePadic.lean`: the Jacobian inputs of the stages over finite extensions of `ℚ_p` (`jacDivFree_padicExt'`, `isKummerFaithfulJac_stage_curve_padic`, `eta_eq_one_iff_principal_constExt_padic` = Prop 1.6 (ii) for `U_K`, `placeOfF_eq_of_range_decompToPi_le_conj_padic`, `placeOfF_eq_of_ratSectionGk_conj_constExt_padic`). New `Thm19/NFConstQbar.lean`: `qbarRestrict` (ring isomorphisms of NF-portions restrict to `\bar{ℚ}` over any base field). The generic sections of `RecOrd`, `TripleIso`, `RecPoints`, `OrdMatch`, `RecTripleIso`, `NFConstEquiv`, `GalEquiv` now assume a torally Kummer-faithful field instead of a number field (`ord_ringEquivOfIso`, `ofG_stageConj_eq` over `K_v`); `CycloBridge` (`bridgeIso`, `gkIso`, `cycloIso`) and `AutConj` (`isoOfAutX`) hold over any `K` of characteristic `0` with slim `G_K`. **Not proved:** the lift data and the colimit over NF-stages, the constants on `\bar{ℚ}`, the local `RecTripleIso`, hence `LocalNFStageConj`. New `Thm19/NFConjAssembly.lean` (generic, any torally Kummer-faithful `k`): **`coe_galois_of_kummerConstCompat`**, **`exists_qbarConj_of_kummerConstCompat`**: the last two steps of the chain (`nfConst_galois`, `kbarRestrict`) for one curve and constants in `\bar{ℚ}`: a colimit map `H` intertwining the stage conjugations along `αX` (`StageConjEquivariant`) and `σ ∈ Aut(\bar{ℚ})` with `κ(σ c) = H (κ c)` (`KummerConstCompat`) give the conjugation property `NFConj`; `kummerConstCompat_qbarRestrict`, `isTorallyKummerFaithful_of_finite_padic`. New `PrimeStrip/LocalNFConstKummer.lean`: new named debt **`LocalNFConstKummer`** (such `H`, `σ` exist for every `Δ`-preserving NF-point permuting `αX`; at `v`: `LocalNFConstKummerAt`) and **`localNFStageConj_of_localNFConstKummer`** (proved), `localNFConstKummer_of_ringEquiv`. The content of the local lift data, `h1LimCycloEquiv` and `RecTripleIso` **moved** into the new debt (it did not shrink); `LocalNFConstKummer` is not formally weaker than `LocalNFStageConj`. Debts: added `LocalNFConstKummer`, `LocalNFConstKummerAt`; none discharged. Details: `Plans/MR9Plan.md`, "Wave 8 ... track B".
- **MR9/MR21 wave 9 (2026-12-21): `LocalNFConstKummer` replaced by the formally weaker `LocalConstKummer`; its `H` part proved; not discharged.** The proof of the conjugation property (`coe_galois_of_kummerConstCompat`) uses the colimit map `H` only at the constant stages `U_K` (`K / k` finite), on Kummer classes of constants, while `LocalNFConstKummer` asked for `H` on the whole colimit with the stage-conjugation property at every stage, including the stages removing non-NF points, which carry no Belyi cuspidalisation over `k/ℚ_p`. New `Thm19/ConstStageKummer.lean` (generic, any torally Kummer-faithful `k`): `constStage`, `ConstStageMaps`, `ConstStageConjEquivariant`, `KummerConstCompatConst` (the hypotheses restricted to the constant stages), `restrictConst` with `constStageConjEquivariant_restrictConst` and `kummerConstCompatConst_restrictConst` (the old hypotheses imply the new ones), **`coe_galois_of_kummerConstCompatConst`**, **`exists_qbarConj_of_kummerConstCompatConst`** (the conjugation property from the weaker hypotheses), `mem_fieldOf_conj_of_normalizes`, `piToGk_surjective_galois`, and the canonical family **`constStageMap αX ψ χ`** (`constH1Iso`: the restriction of `αX` to `Π_{U_K} ≃ Π_{U_{ψ(K)}}` with coefficients `χ`) with **`constStageConjEquivariant_constStageMap`** (for any `αX`-equivariant `χ`; via `h1Congr_stageConj`, no lift data). New `PrimeStrip/LocalConstKummer.lean`: new named debt **`LocalConstKummer`** (+ `LocalConstKummerAt`): the premise of `LocalNFStageConj`; conclusion: a constant-stage family `H` with `ConstStageConjEquivariant` and `σ ∈ Aut(\bar{ℚ})` with `KummerConstCompatConst`. Proved: `localConstKummer_of_localNFConstKummer` (**formally weaker**), `localNFStageConj_of_localConstKummer`, `localConstKummer_of_constStageMap` (a `σ` compatible with the canonical family suffices), and the forms at `v`. **Honest scope:** the `σ` part (the local `RecTripleIso` chain restricted to the constants) remains in `LocalConstKummer` and did not shrink; `LocalNFStageConj`, `AutPreservesNFPoints`, `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift` remain open. Debts: added `LocalConstKummer`, `LocalConstKummerAt`; `LocalNFConstKummer(At)` are no longer on the path to `LocalNFStageConj` (they remain as the statements of the formal-weakness theorems); none discharged. Details: `Plans/MR9Plan.md`, "Wave 9".
- **MR15 Layer B: the mono-theta environment computed from `Π^tp_X` (2026-12-21); functoriality depends on one new named debt.** New `Iut/EtaleTheta/Env/Genuine.lean`. **What is proved, with no hypothesis:** the algorithm of [EtTh] Cor. 2.18(ii) works by transport, in the sense of `Env/Transport.lean`. `envOf e` is the model environment of the theta setting moved along `e : P ≃ₜ* PX`, `monoThetaEnv P hP` uses a chosen `e`, and `envOfIso` / `monoThetaEnv_equiv` give `monoThetaEnv P ≅ modelEnv` over `e`. For the genuine setting (`X = E_q ∖ {O}`, `Δ_Θ`, `Env/ThetaSystem.lean`) these are `monoThetaEnvTemp T hL n x P hP`, **`monoThetaEnvTemp_equiv`** (`≅ thetaEnv T hL n x`) and **`monoThetaEnvTemp_self`** (`monoThetaEnv (Π^tp_X) ≅ thetaEnv`, the model). This part is formal (true by construction: the model transported along a chosen isomorphism; nothing is reconstructed from `P`). It does not discharge shell #28 or the "Done when" item `monoThetaEnv_equiv`; it is the shell-#28 statement only in the weak sense that the environment is built from `Π^tp_X` and a class `x` (for the theta environment, `thetaClassTemp`). The class is an input: it is not reconstructed from the abstract group `P`. **The content is functoriality** (Cor. 2.18(ii), (iv)): `exists_iso_envOf`, `exists_iso_envOf_indep` (independence of `e`) and `exists_iso_monoThetaEnv` / `exists_iso_monoThetaEnvTemp` (an isomorphism over any `f : P ≃ₜ* P'`). They hold under `AutLiftsToEnv`: every automorphism of the topological group `PX` lifts to an automorphism of the model over it. For the genuine setting this is the **new named debt `TempThetaAutLift`** (a statement about a given class `x`, intended and expected true only for `x = thetaClassTemp`, expected false for general `x`; it adapts [EtTh]'s `X̲`, `l·Δ_Θ` statement to `X`, `Δ_Θ`). `autLiftsToEnv_iff_functorial` proves that it is *equivalent* to the functoriality, so the debt is no stronger than the claim. It implies Cor. 2.18(i) for `Π^tp_Y` (`isCharacteristicT_piY_of_tempThetaAutLift`). It is reduced (`autLiftsToEnv_of_thetaAutLift`, from `exists_aut_autPY_eq`) to the class-level `ThetaAutLift`: automorphisms preserve `Π_Y`, `Π_Ÿ`, the Kummer cocycles and the theta class up to a Kummer class and an admissible shift ([EtTh] Thm. 1.6 / Cor. 2.19(iii)). `ThetaAutLift` is not assumed anywhere. **Rigidity for the genuine environments:** `cyclotomicRigidity_monoThetaEnvTemp` (Cor. 2.19(i)) and `discreteRigidity_monoThetaEnvTemp` (Cor. 2.19(ii)) are moved along `monoThetaEnvTemp_equiv` (and `thetaTower_model`), with the same named hypotheses as the model versions (`FISlim` (now `TempSlim`, P-PiYFIOpen), `hG`, `hsurj`, `hLgen`, `hx13`; `hlift` for (ii)). **Not done:** constant multiple rigidity (Cor. 2.19(iii)): the evaluation splitting is still a datum. `hn` and its restatement `hEvalKummer` are not discharged. `hlift` of `discreteRigidity_thetaEnv` is not discharged by `TempThetaAutLift`: that would need every automorphism of the level-0 model to come from a *continuous* automorphism of `Π^tp_X`, while Cor. 2.18(iii) (`piX`) gives only a group automorphism. The `X̲`, `l·Δ_Θ` version (`Env/ThetaLTors.lean`) is not covered. Shells #10 and #29 remain. `scripts/debts.txt`: new `TempThetaAutLift` (10), `AutLiftsToEnv` (20, its generic form), `ThetaAutLift` (5, premise of the reduction only). `FISlim` goes from 68 to 72 (pass-throughs). Nothing discharged.
- **MR9/MR21 wave 10 track A (2026-12-21): `LocalConstKummer` reduced to a published theorem (Mochizuki 2007, Cor 2.12).** New named debt **`LocalAbsGCConst`** (+ `LocalAbsGCConstAt`, `PrimeStrip/LocalAbsGCConst.lean`): for the `Δ`-preserving, NF-point permuting automorphisms `αX` of the Galois model of `(E₀ ∖ {O})_k` (the premise of `LocalConstKummer`), a field automorphism `s` of `k̄` with `s(g·z) = αX(g)·s(z)`. This is the constant-field part of [Mzk, *Absolute anabelian cuspidalizations of proper hyperbolic curves*, J. Math. Kyoto Univ. 47 (2007)] **Cor 2.12** (absolute `p`-adic Grothendieck conjecture for hyperbolic curves of Belyi type; every hyperbolic curve of genus `≤ 1` defined over a number field is of Belyi type, loc. cit. Rem 2.13.2): `αX` arises from an automorphism of the universal profinite étale covering, which acts on its constants `k̄`. It is **not proved** here and it is **not** formally weaker than `LocalConstKummer`: the content moved into a published, refereed theorem. Proved (new generic `Thm19/ConstKummerConj.lean`): `gkConj` (`ψ = s(·)s⁻¹` on `G_k`, `piToGk_gkConj`), `kbarMuAut`, `zHatConj` (`s` on `μ_n` and `Ẑ(1)`, `αX`-equivariant), `mk_eq_one_of_isMulCoboundary_proj`, `eq_of_map_proj` (`H¹(Π_U, Ẑ(1))` is detected on the `μ_n`-components), **`constH1Iso_kummerMapZHat_const`** (`constH1Iso αX ψ χ` maps `κ_K(c)` to `κ_{ψ(K)}(s c)`; explicit Kummer cocycles with the roots `z`, `s z`), `ratClosureRestrict`, **`exists_constKummer_of_kbarConj`**. In `PrimeStrip/LocalAbsGCConst.lean`: **`localConstKummer_of_localAbsGCConst`**, `localNFStageConj_of_localAbsGCConst` (directly, restricting `s` to `\bar{ℚ}`), and the forms at `v`. `LocalConstKummer(At)` keep their lines (`localNFStageConj_of_localConstKummer` still consumes them) but are now conclusions of `LocalAbsGCConst(At)`. Still open on this path: `AutPreservesNFPoints` (+At), `DeltaCharacteristicEt` at `V^bad`, and therefore `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift`. Cor 2.12 needs no NF-point premise; a debt without it would also give `LocalNFConj` directly and bypass `AutPreservesNFPoints`. That is not done here; it is left to the lead. Details: `Plans/MR9Plan.md`, "Wave 10 track A".
- **MR9/MR21 wave 10 track B (2026-12-21): `AutPreservesNFPoints` (+`At`) reduced to two standard named inputs; not discharged.** Route: over `K₁ = \bar{ℚ} ∩ k` every closed point of `X_{K₁}` is an NF-point, so no descent of the Cor 3.8 (d) open is needed there. New `Thm19/DecompIsoAutGen.lean`: **`map_mem_ptDecomps_aut_gen`** ([AbsTopIII] Thm 1.9 (a) for `Δ`-preserving automorphisms of `Π_U` of `(E₀ ∖ {O})_K` over any `K ⊇ K₀` of characteristic `0` with slim `G_K` and `CycNoExponent K Ω 3`; from cj's generic `cor38_exists_of_data` and `hasGaloisBelyiData_bcExt_numberField`; input `RelIsomDGCFin K`). New `PrimeStrip/LocalNFDescent.lean`: named debts **`SubPadicDGC k`** (rel-isom-DGC over the subfields of `k` and their finite extensions, i.e. [LocAn] Thm A over sub-`p`-adic fields, the literature theorem of `hDGC`/`hDGCp`) and **`NFHenselComparison p k E₀`** (+`At`: an iso `c : Π_{X_k} ≃ₜ* Π_{X_{K₁}}` for some `K₁ ⊇ K₀` with `K₁ → k`, matching `Δ`, NF-point decomposition groups to NF-point decomposition groups, and `c⁻¹` of every closed-point decomposition group of `X_{K₁}` an NF-point decomposition group of `X_k`; `G_{K₁}` slim with `CycNoExponent 3`; true for `K₁ = \bar{ℚ} ∩ k` by Krasner, the invariance of the geometric `π₁` of curves under `\bar{ℚ} ⊆ Ω` [SGA1 XIII 2.12, 4.6], and functoriality of decomposition groups); **`autPreservesNFPoints_of_nfHenselComparison`** (proved: `Φ₁ = c Φ c⁻¹`, Thm 1.9 (a) over `K₁`, back along `c⁻¹`; gives even the statement without the proviso `Φ(D) ∈ ptDecomps`), `autPreservesNFPointsAt_of_nfHenselComparison`, `fieldLiftEtAlg_of_nfHenselComparison_hj(_good)`. Honest scope: the `\bar{ℚ}`-descent content now sits in `NFHenselComparison` in its standard form (invariance of `π₁`, no automorphism, no Belyi cuspidalisation); the finiteness of `Isom` schemes is no longer needed. Neither new debt is proved. Still open on this path: `NFHenselComparison`, `SubPadicDGC`, `LocalNFStageConj` (via `LocalConstKummer`), hence `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift`.
- **MR13/MR2 wave 10 track C (2026-12-21): `DeltaCharacteristicEt` proved at every `v` (in particular at `V^bad`) from two arithmetic inputs ([AbsAnab] Lemmas 1.1.4 (ii), 1.1.5, 1.3.8).** New `PrimeStrip/DeltaCharEt.lean`. `homRank ℓ U = dim_{ℚ_ℓ} Hom_cont(U, ℚ_ℓ)` (`contHom`; `homRank_congr`: invariant of topological groups). **Proved, generic** (`map_eq_one_iff_of_homRank`): for a continuous surjection `φ : P ↠ G` from a profinite group onto a Hausdorff group, primes `p ≠ ℓ` and `n > 0`, if (G) `homRank p U = homRank ℓ U + [G : U]·n` for open `U ≤ G` and (P) `homRank p H − homRank ℓ H = homRank p φ(H) − homRank ℓ φ(H)` for open `H ≤ P`, then every automorphism of `P` preserves `ker φ` (an open `H` contains `ker φ` iff `[G : φ(H)] = [P : H]`, `ker_le_iff_index_map`; this index is detected by `homRank`; `ker φ` is the intersection of the open subgroups containing it). **New named debts**: `GkHomRankPadic` (generic local class field theory: `dim Hom(G_{k'}, ℚ_p) = [k' : ℚ_p] + 1`, `dim Hom(G_{k'}, ℚ_ℓ) = 1`; [AbsAnab] Prop 1.2.1) with its instance `GkHomRankAt D v`, and `DeltaHomRankEt D v` (condition (P) for `piConstX : π₁(X̲_v) → G_v`: Tate duality `H²(G_{k'}, ℚ_ℓ) = 0` plus [AbsAnab] Lemma 1.1.5, the weight argument). The difference of `p` and `ℓ` is needed: at `V^bad` the Tate-curve covers give `G`-invariant homomorphisms `Δ → ℚ_p`, `ℚ_ℓ`. **`deltaCharacteristicEt_of_homRank`**, `fieldLiftEtAlg_of_autPreservesNFPoints_hj_homRank`. This is a reduction to the arithmetic inputs of the published proof; the group-theoretic part of Lemma 1.3.8 is proved, not moved. `DeltaCharacteristicEt` keeps its ledger line (consumers), 12 → 20; see `Plans/MR9Plan.md`, "Wave 10 track C".
- **MR1 (2026-12-21): shell #39 (`hcore`) discharged; shell #37 (`IsThetaRootModel`) refined, not discharged.** (1) `hcore`: `AdmissiblePrimeData.orbicurveData`/`localThetaData`, `EllipticCurveData.thetaData` and `Tripod.thetaDataOf` take the elementary condition `hj : ∀ c ∈ AffOrbicurve.excJ, E.j ≠ c` instead of `HasCoreUniversally F E`. The core condition of IUT I Def 3.1(d) is derived inside (`Anabelian/CoreOfJ.lean` `hasCoreUniversally_of_j`, now universe-polymorphic via `OrbicurveCores.canLift27.{u}`, a theorem of orbicurve-cores). The excluded set of the tripod (`CurveInputs.excCore`, `CoreFinitenessHyp`) is now "exceptional `j`". The debt line `hcore` (28) is deleted. (2) `IsThetaRootModel ℓ X S := IsTypeOneEllTors ℓ X ∧ X.M = S.graphLine ℓ` ([EtTh] Def 2.5(i) with Def 2.1 *in the record model*; formerly an alias of `IsTypeOneZModPM`). `Orbicurve.isThetaRootModel_iff_resid_ker` states it with the graph character `TateStructure.resid` (its kernel is `M ∩ E(k)[ℓ]`). `isTypeOneZModPM_of_isThetaRootModel` is the bridge. The existence proof is `AdmissiblePrimeData.localThetaRoot` (`|E(K_v)[ℓ]| = ℓ²` from `TateFamily.torsion_surj`). Still open: the statement on the genuine tempered π₁ (graph quotient `Π^tp_X ↠ ℤ`, `Δ_X ≅ E[ℓ]`), MR13/MR14. The debt line `IsThetaRootModel` stays (relabelled, 4 → 8 lines, all in its own module and the existence proof). `LocalThetaData.bad_theta_model` is retagged `def` in the shell allowlist (no longer a duplicate of `bad_type`). The "Done when" of MR1 (`… ↔ EtTh.IsType1EllTorsPm …` on genuine π₁) is therefore **not** met.
- **MR30 Phase I, WP-S (2026-12-22): Phase I switch for the MR9 `FieldLift` chain.** New `PrimeStrip/Phase1Switch.lean`. The local [AbsTopIII] Thm 1.9 (e) / Cor 1.10 (h) for `π₁(X̲_v)` is taken as the **named Phase I assumption** `AbsTopIIICor110h D v := FieldLiftEtAlg D v` (debts.txt line; `Plans/MR30Phase1.md` §3.1 #12). Proved from it: `FieldLiftEt`, `FieldLiftNF`, `FieldLift`, `PFixedLift` (every `v`, with `TempAutExtends` at `V^bad`) and `TauLift` (`v ∉ V^bad`). New proof `deltaCharacteristic_of_deltaCharacteristicEt` (`DeltaCharacteristic` from `DeltaCharacteristicEt` at every `v`, along `TempAutExtends` at `V^bad`). `resInputs_phase1(_all)`: `ResInputs` (hence `vdashRes`, `FStrip.vdashClass`, `FStrip.rlfClass`, `ThetaHT.isoToD_bijective`) from `AbsTopIIICor110h`, `DeltaCharacteristicEt` and, at `V^bad`, `TempAutExtends`, `PivCountable`, `PivGalSurj`, `PivRatPoint` and **`TauLift`**. `TauLift` at `V^bad` (IUT I Ex 3.2 (vi)(f), the `μ_{2l}`-orbit of `q̲_v`) is **not** a consequence of the field statement; it is IUT-internal and stays an input (to be proved in WP-B1/WP-H2). The waves 5–10 reductions of `FieldLiftEtAlg` stay as Phase II work. No debt discharged.
- **MR30 Phase I WP-A2 (2026-12-22): archimedean mono-analytic log-shells of `D⊢`-strips, genuine, no hypotheses.** New `PrimeStrip/ArcLogShell.lean`. The log-shell `I(D⊢_v)` of a `TM^⊢`-object `C` is the closed disc of radius `π` in `ℝ × log(C^×)`. Here `log(C^×)` is the line of one-parameter subgroups `ℝ → C^×`, with the intrinsic norm `2π / (least period)`. The log-shell carries the involution (inversion of the angular line) and the `ℤ/2`-action. Proved: continuous homomorphisms `ℝ → S¹` are `exp(i c ·)`. On the model `O^▷_ℂ`, the log-shell is the closed `π`-disc of `ℂ` and the involution is complex conjugation. Every `TM^⊢`-automorphism acts through `ℤ/2`; the radial rescalings act trivially, although they are automorphisms of `(O^▷_ℂ, (0,1])`. Functor `DVdashStrip.arcLogShellFunctor D v : DVdashStrip D ⥤ Type`, `ℤ/2`-equivariant. The groupoid instance on `D⊢`-strips moved from `Main.lean` to `PrimeStrip/VdashGroupoid.lean`. Deviation **(verify against [AbsTopIII] Prop 5.8 (v))**: the radial line is the abstract `ℝ`, normalised by the metric on the units (IUT III Rem 1.2.1 (ii)); it is not identified with `log` of the ray `C→`, because no such identification is intrinsic. Log-volumes and packets: WP-A3.
- **MR30 Phase I WP-L (2026-12-23): log-links of genuine F-strips.** `LogLink/Local.lean`, `Arc.lean`, `ArcFrob.lean`, `Prop12.lean`. `logLink P` is built over the `D`-strip of `P` plus chosen Kummer identifications (`kummerIdNon`, `kummerIdArc`), and `V^arc` is constructed (`logArcCompOf`, `κ_log` from the chosen `T`). Prop 1.2 (i) holds by construction (`rfl`); (ii)–(ix) remain model-level and independent of `P`. The `Gal(ℂ/ℝ)` ambiguity of `κ_log` comes from the chosen `T`, not from Prop 1.2 (vii).
- **MR30 Phase I, P-PivRatPoint (2026-12-23): `PivRatPoint` proved, debt discharged.** New `Anabelian/Genuine/RatPoint.lean`: for an elliptic curve `E` over a field `k` of characteristic 0 and any model `(E, ℓ, M, ±)`, `nonempty_ratPoint : Nonempty (RatPoint (galoisData E ℓ M pm))`. Proof: `Q_ℓ = (x_Q, y_Q)` is affine and the generic `x` lies in `k(x_Q, y_Q)` (`xG_mem_adjoin`, `n • Q_ℓ = G` computed in `E(k(x_Q, y_Q))`); `F_X ⊆ k(x_Q, y_Q)` (`mem_adjoin_of_mem_F`, `QField_fixing_le` + infinite Galois theory over `k(x)`); `ptHom : k(E) → Ω` sends the generic point to `Q_ℓ` (injective by Zariski's lemma, `x` transcendental); a Chevalley extension of the place at infinity along `ptHom` has rational residues on `F_X` (`exists_const_ordInfty_sub_pos`, as in `Env/CuspBasePoint.lean`). `PrimeStrip.pivRatPoint` instantiates it at `X̲_v`. The hypothesis is removed from `tempPiv_quotient`, `piToGQuotient_of_pivCountable`, `resInputs_of_bad`, `resInputs_phase1(_of_homRank, _all)`, `HT.isoToD_bijective_phase1` and `Phase1StripHyp`; its `scripts/debts.txt` line is deleted. H3 at `V^bad` now needs only `PivCountable` and `PivGalSurj`.
- **MR30 Phase I, WP-H2c (PR #58, 2026-12-23): `Cor53i` proved (`cor53i_of_cmod`).** `AutRigid` of `fCircFrob`, `fStarFrob` has no named hypotheses; `AutLift` follows from the §3.1 inputs `hEl`, `hS`, `hDGC`, `hj` and `CmodSemiAbsConj` (#19). The route through `modelFrob_autRigid` with `π_c = id`, `π_n = 0` is not used (`DivGen` is false there). No new IUT-internal debt; one new named classical input, `CmodSemiAbsConj` (§3.1 #19, debts.txt). Details: `Plans/MR30Phase1.md`, WP-H2c; statement site `Multiradial/Theater/NFBridge.lean`.
- **MR30 Phase I, P-TauLiftBad (2026-12-24): `TauLift` at `V^bad` reduced exactly to `FieldLiftFixesJ`; proved only when `ι(j(E_v)) ∈ ℚ_p`.** New file `PrimeStrip/TauLiftBad.lean`. It adds no new hypothesis and no new debt. Proved equivalences, under `Π_v ↠ G_v` plus `FieldLift` (or the Phase I rows #12, #8, #7): `TauLift ↔ TateParamLift ↔ TateParamFixed ↔ FieldLiftFixesQ ↔ FieldLiftFixesJ`. Here `FieldLiftFixesJ` says that every continuous field automorphism of `\bar{ℚ}_p` compatible with an automorphism of `Π_v` fixes `ι(j(E_v))`. The ingredients are `mem_tauOrbit_bad_iff`, `lift_unique` (`KummerRigid`), `tateJ_map` (new; `j(E_q)` commutes with continuous ring maps) and `TateParameter.tateJ_injective`. Proved case: `tauLift_bad_of_mem_padic_phase1` and `tauLift_bad_of_j_rat_phase1` (`j(E_F) ∈ ℚ`), plus `resInputs_of_bad_of_mem_padic`. `FieldLiftFixesJ` in general is not given by any §3.1 row as formalised. It is expected true via Mzk 2007 Cor 2.12 (absolute `p`-adic GC) or via [EtTh] Thm 1.6 / Cor 2.8. `TauLift` stays the hypothesis of `resInputs_of_bad`. It is not shown to be false or ill-posed. Plan §3.2 row updated.
- **MR30 Phase I, WP-T (2026-12-24): Θ-pilot and q-pilot `F^{⊩▶×μ}`-strips and the Θ×μ_gau/LGP-link as a full poly-isomorphism (PR #74).** New files `Multiradial/ThetaLink/{PilotStrip,Link}.lean`. No new debts or named hypotheses.
  - The Θ-pilot `O^▶` at `v ∈ V^non` is generated by `(τ_v^{j²})_{1≤j≤l^⋇}`. Proved: it is `≅ ℕ` and the Galois action is trivial. The Θ-pilot `F^{⊢▶×μ}`-strip is proved isomorphic to the model.
  - `thetaLink D C := Set.univ` of scaled isomorphisms. The scale is the `ℝ_{>0}`-action of IUT II Cor 4.10 (v); this is a modelling choice.
  - Proved: the link is nonempty, every element has scale `C`, and every element maps the Θ-pilot to the q-pilot. Also proved: Rem 4.10.3 (iii) (label `j` is compatible iff `j = 1`) and Cor 4.10 (iv) at `V^non` (the unit portions form the full poly-isomorphism).
  - The pictures are combinatorial or hold by construction.
  - The strips depend on `D` only, not on an `HT`. Shells #12, #13 are superseded for Phase I, not deleted.
- **MR30 Phase I, WP-Λ (2026-12-25, PR #81): the Gaussian log-theta-lattice built from `D` (IUT III Def 1.4, Prop 1.3, Thm 1.5).** New `Multiradial/Lattice/{LogLinkHT,Lattice}.lean`. No new debts or named hypotheses (DeltaCharacteristic, PivCountable +3, Phase1StripHyp +1, pass-through).
  - `HTLogLink A B`: `Ξ` (isomorphism of the associated `D`-data) plus classes `log(†F_□) ≅ ‡F_□` over it, for `†F_>`, `†F_T`, `†F_J`. `HTLogLink.toD_bijective` (Prop 1.3 (i), (ii)) proved from IUT I Cor 5.3 (ii).
  - `ht D a := HT.ofThetaData D`, `vert D a :=` full log-link, `horiz D a := thetaLink D 1` (WP-T; from `D`, not from the vertices). Thm 1.5 (i) proved under `Phase1StripHyp`; (ii) restated; (iv) weak (functoriality); non-commutativity field-level; (iii) vertical part and (v) open.
  - Shells #12, #13, #17, #24 deleted; the model chain `Thm311*`, `GalKummer*`, `WallEquiv` retargeted to `ModelColumns D`.
- **MR30 Phase I, WP-C4 (2026-12-24, PR #68): cyclotomic rigidity for the global data (c), uniqueness half.** New `Multiradial/Global/CycloRigid.lean` (generic; no named hypotheses, no debts). It adapts the argument of IUT I Ex 5.1 (v) ("`Q_{>0} ∩ Ẑ^× = {1}`", the paper's for `∞κ`; for `F^×`/`O^▷_p` the paper cites [AbsTopIII] Thm 1.9 (d)) to `K^×` with one valuation. For `pr : Q → Gal(Ω/K)` with open image (`K` of characteristic `0`, `Ω = K̄`) and a valuation `w` with a uniformiser `f`, a continuous `Q`-equivariant automorphism `χ` of `Ẑ(1)` with `χ_*κ(f) ∈ κ(O^▷)` is the identity (`eq_of_map_kummerQ_mem`). Consequences: an isomorphism of cyclotomes `Λ ≅ Ẑ(1)` compatible with the Kummer classes of `O^▷` is unique, for any `Λ` (`rigidIso_unique`); the semilinear coefficient legs over an automorphism `τ` of `Q` that are compatible with Kummer theory are unique (`legs_unique`), and over `conj γ` they are exactly `{pr(γ)·}` (`compatibleLegs_conj`). So the leg that WP-C3 (PR #59) chose is derived as the unique leg preserving the model Kummer classes `κ(O^▷)`; the cyclotome and the Kummer subset are the model's. The transport invariance with the derived leg (`legMap_eq_of_isKummerCompatible`) holds for every inner `τ`; its content is still `ContH1.conjSMul_eq`. **Not done:** the group-theoretic cyclotome `μ^Θ_Ẑ(π₁(C̲_K))` (it needs `Δ_X` and the cusps reconstructed from `Π`; `M_X` exists only in Galois models, `Thm19/CycloIso.lean`); the existence half ([AbsTopIII] Thm 1.9 (b), (d)), not assumed; the Phase I instance at `Aut(π₁(C̲_K))` (done afterwards in WP-C5, PR #79, see the next entry).
- **MR30 Phase I, WP-C5 (2026-12-25, PR #79): Phase I instance of WP-C4 at `Aut(π₁(C̲_K))`; rigidity with `w(f) ≥ 1`.** New `Multiradial/Global/CycloRigidStar.lean`; additions to `Global/CycloRigid.lean`. No new debts or named hypotheses (hDGC, hEl +14 each, pass-through in the `*_phase1` instances). (1) At `Q = Aut(π₁(C̲_K))`, `K = F_mod`, `w = primeVal v`: over `conjStar a = conj σ_a` the Kummer-compatible coefficient legs are exactly `{σ_a·}`, at one prime (`compatibleLegsStar`) and at all primes (`compatibleLegsAllStar`; `nonempty_heightOneSpectrum`). WP-C3's transport is `legMap` of this leg (`transport_eq_legMap`, by unfolding). Every Kummer-compatible leg induces the transport (`transport_eq_legMap_of_compatible`). `kumFmodStar_transport` is restated with the derived leg (`kumFmodStar_legMap`), with Phase I instances at `prStar`. (2) `eq_of_map_kummerQ_mem_of_pos`: `χ_*κ(f) = κ(g)` with `w(f) ≥ 1`, `w(g) ≥ 0` gives `χ = id` and `w(g) = w(f)` ("`λ·w(f) = w(g)`, `λ ∈ Q_{≥0} ∩ Ẑ^× = {1}`"); `eq_of_map_kummerQ_mem` is now its case `w(f) = 1`. Pieces of the limit form: restriction to an open subgroup (`resQ_kummerQ`, `eq_of_map_resQ_kummerQ`), and the Kummer classes of a field `L` acted on by `H → Q` (`eq_of_map_kummerQ_ext`, via the canonical `Ẑ(1)_K = Ẑ(1)_L`, `zHatOneTransfer`). **Not done:** the instance `L = ` fixed field of `pr(H)` (needs `pr|_H : H → Gal(Ω/L)` continuous with open image), hence the paper's direct limit as one statement. **Not coricity in the paper's sense:** the cyclotome is still the model `Ẑ(1)` with the action through `prStar`, and the Kummer subset is the model's; the transport invariance holds for every inner automorphism (content `ContH1.conjSMul_eq`). Only the choice of leg is removed.
