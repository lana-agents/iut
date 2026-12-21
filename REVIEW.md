Independent review of lana-agents/iut PR #38 at 07884065461e010d20e3463c8447287e47ab81a9

Reviewer: independent agent (orchestra). Diff reviewed: `git diff origin/main...07884065` against main `8e4a2a0`.
Four files: `Iut.lean` (+1), `Iut/Multiradial/Main.lean` (new, 307 lines), `Plans/MR30Phase1.md` (new, 300 lines), `scripts/debts.txt`.
The authoritative status is the last commit message (0788406, "final status"). It matches the content.

## 0. Checks run

| Check | Result |
|---|---|
| CI on head `0788406` | **success** (run 50908695783): `✔ Built Iut.Multiradial.Main (53s)`, `Build completed successfully (12567 jobs)`, `lake build --wfail` |
| `sorry` / `admit` / `axiom` / `native_decide` / `opaque` in the diff | none |
| `scripts/shell_lint.sh --debts` (in a worktree of the head) | passes: "named debts checked against scripts/debts.txt" |
| `lake exe mk_all --check` on `Iut.lean` minus its header | **could not run**: lake has to clone `elliptic-curves`, and the sandbox proxy refuses that with HTTP 403. Checked by hand instead: the new line `import Iut.Multiradial.Main` sits between `…LogLink.Prop12Borel` and `…MonoTheta.ConstMult`. `grep '^import Iut.Multiradial' Iut.lean \| LC_ALL=C sort -c` passes, and Main.lean is the only new file. |
| `shell_lint.sh --ratchet` | could not run (same 403). `Pending` has no `Prop` field. `RawOutput.natural` is already in the allowlist (l.938). |
| `audit_trust.sh` (local) | fails on `Thm19/ConstStageKummer.lean:335` and `Thm19/StagePadic.lean:34` (token `constant`). Both files are already on main and this PR does not touch them, so the failure is not caused by #38. |

## 1. Main.lean: genuine objects, shells, honesty

**Genuine, with no input data except `D`:**
- the `Groupoid` on `DVdashStrip D` (new). Hom = `IsoClass`: `CatIsom` (equivalences up to natural iso) at V^non and `TMVdash.Iso` at V^arc. The group laws are proved, not assumed. `CatIsom.*`, `TMVdash.Iso.*` and `DVdashStrip.IsoClass.{refl,trans,symm}` are new; I found no duplicates (the analogous `FStrip.IsoClass.refl/trans` live in `RlfClass.lean`).
- `Input` = `Procession (DVdashStrip D) (lstar D + 1)`;
- `coricProc` = the constant procession of `DVdashStrip.ofThetaData D`;
- `etalePicture := Set.univ`. Taking the full poly-iso only makes the claim stronger, and it holds because the algorithm is functorial for every iso. Fine.
- `Ind2` with the genuine `IsmV` at V^non and `ℤ/2` at V^arc.

These objects satisfy (L2)/(L3) as far as the existing strip library does, with one exception: the archimedean caveat H5. At V^arc the `D_v` is the fixed torus `E_{Λ₀}`. The plan's object table says so, but **Main.lean calls these strips "genuine, computed from D" without the caveat** (required change 4a).

**No smuggled model objects, no Prop fields.**
- `Pending` (`raw : RawOutput (Input D) (Ind2 D)`, `run : raw.F.sections`) is data only. It is openly declared an (L2) violation that must become a `def` at WP-RAW.
- `Pending.thm311_i` holds for *every* `Pending`, including degenerate ones such as a constant `PUnit` functor. So it contains no IUT content. The docstring says exactly this ("formal … the content of (i) is the construction of `Pending.raw`"), so it is not a theorem disguised by its definitions.
- Suggestion (not required): the name `thm311_i` will be reused for the real statement. A name like `Pending.thm311i_formal` would avoid confusion in status reports.

**Proved pieces of (ii):**
- `thm311_ii_a_upperSemi_non` is the existing `LogLink.logIterSet_subset_logShell` instantiated at `FStrip.ofThetaData D`, i.e. a renamed restatement.
  - Mathematically it is the field-level ingredient Prop 3.5 (ii)(a): sets in `\bar{ℚ}_p`, iterated `log` of units staying in `ι(𝓘_{K_v})`.
  - In the current code the log-link does **not** depend on the strip (`logIterLink P n := FStrip.Iso.refl _`, `Prop12.lean:392`). The plan's table admits this (WP-L), but the Main.lean docstrings ("along the vertical line of genuine log-links", "Theorem 3.11 (ii)(a), (Ind3)") do not.
  - The (Ind3) clause of 3.11 (ii)(a) is about the *output region* through Kummer isos, which do not exist yet. The docstring should say what this theorem is and is not (required change 4b).
- `kummer_isoClassToD_bijective` wraps the existing `FStrip.isoClassToD_bijective` with the bundled hypothesis `Phase1StripHyp`. That is fine.
  - `Phase1StripHyp` is a `def … : Prop` conjunction of existing named debts. It is not a structure, and it has its own debts.txt line (7). The +3 on DeltaCharacteristic, PivCountable, PivGalSurj and PivRatPoint matches the bundle definition and docstrings.
  - Minor (not required): the docstring cites "[AbsAnab] Lemma 1.3.8" for `DeltaCharacteristic` at all v ∈ V^non. At V^bad, `Π_v` is tempered, so this is the tempered analogue. The existing debts.txt line has the same imprecision.
- Minor (not required): `IsmAll` duplicates `Spec.IsmFamily` without the `ULift`. It is acceptable if universe levels forced it.

**Overall answer to (1):** Main.lean does **not** yet state the real 3.11. It states (i) formally over a placeholder output, and two (ii) ingredients. The docstrings are honest about this, apart from the two gaps above. Nothing model-level is hidden in a Prop field.

## 2. The big-theorem assumptions (plan §3.1)

Most rows are genuinely pre-IUT published results with existing debts.txt lines:
- hDGC/hDGCp [LocAn] Thm A; hEl [AbsTopI] 1.7; hAbs; DeltaCharacteristic(Et) [AbsAnab] 1.3.8;
- IsQCyclotomic (Weil); PivCountable/GalFibreSurj/TempRecon (tempered Galois theory, [SemiAnbd] 3.2); FISlim;
- PreservesBase/PreservesFrobeniusStructure (FrdI Thm 3.4); hKummer ([EtTh] 5.2 (iii)); CanLift27ArithNonCM;
- FieldLiftEtAlg ([AbsTopIII] 1.9 (e) local).

The new names (rows 12–17) are correctly marked "to be introduced with a debts.txt line by the first consumer". The IUT-specific claims are correctly kept out (§3.2: Cor53iv, PFixedLift/TauLift, hEvalKummer, IsThetaRootModel).

**But several rows are not published theorems about genuine objects:**
- `CuspDecompFix` (row 10) is a modelling input, not an [EtTh] result. `Frobenioid/Tempered/EllTate.lean:419–425` reads "Explicit hypothesis (T7c debt 'CuspSet = geometric cusps')", with "TODO(MR18): prove `CuspDecompFix` for the genuine action".
- `ActCompat` (row 10) is a modelling input too. `EllB.lean:70–72` reads "explicit input", for an *arbitrary* group `G` acting on an arbitrary field `R`. Both must move to §3.2 (to be proved), or get an exact citation on genuine objects.
- `PivRatPoint` (row 7) is `Nonempty (RatPoint (DGv D v))`: existence of a place over a K_v-rational point. That is elementary (`E_v(K_v)` is infinite), not André/[SemiAnbd]. It should be listed as "to be proved", not as a big theorem.
- `LevelsDominated` (row 8; debts.txt: "C1: Π^tp_Y ≤ Π^tp_{Y'_N}") is a structural fact about the coverings. It needs an exact citation, or a reclassification.
- `hS : BelyiCuspSpec` (row 4) is **not** an assumption: curves-jacobian `belyiCusp_spec` proves it from `hDGC` (row 1). That is why it has no debts.txt line. The row should say "derived from #1".
- `hj` (cited in WP-H1) is a condition on `D` (j not exceptional), not a theorem. It has no debts.txt line, which is correct, but the plan should not list it among the big theorems.
- **ROADMAP §8.3** proposes a *short, fixed* list (RelIsomDGC, possibly WeilRH and GrothendieckExistence), with "an exact citation and a statement reviewed against the source text". The plan's 18 rows, several still marked (verify), expand that list considerably. Christian's directive of 2026-12-21 arguably allows the expansion. The plan should still say explicitly that it deviates from §8.3 and needs sign-off, and that (verify) rows do not yet meet the §8.3 rule.

## 3. Work packages (plan §4)

**Concrete and correctly ordered.** Each package names its inputs (files and decls), its output and the shells it removes. I checked the edges against the object table and found no ordering error: A3←A1,A2; H2←H1,S; B1←B0; C←H1; L←H2; B2←B1,H2; T←B2,C; RAW←A3,B2,C; Λ←H2,L,T; K←Λ,RAW; ii←K; iii←K,B1; 30←ii,iii.

**Coverage.** Coverage is adequate for (i)–(iii). Two things have no owning package:
- the comparison "procession of the HT's D⊢-strips ≅ `coricProc`" (it fits naturally in WP-H2 or WP-Λ);
- the (verify) question whether `Input` must include `n,∘D^⊚` for (i)(c). If it must, this changes Main.lean's `Input` and should be settled before WP-RAW, ideally in WP-C.

**Realism.**
- STATUS.md estimates MR23–MR30 at about 70–130k lines. The plan's roughly 25 agent slots at about 1.5k lines come to about 40k. Even with more classical input assumed under Phase I, this is optimistic by a factor of 2–3.
- WP-B2 (IUT II §2–4), WP-H2 (which includes *proving* Cor 5.3 (iv) at V^bad), WP-iii (Thm 2.2) and WP-B0 are each multi-session. PR #40 shows that the genuine environment alone carries a new debt, `TempThetaAutLift`.
- The plan flags B2 and iii as "may need splitting". It should flag H2 and B0 the same way.
- Internal inconsistency: §0 item 4 says "about 8 packages, 4 can start immediately", while §4 and the commit message say a critical path of 9 sequential packages and 5 starting now (required change 2).

**Packages that can start immediately in parallel:**
- **WP-A1** (V^non log-shells of a D⊢-strip)
- **WP-A2** (archimedean log-shells from `TM^⊢`)
- **WP-H1** (object-level D-Hodge theater)
- **WP-S** (introduce `AbsTopIIICor110h := FieldLiftEtAlg`, re-wire PFixedLift/TauLift/ResInputs)
- **WP-B0**, but it must *continue PR #40* (MR15 Layer B: `EtaleTheta/Env/Genuine.lean`, `monoThetaEnvTemp`), not start fresh. The plan does not mention #40 (required change 3).
- Probably also **WP-C**: `DCircCat D` and `recFunctionField` already exist, and the dependency on H1 looks avoidable for the M_MOD/M_mod functors themselves.

**FieldLift recommendation (§5).** Freezing at `FieldLiftEtAlg` and assuming it as the local [AbsTopIII] Thm 1.9 (e) is consistent with the earlier reviews (#31, #32, #34: content moved, not shrunk). Christian should make this decision explicitly, because it reverses the MR9 direction of waves 5–10.

## 4. Expected conflicts with the other open PRs
- `scripts/debts.txt`:
  - #37 also changes the `DeltaCharacteristic` max (from 39 to 40 at its base; main has 37, and #38 sets 40). After both merge, recount with `shell_lint.sh --debts`.
  - #35, #37, #39 and #40 all append blocks at the end of the file. Those conflicts are trivial: keep all blocks.
- `Iut.lean`: #35, #37 and #40 add imports at other positions, so only nearby-line merges are needed. Re-check the sorted order after merging.
- No conflict on ROADMAP or Plans (#38 touches neither ROADMAP.md nor MR9Plan.md).
- Content interactions:
  - #39 redefines `IsThetaRootModel`, which makes plan §3.2's row ("weakened def, MR1 left-over") stale.
  - #40 overlaps WP-B0.
  - #35 (LocalConstKummer) is mentioned in §5 as "can still land".

## 5. Required changes (all documentation; no Lean proof changes)
See the numbered list at the end.

## Summary for the manager (usable as final PR description)

> **MR30 Phase I: top-down plan and compiling skeleton for IUT III, Thm 3.11**
>
> - `Plans/MR30Phase1.md`, a top-down plan for the real Thm 3.11:
>   - the intended Lean statement of (i)–(iii) over objects computed from `D`;
>   - a table of every object in the statement (exists / cheapest honest construction);
>   - the Phase I classical assumptions (published, non-IUT results with debts.txt names), kept separate from the IUT-specific claims, which must be proved;
>   - 19 work packages in dependency order. WP-A1, A2, H1, S and B0 can start now in parallel; B0 continues PR #40;
>   - a recommendation to freeze the FieldLift/MR9 chain at `FieldLiftEtAlg` and assume it as the local [AbsTopIII] Thm 1.9 (e) / Cor 1.10 (h).
>
>   The expanded assumption list departs from ROADMAP §8.3 and needs Christian's sign-off.
> - `Iut/Multiradial/Main.lean` (new, imported from `Iut.lean`):
>   - genuine objects from `D` alone: the groupoid of D⊢-prime-strips (new `Groupoid` instance, with the group laws of `CatIsom`/`TMVdash.Iso` proved), the input groupoid of processions, `Prc(n,∘D⊢_T)`, the étale-picture poly-isos, and the (Ind2)-group with the genuine `Ism(G_v)`. Caveat H5: at V^arc, `D_v` is the fixed torus `E_{Λ₀}`.
>   - **Not constructed:** the raw output and the algorithm, collected in the data-only structure `Pending` (an explicit (L2) violation, to be replaced at WP-RAW).
>   - `Pending.thm311_i`: Thm 3.11 (i) for every `Pending`. It is formal: all the content is in the missing construction.
>   - Proved ingredients of (ii):
>     - `thm311_ii_a_upperSemi_non`: the field-level upper semi-compatibility of iterated log at one place (Prop 3.5 (ii)(a)). The log-links do not yet depend on the strip.
>     - `kummer_isoClassToD_bijective`: IUT I Cor 5.3 (ii) on genuine strips, conditional on the new debt alias `Phase1StripHyp` (DeltaCharacteristic + PivCountable/PivGalSurj/PivRatPoint).
>   - Thm 3.11 (ii) in full and (iii) are **not stated yet**. They need the lattice, the Kummer isos and the Θ×μ_LGP-links (WP-Λ, WP-K, WP-T).
> - `scripts/debts.txt`: new line `Phase1StripHyp` (7). DeltaCharacteristic, PivCountable, PivGalSurj and PivRatPoint each +3 (pass-through).
> - No sorry/axiom. CI green on the head (`lake build --wfail`). `shell_lint.sh --debts` passes.
> - Expected conflicts: debts.txt with #35, #37, #39 and #40 (recount `DeltaCharacteristic` with #37); Iut.lean import lines with #35, #37 and #40.

## Verdict

The Lean side is sound: no shells beyond the declared `Pending`, honest about being formal, CI green, debts tracked. The plan is useful and mostly well ordered. The changes are needed because, in the plan that future agents will follow, several modelling hypotheses are classified as "published big theorems". That would license agents to assume them under Phase I. A few honesty gaps in docstrings and the plan also need fixing.

Required changes:
1. Plan §3.1: move `CuspDecompFix` and `ActCompat` (explicit modelling inputs, `EllTate.lean:419–425` and `EllB.lean:70–72`) to §3.2 "must be proved", or give an exact published statement about genuine objects.
   - Mark `PivRatPoint` as elementary / to be proved, not as tempered Galois theory.
   - Give `LevelsDominated` an exact citation or reclassify it.
   - Row 4: `hS` is derived from `hDGC` (cj `belyiCusp_spec`), not an assumption.
   - Do not list `hj` (a condition on `D`) among the theorems.
   - State explicitly that the 18-row list departs from ROADMAP §8.3 ("short, fixed list", exact citation reviewed against the text), that rows marked (verify) do not yet meet that rule, and that the list needs Christian's sign-off.
2. Plan §0 item 4 contradicts §4 and the commit message: "about 8 packages, 4 start immediately" versus a 9-package critical path with 5 starting now. Make them consistent. Flag WP-H2 and WP-B0 as possibly needing splitting, as is already done for B2 and iii.
3. Plan WP-B0: refer to PR #40 (MR15 Layer B: `EtaleTheta/Env/Genuine.lean`, `monoThetaEnvTemp`, debt `TempThetaAutLift`) and build on it, so two agents do not do the same work. Note in §3.2 that #39 changes `IsThetaRootModel`.
4. Main.lean docstrings:
   - (a) In the module doc and the `DVdashStrip.groupoid` / `Input` docstrings, add the caveat H5: at V^arc, `D_v` is the fixed torus `E_{Λ₀}`, not the orbispace of `E_v`.
   - (b) `thm311_ii_a_upperSemi_non` and the module doc: say that this is `LogLink.logIterSet_subset_logShell` at the tautological strip, a field-level statement in `\bar{ℚ}_p` (the Prop 3.5 (ii)(a) ingredient). Say that the log-links do not yet depend on the strip (`logIterLink := FStrip.Iso.refl`, WP-L), and that the (Ind3) clause of Thm 3.11 (ii)(a), which concerns the output region through Kummer isos, is not yet stated.
VERDICT: CHANGES NEEDED
