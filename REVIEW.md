Independent review of lana-agents/iut PR #43 at fc390b15915749669c8983085275d8c629070294

## Scope

`git diff origin/main...FETCH_HEAD` is large (99 files). Almost all of it comes from main. The branch carries PR #38's pre-squash commits and merges #36, #37 and #41 from main. The PR's own content is:

- 5 new files `Iut/Multiradial/LogShell/{Frame,NonArch,Ism,Kummer,IsmCompare}.lean` (1485 lines);
- 5 import lines in `Iut.lean`;
- a 6-line status entry for WP-A1 in `Plans/MR30Phase1.md`.

I checked this by listing every non-merge commit in `0788406..fc390b15`: no PR commit touches `scripts/debts.txt` or `Main.lean`. After a trial merge with current main, `git diff origin/main` is exactly those 6 files.

**Merge state: GitHub reports the PR as CONFLICTING with main.** Main squash-merged #38 (cf8dc5c) and #35. The conflicts are in `Iut.lean`, `Iut/Multiradial/Main.lean`, `Plans/MR30Phase1.md` and `scripts/debts.txt`. I resolved them locally:

- `Main.lean` and `debts.txt`: took main's versions. The PR does not change these files relative to #38, and main's `Main.lean` differs from #38's only in docstrings.
- `Iut.lean`: union of both sides.
- `Plans/MR30Phase1.md`: main's version, plus the PR's status lines.

On that merge, `scripts/shell_lint.sh --debts` passes ("named debts checked") and `scripts/check_root_imports.sh` passes ("No update necessary").

## 1. Shells and trust escapes: none found

- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe` in the 5 files.
- No structure has a `Prop` field carrying a theorem. `AutAction` has only the functoriality laws `act_refl` and `act_trans` of the data it bundles.
- No theorem in the files takes an IUT claim or a classical result as a hypothesis. The hypotheses `hr`, `hb`, `hc` and `hA` of the generic `Shell` lemmas are discharged at `G_v` by proved lemmas:
  - `orbitEquivRecon_of_profinite` ([Mzk2] Prop 3.2, proved in `Theater/OuterHom.lean`);
  - `conj_of_isoFunctor_iso`, `hasONSBasis_of_profinite` and `Theater.isONSComplete_of_compact`;
  - `logShellAct_innerTrivial` and `logShellAct'_innerTrivial` (proved here).

  So `tautEquiv`, `tautEquiv'` and `IsmOn` are unconditional.
- No debts are added and no debt counts change. Plan row #16 `AbsTopIIIProp58` is not introduced.
- The constructions are genuine. `Shell A X` is the contracted product of the identifications `X ≌ B(G)⁰` with `S` over `Aut(G)`, and it involves no choice. `LogShellV X` is this contracted product for `𝓘(G_v) = monoLogShell (Gv D v)`, so it is computed from the constituent category `X.C`. It does not ignore its argument.
  - `logShellFunctor D` is a real functor on the groupoid `DVdashStrip D` of Main.lean, with `map` given by `Shell.map` along the `CatIsom` classes.
  - `OxMuG`, `latticeG`, `IsmG` and `monoShell'` are built from the topological group alone.
  - The Kummer statements `range_kummerTaut`, `range_kummerTaut'`, `image_monoShell'`, `mem_IsmG_iff_Ism` and `mem_Ism_iff_IsmR` are real comparisons with the field side, proved via `unitsBarEquiv`, local class field theory and the Galois correspondence.
- Nothing is true merely by definition and presented as a theorem. The `rfl` lemmas (`*_apply`, `*_obj`, `mem_*`) are labelled as unfoldings.

## 2. The statements are faithful

- **Plan §4, WP-A1:** asks for "the functor `DVdashStrip D ⥤ Type`, `∏_v I(G_v)`, with its `Ism`-action; route via `OrbitEquivRecon`; Kummer identification with `ι(𝓘_{K_v})` at the tautological strip". The PR delivers:
  - `logShellFunctor` and `logShellFunctor'`;
  - `IsmOn`, `IsmStrip P` acting on `(logShellFunctor' D).obj P`, natural via `IsmOn.permCongr_mem`;
  - `kummerTaut`, `kummerTaut'` with injectivity and range `ι(𝓘_{K_v})`.
- **`IsmG` versus IUT II Ex 1.8 (iv):** `IsmG` matches the text (G-equivariant automorphisms of `O^{×μ}(G)` preserving the lattices of all open subgroups) except for the continuity condition. That is stated openly in the docstrings, and it matches the existing `PrimeStrip.Ism`.
- **`monoShell'` versus [AbsTopIII] Def 5.4 (iii):** `monoShell' = (p*)⁻¹ ⊗ (lattice of G)` matches.
- **Design point:** a fixed group `IsmV D v` cannot act naturally on all strips, because it does not commute with `Aut(G_v)`. Using the frame-local subgroup `IsmOn` instead is mathematically right. It is stated openly, and choosing the fixed (Ind2) group is deferred to WP-A3/RAW.
- **Declared remainders:**
  - the composite `IsmG G_v ≅ IsmV D v` as a single theorem. Both steps are proved: `mem_IsmG_iff_Ism` at generic `k`, `Ω`, and `mem_Ism_iff_IsmR`.
  - `LogShellV ≅ LogShellV'`.
  - `V^arc`, which belongs to WP-A2.

  These are honest gaps. None is hidden behind a hypothesis.

## 3. Build

- CI on the head fc390b1, run 50965398195: build, import-order and changes all succeeded. The lake-cache jobs were skipped, as expected for a PR. The build log shows `✔ Built Iut.Multiradial.LogShell.{Frame,NonArch,Ism,Kummer,IsmCompare}` and "Build completed successfully".
- Local build of the LogShell modules on the merge with current main: see the last section.

## 4. PR description

- **The PR body is stale.** It lists only Frame and NonArch, and says the diff contains #38's commits "until #38 merges" (it has merged).
- **The last commit message is accurate** about what is proved and what remains. Its debts remark ("DeltaCharacteristic recounted to 43") becomes moot after merging main, whose debts.txt already has that count.

## 5. Conventions and docstrings

- No duplicated declarations: new names are in `Iut.Multiradial.LogShell`. `unitsMap_mem_fld` and `exists_unitsMap_eq` are added to `Iut.Reconstruction` and are not defined elsewhere (checked with grep). The import order is OK.
- **Stale "Not done here" docstrings.** They understate what is done (nothing is overstated), but L3 asks for honest docstrings:
  - `Ism.lean` module doc: says the comparisons of `IsmG G_v` with the field-side `IsmV` and of `monoShell'` with `ι(𝓘_{K_v})` are "not done". Both are done in `Kummer.lean` (`mem_IsmG_iff_Ism`, `image_monoShell'`, `range_kummerTaut'`) and `IsmCompare.lean` (`mem_Ism_iff_IsmR`).
  - `Kummer.lean` module doc: says the comparison of `Reconstruction.Ism p Q̄_p L_v` with `PrimeStrip.IsmV D v` "is not stated". It is `mem_Ism_iff_IsmR` in `IsmCompare.lean`. Only the composite single theorem is missing.
  - `NonArch.lean` module doc: "It is identified with `IsmV` at the tautological strip in `LogShell/Kummer.lean`" should name `Kummer.lean` + `IsmCompare.lean`, and say it is done in two steps rather than as one theorem.

## Local build (trial merge with current main cf8dc5c)

`fetch-lake-cache.sh`, then `LEAN_NUM_THREADS=2 lake build` of the LogShell modules. `Frame`, `NonArch` and `Ism` built with no errors. `Kummer` and `IsmCompare` did not finish before my 50-minute timeout: the pod's load average was about 48, and no error was reported. Since the PR, main has changed only docstrings in the files these modules depend on, and CI on the head built all 5 modules. So I expect the merge to build, but CI must confirm it on the updated head.

## Summary for the manager (usable as the final PR description)

> **MR30 WP-A1: mono-analytic log-shells of D⊢-strips at V^non**
>
> Work package WP-A1 of `Plans/MR30Phase1.md`. New files: `Iut/Multiradial/LogShell/{Frame,NonArch,Ism,Kummer,IsmCompare}.lean` (about 1.5k lines). No sorry, axiom or native_decide. No new hypotheses or debts. Plan row #16 `AbsTopIIIProp58` is not needed.
>
> - `Frame.lean`: for a datum `S` with a functorial `Aut(G)`-action, the contracted product `Shell A X = {(e : X ≌ B(G)⁰, x ∈ S)}/Aut(G)`. It makes no choice.
>   - It is functorial in classes of equivalences (IUT I §0).
>   - On the model it is a bijection, from `OrbitEquivRecon` ([Mzk2] Prop 3.2, proved for profinite G), the rigidity `conj_of_isoFunctor_iso`, and an inner-trivial action.
>   - Frame-local permutation subgroups (`localSubgroup`) do not depend on the frame and are natural.
> - `NonArch.lean`: `logShellFunctor D : DVdashStrip D ⥤ Type`, `P ↦ ∏_{v∈V^non} 𝓘(P_v)`, with `𝓘(G_v) = monoLogShell`.
>   - At the tautological strip it is in bijection with `𝓘(G_v)` (`tautEquiv`), and the Kummer map `kummerTaut` is injective with range `ι(𝓘_{K_v})`.
>   - `logVolV v` is the normalised Haar log-volume of `𝓘_{K_v}`.
> - `Ism.lean`: built from `G` alone:
>   - `O^{×μ}(G) = unitsBar G / torsion`;
>   - the lattices `latticeG`;
>   - `IsmG G`: G-equivariant, lattice-preserving automorphisms; continuity is not imposed;
>   - the log-shell `monoShell' G = (p*)⁻¹ ⊗ O^×(G) ⊆ ℚ ⊗ O^{×μ}(G)`, with actions of `Aut(G)` and `IsmG`;
>   - `logShellFunctor' D`;
>   - `IsmOn X`, the Ism-indeterminacy of a constituent: natural in isomorphisms of D⊢-strips, and equal to `IsmG G_v` read through any identification. `IsmStrip P` acts on `(logShellFunctor' D).obj P`.
> - `Kummer.lean`: by local class field theory, `O^{×μ}(G_k) ≅ O^{×μ}_Ω`, and lattices correspond to fixed units. It proves:
>   - `image_monoShell'`: `𝓘(G_k)` maps onto `(p*)⁻¹ ⊗ O^×_k`;
>   - `mem_IsmG_iff_Ism`: `IsmG G_k` corresponds to `Reconstruction.Ism p Ω k`;
>   - `kummerTaut'`: injective, with range `ι(𝓘_{K_v})`.
> - `IsmCompare.lean`: `PrimeStrip.Ism p K`, the local factor of Main.lean's Ind2, equals `Reconstruction.Ism p Q̄_p K` under `LogLink.oxMuEquiv` (`mem_Ism_iff_IsmR`).
>
> Design note: a fixed group `IsmV D v` cannot act naturally on the log-shells of all strips, because it does not commute with `Aut(G_v)`. The natural (Ind2) Ism-action is `IsmOn`, which is identified with `IsmV` at the tautological strip in two proved steps.
>
> Remaining in the package:
> - the composite `IsmG G_v ≅ IsmV D v` as a single theorem (it timed out in elaboration; both steps are proved);
> - `LogShellV ≅ LogShellV'`;
> - the choice of a fixed (Ind2) group, for WP-A3/RAW.
>
> `V^arc` is WP-A2.

## Note (not caused by this PR): `shell_lint.sh --ratchet` fails on main cf8dc5c

Running `.orchestra/validation.sh` on a clean checkout of main, `lake build --wfail` succeeds, but the ratchet fails. The allowlist entry `CurvesJacobian.Cusp.GeomModel.numberField` no longer exists, and two fields of the curves-jacobian dependency are not in the allowlist: `CurvesJacobian.Cusp.BelyiData.finDim` and `CurvesJacobian.Cusp.GeomModel.charZero`. This looks like a field rename in the pinned curves-jacobian. It needs a separate fix to `scripts/shell_lint_allowlist.txt` on main; it is not a change required of PR #43.

## Required changes

1. **Resolve the conflict with main.** The PR is CONFLICTING. Merge `origin/main`:
   - take main's `Iut/Multiradial/Main.lean` and `scripts/debts.txt` (the PR changes neither);
   - keep both sides' imports in `Iut.lean`;
   - take main's `Plans/MR30Phase1.md` plus the WP-A1 status lines.

   Then confirm CI is green on the new head. I did this merge locally, and `shell_lint.sh --debts` and `check_root_imports.sh` pass on it.
2. **Fix the stale module docstrings** (L3, honest docstrings):
   - `Ism.lean` "Not done here": the comparisons with the field side are done in `Kummer.lean` and `IsmCompare.lean`.
   - `Kummer.lean` "Not done here": the comparison with `PrimeStrip.IsmV` is `mem_Ism_iff_IsmR` in `IsmCompare.lean`. Only the composite single theorem is missing.
   - `NonArch.lean`: the identification with `IsmV` is in `Kummer.lean` + `IsmCompare.lean`, in two steps.
3. **Update the PR body**, which is stale (it lists only Frame/NonArch and refers to #38 as unmerged). The summary above can be used.

The mathematics and the Lean code are otherwise approvable: genuine constructions, no shells, faithful statements, CI green on fc390b1.

VERDICT: CHANGES NEEDED
