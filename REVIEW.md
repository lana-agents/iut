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

## Local build

In progress.

VERDICT: CHANGES NEEDED
