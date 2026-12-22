# Delta review of iut PR #38 at 9ccf9b0 (round 2)

Round 1 (`reviews/iut-pr38`, at 0788406) said CHANGES NEEDED, documentation only. The fixer pushed 4715ab3 (the fixes) and 9ccf9b0 (merge of main).

## Checks

| Required change | Result |
|---|---|
| 1. Reclassify `CuspDecompFix`, `ActCompat` | Done. Removed from row 10 of §3.1. §3.2 now has rows for both, with the file and line (`EllTate.lean:419–425`, `EllB.lean:70–72`) and "prove (MR18) / exact published statement". |
| 1. `PivRatPoint` | Done. Removed from row 7, new §3.2 row "elementary, prove". It is still a conjunct of `Phase1StripHyp` until proved. The note in `Main.lean` says so. |
| 1. `LevelsDominated` | Done. Removed from row 8, §3.2 row "no exact citation: prove, or give a citation and move it to §3.1". |
| 1. `hS` | Done. Row 4 is struck through: derived from `hDGC` (`belyiCusp_spec`), not an assumption. WP-H1 hypotheses updated to `hEl`, `hDGC` (#1–#3, #11). |
| 1. `hj` | Done. §3.2 row: a condition on `D`, not a Phase I assumption. |
| 1. Departure from ROADMAP §8.3, sign-off, (verify) marks | Done. A paragraph at the start of §3 says the list departs from §8.3 and needs Christian's sign-off. It says that (verify) rows do not yet meet the rule. The marks are on rows 3, 7, 8, 13, 14, 16 and 17, matching the stated list. It also repeats the sign-off in §0 item 2 and the goal paragraph. |
| 2. §0 vs §4 | Done. §0 item 4 now says 9 sequential packages and 5 immediate starts, with (i) stated after 5 sequential packages (A1/H1/B0 → H2/B1 → B2 → T → RAW) and (ii)/(iii) after 7 (+Λ, K). This matches §4 and the path A1/H1/B0 → H2/B1 → B2 → T → RAW → Λ → K → ii/iii → 30. |
| 2. Splitting flags | Done. WP-H2 and WP-B0 now say "May need splitting", as B2 and iii already did. |
| 3. WP-B0 on PR #40 | Done. WP-B0 is "continues PR #40", with `EtaleTheta/Env/Genuine.lean`, `monoThetaEnv(Temp)`, debt `TempThetaAutLift`, and the "true by construction, class `x` is an input" caveat. The object-table row says the same. |
| 3. #39 `IsThetaRootModel` | Done. §3.2 row notes that #39 changes it and that the row must be updated when #39 lands. |
| 4a. H5 caveat | Done in the module doc, in the `DVdashStrip.groupoid` docstring and in the `Input` docstring. |
| 4b. `thm311_ii_a_upperSemi_non` | Done. The docstring and module doc say it is `logIterSet_subset_logShell` at the tautological strip, a field-level ingredient of Prop 3.5 (ii)(a), in `\bar{ℚ}_p`. They also say that `logIterLink := FStrip.Iso.refl` (WP-L) and that the (Ind3) clause of Thm 3.11 (ii)(a) is not stated yet (WP-K). |
| Coverage gaps | Done. The `coricProc` ≅ HT-procession comparison is owned by WP-H2 (§2 and the WP-H2 text). The question whether `Input` must include `n,∘D^⊚` is owned by WP-C, to be settled before WP-RAW. WP-C may start now. |
| Realism note | Done. In §0 item 4: about 25 × 1.5k ≈ 40k lines against 70–130k estimated for MR23–MR30, so probably optimistic by a factor 2–3. B0, H2, B2 and iii are called multi-session. The count paragraph in §4 points to it. |

Two extras were added: a status note that A1, A2, H1 and S have been started, and a revision date.

## Lean unchanged

- `git diff 4715ab3~1 4715ab3` touches only `Main.lean` and `Plans/MR30Phase1.md`.
- In `Main.lean`, every changed line is docstring or module-doc text. No `def`, `theorem`, `instance` or proof line changed.
- Against main, the PR is `Iut.lean` (+1 import), `Main.lean` (new), the plan (new) and `debts.txt`.

## Merge with main

- `origin/main` is still 3cc0f46, so the merge adds nothing else.
- `debts.txt`: `DeltaCharacteristic` 43 (40 on main + 3), `PivCountable` 48 (45 + 3), `PivGalSurj` 11 (8 + 3), `PivRatPoint` 12 (9 + 3), plus the new `Phase1StripHyp 7` block. This is consistent with the +3 pass-through counts in the added comment.
- `bash scripts/shell_lint.sh --debts` passes: "named debts checked against scripts/debts.txt".
- `bash scripts/check_root_imports.sh` passes: "No update necessary".

## CI on 9ccf9b0

`build`, `changes` and `import-order` are completed/success. `lake-cache-*` are skipped, as expected for a PR. I did not compile locally, because the Lean files have only docstring changes and CI is authoritative. The combined commit status reads "pending" because no status contexts are reported. The check-runs are what count.

## Minor remarks (not blocking)

- Plan §3.1 row 7 still lists `GalFibreSurj` and `PivGalSurj` as assumptions. That is right, but the (verify) mark means the André/[SemiAnbd] numbers are unchecked. This is covered by the sign-off note.
- `Phase1StripHyp` still bundles `PivRatPoint`, which §3.2 says should be proved. This is acknowledged in the plan and in the `Main.lean` doc.

## Summary for the manager

> **MR30 Phase I: top-down plan and compiling skeleton for IUT III, Thm 3.11**
>
> - `Plans/MR30Phase1.md`: a top-down plan for the real Thm 3.11.
>   - It has the intended Lean statement of (i)–(iii) over objects computed from `D`, and a table of every object in the statement.
>   - It lists the Phase I classical assumptions (§3.1, with debts.txt names), kept separate from the IUT-specific claims that must be proved (§3.2).
>   - It has 19 work packages in dependency order. WP-A1, A2, H1, S and B0 start now; B0 continues PR #40.
>   - It recommends freezing the FieldLift/MR9 chain at `FieldLiftEtAlg`.
> - **Needs sign-off from Christian:** the §3.1 list departs from ROADMAP §8.3, and rows marked (verify) are not yet checked against the source text.
> - Modelling inputs and elementary facts are *not* assumptions (§3.2): `CuspDecompFix`, `ActCompat`, `PivRatPoint`, `LevelsDominated`, `hj`. `hS` is derived from `hDGC`.
> - The plan warns that the estimate is probably optimistic by a factor 2–3, and flags B0, H2, B2 and iii as possibly needing splitting.
> - `Iut/Multiradial/Main.lean` (new): the groupoid of D⊢-strips, `Input`, `coricProc`, `etalePicture`, `Ind2`, the data-only `Pending` (an explicit (L2) violation), the formal `thm311_i`, the field-level piece of Prop 3.5 (ii)(a) (not the (Ind3) clause), and Cor 5.3 (ii) conditional on `Phase1StripHyp`. Caveat H5 is stated.
> - `scripts/debts.txt`: new `Phase1StripHyp` (7); `DeltaCharacteristic` 43, `PivCountable` 48, `PivGalSurj` 11, `PivRatPoint` 12.
> - No sorry/axiom. CI green on 9ccf9b0; debts lint and import-order check pass.

All required changes are implemented correctly. No Lean statements changed, the merge is correct, and CI is green.

VERDICT: APPROVE 9ccf9b0ecd5bbadf7d3c83bfd74fe0db3acd534a
