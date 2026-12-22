# Delta review of lana-agents/iut PR #42 (WP-S Phase I FieldLift switch), 68c97d3 -> bd36bb2

Delta checked: `git diff 68c97d3 bd36bb2866111093a1c253e17b72344e0af1ca37` (merge commit bd36bb2, parents 68c97d3 and cf8dc5c = main after #38).

## Findings
- **Merge is faithful.** The delta of all `*.lean` files equals main's own change `82f5ee4..cf8dc5c` (identical modulo hunk offsets/index lines): Main.lean, LocalAbsGCConst, LocalNFDescent, ConstKummerConj, DecompIsoAutGen, plus 5 `Iut.lean` imports. `Phase1Switch.lean` is byte-identical to 68c97d3 (no Lean declaration of either side changed or lost). `Plans/MR9Plan.md` is exactly main's change.
- **Both sides kept** in `Iut.lean` (main's imports and `Phase1Switch`), `ROADMAP.md` (main's wave-10 bullets and the WP-S bullet), `debts.txt` (main's lines/comments and the PR's `AbsTopIIICor110h` line). No conflict markers.
- **Debts recounted.** `scripts/shell_lint.sh --debts` passes at bd36bb2 ("named debts checked against scripts/debts.txt"). Counts are the merged ones (DeltaCharacteristic 45, PivCountable 54, hDGCp 60, FieldLiftEtAlg 22, PivGalSurj 17, PivRatPoint 18, DeltaCharacteristicEt 38, LocalConstKummer 21, ...), with a dated comment on how they were obtained.
- **Required plan change done.** `Plans/MR30Phase1.md` now documents that `TauLift` at `V^bad` is NOT a consequence of `AbsTopIIICor110h` (IUT I Ex 3.2 (vi)(f), IUT-internal; to be proved in WP-B1/WP-H2): status paragraph, §3.2 table row, WP-S entry and §5 consumers chain. The ROADMAP WP-S bullet states the same.
- **Checks.** `scripts/check_root_imports.sh` passes. CI on bd36bb2: `changes`, `build`, `import-order` success (cache jobs skipped as usual).
- **Mergeability.** Upstream main has since advanced to 8e1ce40 (#40, MR15 Layer B: touches `Iut.lean`, `ROADMAP.md`, FISlim line of `debts.txt`). `git merge-tree` of bd36bb2 with it is conflict-free (disjoint hunks; Phase1Switch does not use FISlim), so no further action is needed beyond the normal merge; if the manager merges via a fresh merge commit, rerun `shell_lint.sh --debts` once.
- Minor: the PR body is unchanged from before and does not mention the merge/recount; the manager may use the summary below.

## Summary for the manager
WP-S of `Plans/MR30Phase1.md`: the Phase I switch for the MR9 `FieldLift` chain, new file `Iut/Multiradial/PrimeStrip/Phase1Switch.lean`.

- **Phase I assumption** `AbsTopIIICor110h D v := FieldLiftEtAlg D v` ([AbsTopIII] Thm 1.9 (e) / Cor 1.10 (h)), with its own `debts.txt` line.
- **Derived from it:** `FieldLiftEt`, `FieldLiftNF`, `FieldLift`, `PFixedLift` at every `v` (with `TempAutExtends` at `V^bad`), and `TauLift` at `v ∉ V^bad`.
- **New proof:** `deltaCharacteristic_of_deltaCharacteristicEt` (via the generic `map_ker_comp_eq`, along `TempAutExtends` at `V^bad`).
- **`resInputs_phase1(_all)`:** `ResInputs` (hence `vdashRes`, `FStrip.vdashClass`, `FStrip.rlfClass`, `ThetaHT.isoToD_bijective`) from `AbsTopIIICor110h`, `DeltaCharacteristicEt` and, at `V^bad`, `TempAutExtends`, `PivCountable`, `PivGalSurj`, `PivRatPoint`, `TauLift`.
- **Deviation:** `TauLift` at `V^bad` is not a consequence of `AbsTopIIICor110h` (IUT I Ex 3.2 (vi)(f), IUT-internal) and stays an input; this is now documented in `Plans/MR30Phase1.md` (status, §3.2, WP-S, §5) and the ROADMAP.
- **Merge with main** (after #38 and wave 10): clean resolution, no Lean declaration changed; debts recounted (`shell_lint.sh --debts` passes), `check_root_imports.sh` passes, CI green on bd36bb2. Conflict-free against current main (8e1ce40, #40).
- No debt discharged.

VERDICT: APPROVE bd36bb2866111093a1c253e17b72344e0af1ca37
