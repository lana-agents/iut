Independent review of lana-agents/iut PR #42 at 68c97d3068e54561cff9bada527d093662c1be1d

Reviewer: orchestra agent (claude opus), 2026-12-22. Diff reviewed: `git diff origin/main...68c97d3` (merge base 82f5ee4).
It touches 4 files: `Iut/Multiradial/PrimeStrip/Phase1Switch.lean` (new, 239 lines), `Iut.lean`, `ROADMAP.md` and `scripts/debts.txt`.

## 1. Shells and trust escapes: none found
- The diff adds no `sorry`, `admit`, `axiom` or `native_decide` (checked with grep; the lakefile has `warn.sorry = false`, so grep is the check).
- The new named assumption is `def AbsTopIIICor110h D v : Prop := FieldLiftEtAlg D v`. It is a renaming of the existing open input and has its own debts.txt line (18), so the `grep -w` ratchet still counts the alias.
- No structure fields. Every theorem hypothesis is a named debt that is already tracked: `AbsTopIIICor110h`, `DeltaCharacteristicEt` (itself a conclusion of `GkHomRankAt` + `DeltaHomRankEt`), and at V^bad `TempAutExtends`, `PivCountable`, `PivGalSurj`, `PivRatPoint` and `TauLift`. Nothing is smuggled in.
- Nothing that holds by definition is presented as a new result. The FieldLift/PFixedLift/TauLift theorems are honest re-wirings of existing reductions, and the docstrings say so ("they only re-wire existing ones").

## 2. Are the statements the right ones?
- **`AbsTopIIICor110h` is faithful to the cited result and no stronger.**
  - Statement: for every σ ∈ Aut(π₁(X̲_v)) (profinite étale group, topological automorphisms) there is a ring automorphism τ₀ of Q̄ = algebraic closure of Q in Q̄_p with τ₀(π(g)·x) = π(σg)·τ₀(x).
  - This is the functoriality of the mono-anabelian reconstruction of k̄_NF in [AbsTopIII] Thm 1.9, with Cor 1.10. That theorem applies to hyperbolic orbicurves of strictly Belyi type over an MLF. X̲_v = E_v ∖ {O}, with E defined over the number field F_mod, is of that type (Belyi).
  - Continuity is not part of the assumption: it is proved (`fieldLiftEt_iff_fieldLiftEtAlg`, wave 3b).
  - No IUT content: it is about the profinite π₁ of X̲_v only, with no Θ, q̲_v or tempered structure.
  - I could not check the sub-item labels "(e)" and "(h)" against the paper text, which is not in the sandbox. They match the citations already used on main for `FieldLiftEtAlg` / `FieldLift`.
- **`deltaCharacteristic_of_deltaCharacteristicEt` is correct.**
  - At v ∉ V^bad, Π_v = π₁(X̲_v) and ker(Π_v → G_v) = ker piConstX (`piToGX_eq_one_iff`).
  - At v ∈ V^bad, Π_v → G_v is `piToGX ∘ tempToEtale` (`piData_of_mem`, proved by `if_pos`). An automorphism of the tempered group extends along `tempToEtale` (`TempAutExtends`), so it preserves the preimage of the étale Δ. That is exactly the generic `map_ker_comp_eq`, whose proof I checked: both inclusions are handled, with `α.symm` used for ⊇.
- **The `ResInputs` theorems are genuine.**
  - `resInputs_of_absTopIIICor110h_good` (v ∉ V^bad) needs only `AbsTopIIICor110h` + `DeltaCharacteristicEt`; H3 comes from `piToGQuotient_of_not_mem_VBad`.
  - `resInputs_of_bad` assembles the 4-tuple from the inputs listed above.
  - `resInputs_phase1_all` has exactly the type `∀ v : Vnon D, ResInputs D v` that `FStrip.vdashClass`, `FStrip.rlfClass` and `ThetaHT.isoToD_bijective` consume.
  - No consumer is rewired yet (no edits to those files). That is consistent with the last commit message.
- **The deviation is mathematically right.**
  - At V^bad, `TauLift` requires ψ(q̲_v) ∈ μ_{2l}·q̲_v.
  - A field automorphism of Q̄_p obtained from Cor 1.10 has no reason to fix the orbit of q̲_v. That orbit is reconstructed via the étale theta function (IUT I Ex 3.2 (vi)(f) / [EtTh] Cor 2.8).
  - So `TauLift` at V^bad correctly stays an input and is flagged as IUT-internal (plan §3.2).

## 3. Build and checks
- CI on the head 68c97d3 is green: the `build` job (`✔ Built Iut.Multiradial.PrimeStrip.Phase1Switch (79s)`, `Build completed successfully (12568 jobs)`) and the `import-order` job.
- Locally on the head, `scripts/shell_lint.sh --debts` and `scripts/check_root_imports.sh` both pass.
- **The PR does not merge with current main (cf8dc5c): `mergeable: CONFLICTING`.**
  - The only conflict is `scripts/debts.txt`. `Iut.lean` and `ROADMAP.md` auto-merge.
  - The new Lean declarations do not clash with names on main: I checked every new name against main with `git grep -w`.
  - Main's new files (Main.lean, LocalAbsGCConst, LocalNFDescent, ConstKummerConj, DecompIsoAutGen) are not imported by Phase1Switch, so the Lean code should be unaffected.
  - I resolved the conflict locally (PR side for the count lines; the final block keeps main's `Phase1StripHyp` comment and line plus the PR's WP-S block). `shell_lint.sh --debts` on the merged tree then reports these maxima as needed:
    `DeltaCharacteristic 45`, `PivCountable 54`, `hDGCp 60`, `FieldLiftEtAlg 22`, `PivGalSurj 17`, `PivRatPoint 18`, `DeltaCharacteristicEt 38`.
    The other PR values are unchanged: PFixedLift 17, TauLift 26, FieldLift 24, FieldLiftNF 26, FieldLiftEt 10, TempAutExtends 24, GkHomRankAt 8, DeltaHomRankEt 8, AbsTopIIICor110h 18, Phase1StripHyp 7.

## 4. The PR description and the plan
- The last commit message accurately states what is proved and what remains.
- The PR body is slightly stale: it calls PR #38 unmerged and points to the commit message. The text below can replace it.
- **The deviation is not documented in the plan.** `Plans/MR30Phase1.md` is now on main (#38), and the PR could not edit it at the time. It still says:
  - §3.2, row `PFixedLift`, `TauLift`: "already *consequences* of `FieldLift…` … with #12 assumed they are theorems". This is false for `TauLift` at V^bad.
  - §4, WP-S: "Derive `ResInputs`, `vdashRes`, `PFixedLift` and `TauLift` from it plus #5, #7, #8".
  - §5, "Consumers": `FieldLift…` ⇒ `PFixedLift` ⇒ `TauLift` ⇒ `ResInputs`.
  - The status line near the top says WP-S has been "started".

## 5. Conventions and duplication
- Naming, docstrings, `noncomputable section` and the namespaces follow the surrounding files.
- `map_ker_eq_of_iff` is a one-line specialisation of `map_ker_comp_eq`. It is fine.
- Optional, not blocking: main's `Phase1StripHyp` (Main.lean) bundles `DeltaCharacteristic` at every v ∈ V^non. With this PR, that could become `DeltaCharacteristicEt` (+ `TempAutExtends` at V^bad) via `deltaCharacteristic_of_deltaCharacteristicEt`. This is a follow-up for WP-H2.
- Note for the manager, not a defect: Christian has not decided whether to freeze the chain at `FieldLiftEtAlg`. The PR is reversible, because it only adds a new file and a debts line.

## Summary for the manager (usable as the final PR description)

> Work package WP-S of `Plans/MR30Phase1.md`: the Phase I switch for the MR9 `FieldLift` chain.
>
> New file `Iut/Multiradial/PrimeStrip/Phase1Switch.lean`:
> - **Phase I assumption** `AbsTopIIICor110h D v := FieldLiftEtAlg D v`: [AbsTopIII] Thm 1.9 (e) + Cor 1.10 (h) at `v` (J. Math. Sci. Univ. Tokyo 22, 2015), a published, pre-IUT theorem. It says every automorphism of the profinite `π₁(X̲_v)` is compatible with a field automorphism of `\bar{ℚ} ⊆ \bar{ℚ}_p`. It has its own debts.txt line.
> - **Derived from it** (re-wiring existing reductions):
>   - `FieldLiftEt`, `FieldLiftNF`, `FieldLift` and `PFixedLift` at every `v ∈ V^non`, with `TempAutExtends` at `V^bad`;
>   - `TauLift` at `v ∉ V^bad`.
> - **New proof:** `deltaCharacteristic_of_deltaCharacteristicEt` gives `DeltaCharacteristic` at every `v` from `DeltaCharacteristicEt`. At `V^bad` it goes along `TempAutExtends`, using the generic `map_ker_comp_eq`.
> - **`ResInputs`:**
>   - At `v ∉ V^bad`, from `AbsTopIIICor110h` + `DeltaCharacteristicEt` only (`resInputs_of_absTopIIICor110h_good`, `vdashResPhase1`, with `isRes` and functoriality).
>   - At `v ∈ V^bad`, from `DeltaCharacteristicEt`, `TempAutExtends`, `PivCountable`, `PivGalSurj`, `PivRatPoint` and `TauLift` (`resInputs_of_bad`).
>   - `resInputs_phase1_all` supplies the hypothesis `∀ v, ResInputs D v` of `FStrip.vdashClass`, `FStrip.rlfClass` and `ThetaHT.isoToD_bijective`. Those consumers are not edited.
>
> **Deviation from the plan:** `TauLift` at `v ∈ V^bad` does not follow from the field statement. It is IUT I Ex 3.2 (vi)(f): the `μ_{2l}`-orbit of `q̲_v`, reconstructed via the étale theta function. That is IUT-internal, so it stays an input and is to be proved in WP-B1/WP-H2. The plan is updated accordingly.
>
> No debt is discharged. debts.txt maxima are raised for the new hypotheses, conclusions and docstrings (recounted after merging main).

## Required changes
1. Merge current `main` (cf8dc5c) and resolve the `scripts/debts.txt` conflict. Keep main's `Phase1StripHyp` comment and line as well as the WP-S block. Set the recounted maxima `DeltaCharacteristic 45`, `PivCountable 54`, `hDGCp 60`, `FieldLiftEtAlg 22`, `PivGalSurj 17`, `PivRatPoint 18`, `DeltaCharacteristicEt 38`, and add a comment line for the merge recount. Then check that `scripts/shell_lint.sh --debts`, `scripts/check_root_imports.sh` and CI pass.
2. Document the deviation in `Plans/MR30Phase1.md`, which is now on main. In §3.2 (row `PFixedLift`, `TauLift`), §4 WP-S and §5 "Consumers", say that `TauLift` at `V^bad` is *not* a consequence of #12: it stays an IUT-internal input (IUT I Ex 3.2 (vi)(f)), to be proved in WP-B1/WP-H2. Update the WP-S status line too.
3. Replace the PR body with the "Summary for the manager" text above, or an equivalent. The current body calls #38 unmerged.

VERDICT: CHANGES NEEDED
