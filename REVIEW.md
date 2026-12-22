Delta review of lana-agents/iut PR #40 (MR15 Layer B) at 12d72638b35a491873f61c318855929e11f80c91

First review: `reviews/iut-pr40` at 71334b2 (CHANGES NEEDED, documentation only, three required changes).
Fixer commit 1fd30cf, then merge 12d7263 (parents 1fd30cf and main 3cc0f46).

## Required change 1: "by construction" caveat in the five docstrings (Genuine.lean) — done

- `monoThetaEnv`: "chosen isomorphism `hP.some`, i.e. the reference model transported to `P`. **By construction, not
  the algorithm of [EtTh] Cor. 2.18(ii).** Nothing (not Π_Y, Π_Ÿ, the augmentation, the cyclotome or the class) is
  reconstructed from the group structure of `P`." Content is named as `exists_iso_monoThetaEnv` under `AutLiftsToEnv`.
- `monoThetaEnv_equiv`: "Holds by construction (`mapIso` with `rfl` compatibilities) … nothing is reconstructed from `P`
  … not the content of Cor. 2.18(ii), which is the debt `AutLiftsToEnv`."
- `monoThetaEnvTemp`: same caveat (transported along `hP.some`; not Π_Y, Π_Ÿ, cyclotome, class `x`); content = debt `TempThetaAutLift`.
  The headline "genuine mono-theta environment ([EtTh] Cor. 2.18(ii))" is removed.
- `monoThetaEnvTemp_equiv`: "Holds by construction (`mapIso` with `rfl` compatibilities) … content is the debt `TempThetaAutLift`."
- `monoThetaEnvTemp_self`: headline changed from "(ROADMAP MR15, shell #28): the environment computed from Π^tp_X" to
  "model transported along the identity … true by construction … It does **not** discharge shell #28 or the MR15
  'Done when' item `monoThetaEnv_equiv`: nothing is reconstructed from Π^tp_X, and the class x is an input."

All as requested. The wording is accurate against the code.

## Required change 2: README and debts.txt — done

- README: entry now reads "the formal half of **Cor. 2.18(ii), (iv)** … (transport by construction; the content is the
  debt `TempThetaAutLift`)", and "proved with no hypothesis (by construction: the model transported along a chosen
  isomorphism; nothing is reconstructed from `Π^tp_X`; they do not discharge shell #28)".
  Cosmetic only: the new first line leaves the next sentence on a long line (no markdown effect).
- debts.txt comment: "proved without hypotheses (by construction: the model transported along a chosen isomorphism;
  nothing is reconstructed from Pi^tp_X, the class x is an input; this does not discharge shell #28)".
- ROADMAP progress entry also updated consistently (same caveats added). The bodies are consistent with the docstrings.

## Required change 3: scope of `TempThetaAutLift` — done

- Docstring has a new **Scope** paragraph: statement about a given class `x`; intended (expected true) only for
  `x = thetaClassTemp`; expected false for a general `x`, which makes the conditional theorems vacuous; [EtTh] Cor. 2.18 is
  stated for `X̲` and `l·Δ_Θ`, so the `X` / `Δ_Θ` form is an adaptation, plausible but unverified.
- debts.txt `TempThetaAutLift` line carries the same three points. ROADMAP entry also states it.

## No Lean change other than docstrings

`git diff 71334b2 1fd30cf` touches 4 files. In `Genuine.lean` every changed hunk is inside a `/-- … -/` docstring. The
`def` lines and bodies (`:= envOf …`, `:= envOfIso …`, `AutLiftsToEnv …`, etc.) are unchanged (checked by reading the full diff).
The other files are README.md, ROADMAP.md and debts.txt. No statement or proof changed.

## Merge correctness

- `git diff 3cc0f46 12d7263 --name-only` (3cc0f46 = main at merge time) = exactly `Iut.lean` (one import), `Genuine.lean`, README,
  ROADMAP, `debts.txt`: the PR's own 5 files. Every other file is identical to main. `git show --cc` shows two
  conflict-style hunks only in the textually merged ROADMAP/debts.txt (both sides kept).
- At 12d7263: `scripts/shell_lint.sh --debts` → "named debts checked against scripts/debts.txt" (rc 0).
  `scripts/check_root_imports.sh` → "No update necessary" (rc 0).
- Main has since moved to cf8dc5c (#38, MR30 plan; touches ROADMAP/debts.txt/Iut.lean as the first review predicted).
  A textual append conflict is possible when merging. Not part of this delta.

## CI on 12d72638b35a491873f61c318855929e11f80c91

Workflow "Lean Action CI": success. Check runs: `build` success, `import-order` success, `changes` success;
`lake-cache-publish`, `lake-cache-verify`, `lake-cache-dry-run` skipped (by design on a PR). No failing or pending run
(the combined legacy-status API shows "pending" only because no commit statuses exist). I did not recompile locally; the
change is docstring-only on top of a head already built successfully, and CI rebuilt this exact head.

## Summary for the manager

> **MR15 Layer B: the mono-theta environment of `Π^tp_X`, formal half of [EtTh] Cor. 2.18(ii)/(iv)**
>
> New `Iut/EtaleTheta/Env/Genuine.lean`.
>
> **Formal part, proved with no hypothesis, true by construction:** `envOf e` / `monoThetaEnv P hP` is the
> model environment of the reference theta setting, transported along an isomorphism `e : P ≃ₜ* PX`
> (`hP.some` for `monoThetaEnv`). `envOfIso`, `monoThetaEnv_equiv` (`≅ modelEnv`) and, for the genuine
> setting (`X = E_q ∖ {O}`, `Δ_Θ`), `monoThetaEnvTemp`, `monoThetaEnvTemp_equiv`, `monoThetaEnvTemp_self`
> (`≅ thetaEnv T hL n x`) hold by `mapIso` with `rfl` compatibilities. Nothing is reconstructed from `P`.
> The class `x` is an input. This does **not** discharge shell #28 or MR15's "Done when" `monoThetaEnv_equiv`.
>
> **Content (Cor. 2.18(ii)/(iv)), under the new named debt `TempThetaAutLift`** (every continuous automorphism
> of `Π^tp_X` lifts to an automorphism of `thetaEnv … x` over it). It is a statement about a given class `x`,
> intended and expected true only for `x = thetaClassTemp`; for a general `x` it is expected false, making the conditional theorems vacuous.
> It adapts [EtTh]'s `X̲` / `l·Δ_Θ` statement to `X` / `Δ_Θ`. Consequences: independence of the choice and functoriality in `f : P ≃ₜ* P'`
> (`exists_iso_envOf`, `exists_iso_envOf_indep`, `exists_iso_monoThetaEnv(Temp)`). `autLiftsToEnv_iff_functorial` proves the debt
> is *equivalent* to this functoriality. `isCharacteristicT_piY_of_tempThetaAutLift`: the debt implies `Π^tp_Y` is characteristic.
> `autLiftsToEnv_of_thetaAutLift` reduces it to the class-level `ThetaAutLift`, which is not assumed anywhere.
>
> **Rigidity:** `cyclotomicRigidity_monoThetaEnvTemp` (Cor. 2.19(i)) and `discreteRigidity_monoThetaEnvTemp`
> (Cor. 2.19(ii)) are the model theorems composed with `monoThetaEnvTemp_equiv`, with the same hypotheses
> (`FISlim`, `hG`, `hsurj`, `hLgen`, `hx13`; `hlift` for (ii)).
>
> **Not done:** Cor. 2.19(iii). `hn`/`hEvalKummer` and `hlift` are not discharged. The `X̲` / `l·Δ_Θ` version is
> not covered. Shells #10, #28 (in substance) and #29 remain.
>
> **Debts:** new `TempThetaAutLift` (7), `AutLiftsToEnv` (19, generic form), `ThetaAutLift` (5, premise only).
> `FISlim` 68→72 (pass-throughs). Nothing discharged. No `sorry`/`axiom`/`native_decide`/`opaque`.
> CI green on the head 12d7263. `check_root_imports.sh` and `shell_lint.sh --debts` pass.
>
> Textual append conflicts at the end of ROADMAP.md / debts.txt / Iut.lean are possible against main (e.g. #38).

VERDICT: APPROVE 12d72638b35a491873f61c318855929e11f80c91
