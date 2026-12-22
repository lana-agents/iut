Delta review of lana-agents/iut PR #40 (MR15 Layer B), `12d7263` -> `8cda83ac4df339a0fc845f4f2896acb3398b9592`

Previous review: `reviews/iut-pr40-r2` (APPROVE at 12d7263). main is now cf8dc5c (#38 MR30 plan; includes #35, #36, #37, #41 which were already in 12d7263's or later).

## The delta is a pure merge

`8cda83a` = merge of `origin/main` (cf8dc5c) into 12d7263; no fix commits were needed (the previous review required none).

- `git diff cf8dc5c 8cda83a --name-only` = exactly the PR's 5 files: `Iut.lean`, `Iut/EtaleTheta/Env/Genuine.lean`,
  `Iut/EtaleTheta/README.md`, `Iut/Multiradial/ROADMAP.md`, `scripts/debts.txt`. Every other file is identical to main
  (incl. `Plans/MR30Phase1.md`, `Plans/MR9Plan.md`, `Iut/Multiradial/Main.lean`, `LocalAbsGCConst.lean`, `ConstKummerConj.lean`).
- `git diff 12d7263 8cda83a` touches no file under `Iut/EtaleTheta/`: `Genuine.lean` and the README are byte-identical to the approved
  version. No Lean declaration of the PR changed, and none of main's was lost (main's Lean files equal main's).
- Both sides kept in the shared files, checked by diffing against main:
  - `Iut.lean`: main's imports + exactly one added line `import Iut.EtaleTheta.Env.Genuine` (alphabetical position).
  - `ROADMAP.md`: exactly one added line (the MR15 Layer B entry), placed before main's wave 10 track A/B/C entries, which are all intact.
  - `scripts/debts.txt`: main's content intact; changes are `FISlim 68 -> 72` and the PR's block (comments + `TempThetaAutLift`,
    `AutLiftsToEnv`, `ThetaAutLift`), inserted before main's wave 10 track C comment block. Nothing of main removed.
- Required changes of the earlier review (docstrings "by construction", README/debts wording, scope of `TempThetaAutLift`) are all still present
  (unchanged vs 12d7263, which I approved).

## Checks at 8cda83a

- `scripts/shell_lint.sh --debts` -> "named debts checked against scripts/debts.txt", rc 0.
- `scripts/check_root_imports.sh` -> "No update necessary", rc 0.
- CI on 8cda83ac4df339a0fc845f4f2896acb3398b9592: `build` success, `import-order` success, `changes` success;
  `lake-cache-publish` / `lake-cache-verify` / `lake-cache-dry-run` skipped (by design on a PR). No failing or pending check.
  I did not recompile locally; CI built exactly this head.

## Correction to the previous summary

The earlier summary said "new `TempThetaAutLift` (7), `AutLiftsToEnv` (19)". The ledger (at 12d7263 and now) says
`TempThetaAutLift` 10, `AutLiftsToEnv` 20, `ThetaAutLift` 5, as does the ROADMAP entry. The summary below uses the ledger's numbers.
`shell_lint --debts` passes, so the ledger is consistent with the code.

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
> **Debts:** new `TempThetaAutLift` (10), `AutLiftsToEnv` (20, generic form), `ThetaAutLift` (5, premise only).
> `FISlim` 68→72 (pass-throughs). Nothing discharged. No `sorry`/`axiom`/`native_decide`/`opaque`.
> Merged with main at cf8dc5c (#38) without loss on either side. CI green on the head 8cda83a.
> `check_root_imports.sh` and `shell_lint.sh --debts` pass.

VERDICT: APPROVE 8cda83ac4df339a0fc845f4f2896acb3398b9592
