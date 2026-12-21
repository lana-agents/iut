Independent review of lana-agents/iut PR #40 at 71334b2a546d1006b342eb33ce87caad75793861

Scope: `git diff origin/main...71334b2` (main = 8e4a2a0). 5 files: new `Iut/EtaleTheta/Env/Genuine.lean`
(457 lines), one import in `Iut.lean`, entries in `Iut/EtaleTheta/README.md`, `Iut/Multiradial/ROADMAP.md`
(progress log) and `scripts/debts.txt`. The authoritative status is the last commit message (71334b2,
"MR15 Layer B: final status"). I checked its claims one by one against the code.

## 1. Shells and trust escapes

- No `sorry`, `admit`, `axiom`, `native_decide` or `opaque` in the diff (grep).
- No new structures, so no new Prop fields. Hypotheses that are theorem arguments:
  - `AutLiftsToEnv` (generic) / `TempThetaAutLift` (genuine): new named debt, listed in `debts.txt`.
    It is the content of [EtTh] Cor. 2.18(ii)/(iv), and the PR says so. `autLiftsToEnv_iff_functorial` really
    proves it is equivalent to "every automorphism of `PX` lifts to `envOf refl`". One direction is
    `exists_iso_envOf`; the other conjugates by `envOfIso`. So the debt is honestly no stronger than the
    functoriality claim. This is the same formal/content split as the already merged `Env/Transport.lean`.
  - `ThetaAutLift`: only the premise of the reduction `autLiftsToEnv_of_thetaAutLift`. It is not assumed
    anywhere. That is correct.
  - The rigidity pass-throughs take exactly the hypotheses of the model theorems (`FISlim`, `hG`, `hsurj`,
    `hLgen`, `hx13`, and `hlift` for (ii)). There are no new ones.

### What "the isomorphism `monoThetaEnv (Π^tp_X) ≅ modelEnv` is formal" means: it holds by construction

- `monoThetaEnv P hP := envOf … hP.some`. Here `envOf e := modelEnv (pullAug aug e) ψ Kum …
  (pullSub e PY) (pullSub e PYdd) (pullEtaT e η)`. So the "algorithm" takes the **reference model
  setting on `PX`** (augmentation, `Π_Y`, `Π_Ÿ`, the cocycle `η` of the class `x`) and pulls it back along an
  isomorphism `P ≃ₜ* PX` chosen with `Classical.choice`. Nothing is reconstructed from the group structure
  of `P`: `Π_Y`, `Π_Ÿ`, the augmentation to `G_k`, the cyclotome and the class all come from the model.
  The class `x` is a free input. It need not be the theta class.
- `envOfIso` is just `mapIso e (refl) (refl)` with every compatibility `rfl`/`Iff.rfl`. So
  `monoThetaEnv_equiv`, `monoThetaEnvTemp_equiv` and `monoThetaEnvTemp_self` are **true by construction**.
  `monoThetaEnvTemp_self` (`P = Π^tp_X`, `e = refl`) is the model pulled back along the identity. The theorem
  carries no content beyond "the transport of a structure along an isomorphism is isomorphic to it".
- So this is **not** the group-theoretic construction of [EtTh] Cor. 2.18(ii). That construction recovers
  `Π_Y`, `Π_Ÿ` (Cor. 2.18(i)), the cyclotome and the theta class from `Π` alone. All of that content is in the debt
  `TempThetaAutLift`, which is never discharged.
- The implementer's caveat ("formal") is accurate. The module docstring, the ROADMAP progress entry
  ("the shell-#28 statement only in the weak sense … the class is an input: it is not reconstructed") and
  the last commit message say this honestly. **Several declaration-level texts do not**; see required changes.

### Rigidity (Cor. 2.19) for the "genuine" environment

- `cyclotomicRigidity_monoThetaEnvTemp` is `cyclotomicRigidity_thetaEnv` applied to
  `f.trans monoThetaEnvTemp_equiv`. The input subgroups `Lsub, Ksub, Dsub` are *specified by* their images
  under that isomorphism to the model, as in the model version. `discreteRigidity_monoThetaEnvTemp` is
  `discreteRigidity_thetaEnv` composed with `monoThetaEnvTemp_equiv` and `thetaTower_model`. Both are
  one-line corollaries. Since `monoThetaEnvTemp` is a model by construction, they say nothing beyond the
  model theorems. The PR states this correctly ("moved over from the model; same hypotheses").
- Cor. 2.19(iii) is not proved. `hn`/`hEvalKummer` and `hlift` are not discharged. The PR says so.

## 2. Are the statements the right ones?

- The generic statements (`exists_iso_envOf`, `_indep`, `exists_iso_monoThetaEnv(Temp)`,
  `isCharacteristicT_of_autLiftsToEnv`, `autLiftsToEnv_of_thetaAutLift`) are correct and non-vacuous as
  conditional statements. `isCharacteristicT_of_autLiftsToEnv` is a real (small) argument.
- `TempThetaAutLift T hL n x` is a Prop **for each class `x`**. For a general `x` it is presumably false:
  a continuous automorphism of `Π^tp_X` has no reason to preserve an arbitrary class up to Kummer/shift.
  Then the conditional theorems are vacuous for that `x`. It is meaningful, and expected true by [EtTh]
  Thm 1.6 / Cor 2.18, only for `x` = the étale theta class (`thetaClassTemp`). Whether it holds for the
  `X` / `Δ_Θ` setting rather than [EtTh]'s `X̲` / `l·Δ_Θ` is plausible but unverified. The `debts.txt` line and
  the docstring do not say any of this (see required change 3).
- `monoThetaEnv` needs `hP : Nonempty (P ≃ₜ* PX)` and depends on `hP.some`. This differs from ROADMAP
  MR15 "Done when" (`def monoThetaEnv (Π : TopGroup)`). That is harmless as long as the theorem is not
  presented as meeting that criterion.

## 3. Build

- CI "Lean Action CI" run 50910986569 on head 71334b2: **success**.
  `✔ Built Iut.EtaleTheta.Env.Genuine (281s)`, `Build completed successfully (12567 jobs)`.
- Import check, run by me as in `.orchestra/validation.sh` (header stripped, `lake exe mk_all --lib Iut
  --git --check`): "No update necessary", rc 0. The new import is in sorted position.
- `scripts/shell_lint.sh --debts`: passes ("named debts checked against scripts/debts.txt").

## 4. PR description / status

- The last commit message is accurate. It covers what is proved without hypotheses ("formal"), what is under
  `TempThetaAutLift`, what is not done, and the debt counts. I spot-checked these. `FISlim` 68→72 is
  pass-throughs: 3 section/theorem hypotheses plus a docstring mention.
- The PR body may be stale. Use the summary below.

## 5. Conventions / duplication

- No duplicated declarations. The PR reuses `transportSub` (`Env/Transport.lean`), `mapIso`,
  `exists_aut_autPY_eq`, `rightPY_apply` (`Env/Lift.lean`) and `thetaEnv`/`thetaTower_model`. The names
  `AutLiftsToEnv`, `ThetaAutLift`, `TempThetaAutLift`, `monoThetaEnv` are new in the repo.
- Style is consistent with `Env/*`.

## Expected conflicts with other open PRs

- `Iut/Multiradial/ROADMAP.md` (appends to the end of the progress log): #35, #37, #39.
- `scripts/debts.txt` (appends at the end): #35, #37, #38, #39. None of them touches the `FISlim` line or the
  three new debt names, so the conflicts are textual append conflicts only.
- `Iut.lean`: #35, #37, #38 add imports elsewhere (`Multiradial.*`, `Reconstruction.*`), so a clean merge is
  likely. Rerun `mk_all --check` after rebasing.
- #41 touches none of these files.

## Required changes

1. **Declaration docstrings must carry the "by construction" caveat.** `monoThetaEnv` ("[EtTh],
   Cor. 2.18(ii), the algorithm"), `monoThetaEnv_equiv` ("`monoThetaEnv P ≅ modelEnv`"),
   `monoThetaEnvTemp` ("**The genuine mono-theta environment** ([EtTh], Cor. 2.18(ii) …)"),
   `monoThetaEnvTemp_equiv` and `monoThetaEnvTemp_self` ("(ROADMAP MR15, shell #28)") read as the
   group-theoretic construction and the shell-#28 / MR15-done-when theorem. State in each of them that the
   environment is the reference model transported along the chosen isomorphism `hP.some`. The isomorphism
   holds by construction (`mapIso` with `rfl` compatibilities). Nothing (not `Π_Y`, `Π_Ÿ`, the cyclotome or the
   class) is reconstructed from `P`. The content of Cor. 2.18(ii) is the debt `TempThetaAutLift`. For
   `monoThetaEnvTemp_self`, say explicitly that it does **not** discharge shell #28 or the MR15 "Done when"
   item `monoThetaEnv_equiv`.
2. **README and debts.txt headlines.** `Iut/EtaleTheta/README.md` heads the entry "**Cor. 2.18(ii), (iv)**
   for the environment computed from `Π^tp_X`". Change it to the formal half of Cor. 2.18(ii), (iv) (transport
   by construction), with the content being the debt `TempThetaAutLift`. In the `debts.txt` comment,
   "monoThetaEnvTemp_equiv / _self … are proved without hypotheses" should add "(by construction: the
   model transported along a chosen isomorphism)".
3. **Scope of the debt `TempThetaAutLift`.** In its docstring and its `debts.txt` line, state that it is a
   statement about a given class `x` and is intended (expected true) only for `x` = the étale theta class
   `thetaClassTemp`. For a general `x` it is expected false, which makes the conditional theorems vacuous.
   Also note that [EtTh] Cor. 2.18 is stated for `X̲` / `l·Δ_Θ`, so the `X` / `Δ_Θ` form is the PR's adaptation.

These are documentation-only changes. The Lean content is correct, builds, and is honestly reduced to one
equivalent named debt. I expect to approve once the wording is fixed.

## Summary for the manager

(Usable as the final PR description once the changes above are made.)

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
> of `Π^tp_X` lifts to an automorphism of `thetaEnv … x` over it; meaningful for `x` = the étale theta class):
> independence of the choice and functoriality in `f : P ≃ₜ* P'` (`exists_iso_envOf`, `exists_iso_envOf_indep`,
> `exists_iso_monoThetaEnv(Temp)`). `autLiftsToEnv_iff_functorial` proves the debt is *equivalent* to this
> functoriality. `isCharacteristicT_piY_of_tempThetaAutLift`: the debt implies `Π^tp_Y` is characteristic.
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
> CI green on the head. `mk_all --check` and `shell_lint.sh --debts` pass.
>
> Expected textual conflicts at the end of ROADMAP.md / debts.txt with #35, #37, #38, #39.

1. Add the "by construction / nothing reconstructed from `P` / does not discharge shell #28" caveat to the
   docstrings of `monoThetaEnv`, `monoThetaEnv_equiv`, `monoThetaEnvTemp`, `monoThetaEnvTemp_equiv`,
   `monoThetaEnvTemp_self`.
2. Reword the README headline ("Cor. 2.18(ii), (iv)") and the debts.txt comment ("proved without
   hypotheses") to say the formal part holds by construction.
3. In the `TempThetaAutLift` docstring and debts.txt line, state that the debt is per class `x` and intended
   only for `x` = `thetaClassTemp` (expected false in general), and that it adapts [EtTh]'s `X̲`/`l·Δ_Θ` statement.
VERDICT: CHANGES NEEDED
