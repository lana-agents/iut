Independent review of lana-agents/iut PR #7 at 820d2efc875c84862266a786033820332bc068ca

Second-round review. Scope: the full diff `upstream/main...820d2ef`, which touches `Iut.lean`,
`EtaleTheta/Env/CycTransport.lean`, `Multiradial/MonoTheta/Env.lean`, `HodgeTheater/TempEnv.lean`
and adds 16 lines to the allowlist. The workflow file is not in the PR; it only shows up when
diffing against a stale `origin/main`. Since round 1 there are two commits: `f1b81e1` (the fixes)
and `820d2ef` (empty, to re-run CI).

## Blocking: the PR does not build

CI on the head `820d2ef` failed (push run 48976116126, job 150637856404):

```
✖ Building Iut.Multiradial.MonoTheta.Env
error: Env.lean:146:7: failed to compile definition, consider marking it as 'noncomputable' (Model.sPi)
error: Env.lean:152:7 / 155:7 / 269:7 / 294:4: same (deltaE, kummerUnit, etaModel, etaF)
error: Env.lean:196:4: Unknown constant `Iut.EtaleTheta.MonoThetaEnv.Inputs`
error: Env.lean:223:96: unexpected token 'variable'; expected 'lemma'
error: Env.lean:339:70, 341:6: Tactic `rewrite` failed (kummer_e_right / envFInputs_eq_comap)
error: Env.lean:347:4: Type mismatch
error: Env.lean:374:68: ... does not contain `Iut.EtaleTheta.MonoThetaEnv.Iso.Respects`
... (about 40 errors, through line 433)
Some required targets logged failures: Iut.Multiradial.MonoTheta.Env
```

Every CI run on this branch has failed (`f8dcb03`, `f650e92`, `0b33db6`, `820d2ef`). The PR run
48976119967 at the same SHA was still in progress, but the module errors above do not depend on
the cache.

Causes visible in the source:
- `Env.lean` does not import `Iut.EtaleTheta.Env.Inputs`, where `MonoThetaEnv.Inputs`,
  `Iso.Respects` and `Iso.isCyc_inputs_iff` live. Neither `CycTransport` nor `ThetaEnvModel`
  imports it either.
- The file has no `noncomputable section`, although `FrobThetaData.sPi`, `delta`,
  `kummerUnitAut`, `etaF` and the other definitions depend on noncomputable `Model.*`
  definitions.
- At line ~221 a doc comment `/-- The identification ι … -/` comes directly before `variable (ι …)`.
  That is a parse error; use a plain comment.
- The `rw` failures in `kummer_e_right` and `envFInputs_eq_comap` (lines 339–347) may partly
  cascade from the errors above. They have to be re-checked once the import is fixed.

`TempEnv.lean` imports `Env.lean`, so it was never built. `CycTransport.lean` builds; round 1
checked it locally.

None of the theorems in `Env.lean` and `TempEnv.lean` are verified. The content review below
covers the statements only.

## Round-1 required changes

1. **Make `envFInputs` intrinsic.** The statements are addressed; the proofs are unverified
   because the file does not build. `envFInputs` is now defined on `E^Π_N` without `kummer`:
   - `L` and `K` are the preimages of `L` and `Kθ` under `(e, p) ↦ p`;
   - `D` is `ker (aug ∘ pr₂)`.

   This matches `envDInputs` (`rightSub` / `geomSub`) and [EtTh] Cor. 2.18(i). The proof chain is
   now non-trivial:
   - `kummer_e_right` shows that `kummer` commutes with the projections to `G`, via
     `toEnvHom_right` and `envXCyc_right`;
   - `envFInputs_eq_comap` follows from it;
   - `kummer_respects` uses it with `map_comap_eq_self_of_surjective`.

   So `isCyc_envF_iff_envD` is no longer true by definition. It is now a genuine instance of
   [EtTh] Cor. 2.18(i) / IUT II Prop. 1.3, but only once it compiles.
2. **Build `Env` and `TempEnv` with `--wfail`, and pass the shell lint.** Not done: CI fails, see
   above. I could not run `scripts/shell_lint.sh --ratchet` either. It needs a built environment,
   and in this sandbox a dependency clone (`elliptic-curves`) was refused with HTTP 403.
3. **Fix the debts description.** Done in the module docstring of `Env.lean`:
   - `hact`, `hKumF`, `hKumF'` are listed as pre-existing hypotheses of `Model.frobEnvIso`;
   - `hG`, `hsurj`, `hL`, `hη13` are listed as hypotheses of `Env.cyclotomicRigidity_env`;
   - neither group is called a §2c row;
   - the docstring says how `envFInputs` is defined.

   The PR body is stale; the manager will rewrite it.

Round-1 cleanups (C):
- `ι_delta_eq` is now derived from `Model.deltaE_eq_of_kummer`. Unverified, since it does not
  compile yet.
- `tempFrob_C` is removed.

## Trust escapes

- No `sorry`, `admit`, `axiom` or `native_decide` in the diff.
- The 16 allowlist lines are unchanged from round 1. They are the `Prop` fields of
  `FrobThetaData`, tagged `def`, and are acceptable as defining conditions.
- No new hypotheses were added since round 1.

## Summary for the PR description (valid once it builds)

Proved, for one tempered Frobenioid `T.Frob` with Frobenioid theta data `Θ : FrobThetaData T`:
- `envF` (IUT II Prop. 1.2): `Model.frobEnv` on `E^Π_N`.
- `envD` (IUT II Prop. 1.1): `Env.modelEnv` on `G` with étale theta cocycle `η`.
- The intrinsic inputs `envDInputs` and `envFInputs` of the cyclotomic rigidity algorithm on both
  sides.
- The Kummer isomorphism `kummer : envF ≅ envD` (IUT II Prop. 1.3). It is `frobEnvIso`, composed
  with the change of cyclotome `ι : μ_N(Y) ≃ μ` (`CycTransport.lean`) and the cohomologous
  identification.
- `kummer_respects` and `isCyc_envF_iff_envD`: `cyclotomicRigidity envF = cyclotomicRigidity
  envD ∘ kummer`.
- `isCyc_envF_iff` and `isCyc_envF_iff_kummerUnit`: `s⊓-Π_N(l) ↦ δ(l) = kummerUnit(l)⁻¹`.
- `TempEnv.lean` repeats these at `G = Π_v` with `T` arbitrary. This is scaffolding, not genuine
  data.

Debts:
- §2c: `hKummer` ([EtTh] Prop. 5.2(iii)) and `FISlim` (`hPY`).
- Pre-existing hypotheses of `Model.frobEnvIso`: `hact`, `hKumF`, `hKumF'`.
- Layer-B hypotheses of `Env.cyclotomicRigidity_env`: `hG`, `hsurj`, `hL`, `hη13`.
- `Θ`, `T` and `η` are parameters. `Θ` is not yet built on the genuine `tempFrobV`. With
  `hKummer`, `η := etaF Θ ι` always works, so `envD` is not yet built group-theoretically from
  `Π_v`.
- The projective system `M^Θ_*` over `N` is not built.
- Shell #25 (`MonoThetaKummer.Compatible`) is not retired.

## Required changes

1. Make `Iut.Multiradial.MonoTheta.Env` and `Iut.HodgeTheater.TempEnv` compile with `--wfail`:
   - add `import Iut.EtaleTheta.Env.Inputs`;
   - add `noncomputable section` (or mark the definitions `noncomputable`);
   - change the doc comment before `variable (ι …)` to a plain comment;
   - fix the remaining errors in `kummer_e_right`, `envFInputs_eq_comap` and the later proofs
     (lines 339–433).

   Get CI green at the new head, or post a local `lake build --wfail` of both modules. The
   intrinsic `envFInputs` and the non-definitional `kummer_respects` must survive the fix; do not
   revert to the `comap` definition.
2. Run `scripts/shell_lint.sh --ratchet` and confirm it passes.

VERDICT: CHANGES NEEDED
