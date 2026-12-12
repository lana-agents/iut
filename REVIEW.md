Independent review of lana-agents/iut PR #7 at 0b33db60c83873a3259a0036c348fbf5be589fcb

Scope: the full diff `origin/main...0b33db6`: `EtaleTheta/Env/CycTransport.lean`, `Multiradial/MonoTheta/Env.lean`, `HodgeTheater/TempEnv.lean`, `Iut.lean` imports and 16 appended allowlist lines. The workflow file only appears in a two-dot diff, because the branch is based on a6f2bed. It is not part of the PR.

## Build

- Local: `LEAN_NUM_THREADS=2 lake build Iut.EtaleTheta.Env.CycTransport Iut.Multiradial.MonoTheta.Env Iut.HodgeTheater.TempEnv` (after `lake exe cache get`).
  - **`Iut.EtaleTheta.Env.CycTransport` built without errors or warnings.**
  - `Env.lean` and `TempEnv.lean` had **not finished** when this review was written. Their closure still needs tempered-fundamental-groups and pi1 compiled from source (1–15 min per module; no failures so far).
  - So the two main files are **not verified by me**.
- CI on the PR (runs 48944694660 / 48944688519) was still IN_PROGRESS.
- The PR description itself says "NOT YET VALIDATED".

## Trust escapes

- No `sorry`, `admit`, `axiom` or `native_decide` in the diff.
- The allowlist edit is append-only. It tags the 13 Prop fields of `FrobThetaData` as `def`. These fields are the hypotheses of `Model.frobEnv`/`frobEnvIso` (pre-step conditions, section property, fixedness, openness of `ker π`), bundled into a structure. I accept them as defining conditions of the data.
- `hKummer` is the existing §2c debt ([EtTh] Prop 5.2(iii)), transported along `ι`.
- `hact`, `hKumF`, `hKumF'` already exist as hypotheses of `Model.frobEnvIso`. They are not new.

## Findings

**A (blocking): the "cyclotomic rigidity compatibility" is true by construction.**
- `envFInputs` defines the Frobenius-like inputs of the Cor. 2.19(i) algorithm as `comap` of the étale-like inputs `envDInputs` along `kummer`.
- Hence `kummer_respects` is just `map_comap_eq_self_of_surjective`, and `isCyc_envF_iff_envD` is exactly `Iso.isCyc_inputs_iff`. Neither says anything about the Frobenius-like side.
- This is the content that shell #25 carries as the hypothesis `MonoThetaKummer.Compatible` ("Kummer isomorphisms respect the inputs; [EtTh] Cor. 2.18(i)"). The ROADMAP MR23 "done when" condition (`cycRigidity (envF H) = cycRigidity (envD H) ∘ kummer`) requires it to be proved. Here it is discharged by defining the F-side inputs through the étale side.
- IUT II Prop 1.3 is meaningful precisely because the rigidity algorithm runs on `M^Θ(F)` on its own.
- The same circularity is inherited by `isCyc_envF_iff`, `isCyc_envF_iff_kummerUnit` and the two `TempEnv` theorems. Their right-hand sides are fine; their left-hand sides use the transported inputs.
- The fix is cheap. `toEnvHom_right` and `envXCyc_right` are `rfl`, so `kummer.e x` has `.right = (x : Aut Y × G).2` definitionally.

**B (blocking): the PR description is inaccurate or incomplete.**
- It says the build has not been validated.
- It calls `hKumF`, `hKumF'`, `hact` "existing named debts (STATUS §2c)", but §2c only lists `hKummer` and `FISlim`. The other three are pre-existing hypotheses of `Model.frobEnvIso` and are not in §2c.
- The Layer-B obligations `hG`, `hsurj`, `hL`, `hη13` are also not §2c rows.
- It does not say that `envFInputs` is transported from the étale side (see A).

**C (non-blocking): small cleanups.**
- `ι_delta_eq` re-proves `Model.deltaE_eq_of_kummer` after transport by `ι`; it could be derived from it.
- `TempEnv.lean` is a pure re-instantiation at `G = Π_v` with `T` arbitrary. That is fine as scaffolding, but it should not be described as a specialisation to genuine data. The TODO says so; the PR body should too.
- `tempFrob_C` is unused.

**D (noted, acceptable as recorded debts).**
- `Θ`, `T` and the étale cocycle `η` are parameters.
- With `hKummer`, `η := etaF Θ ι` is always a valid instance. `envD` is therefore not yet built group-theoretically from `Π_v`. The PR lists this.
- Retiring #25 is not claimed.

The statements are otherwise faithful to IUT II Prop 1.1–1.3 / [EtTh] Prop 5.5:
- `kummer` is `frobEnvIso` ∘ change of cyclotome ∘ cohomologous identity;
- `kummer_sPi` and `kummer_inlE` are correct;
- `isCyc_envF_iff_kummerUnit` is `s⊓-Π_N(l) ↦ δ(l) = kummerUnit⁻¹`.

`CycTransport.lean` (`modelEnvCycIso`, `map_DY_envYCyc`, `modelEnvIsoOfCohomologous`) is correct, builds, and has no new hypotheses beyond the compatibilities `hι`, `hK`, `hηη`, which are part of the statement.

## Required changes

1. Define `envFInputs` intrinsically on `E^Π_N`, as preimages under `x ↦ (x : Aut Θ.Y × G).2` of `L` and `Kθ`, and the geometric part `ker (aug ∘ pr₂)`. Do not define it as a `comap` along `kummer`. Then prove `kummer_respects` as a genuine (short) lemma from `toEnvHom_right` / `envXCyc_right`, so that `isCyc_envF_iff_envD` is no longer true by definition. Optionally add `envFInputs_eq_comap` relating it to the transported inputs.
2. Show that `Iut.Multiradial.MonoTheta.Env` and `Iut.HodgeTheater.TempEnv` build with `--wfail` (local or CI green at the new head), and that `scripts/shell_lint.sh --ratchet` passes. Update the PR's "Validation" section with the result.
3. Fix the debts section of the PR description:
   - `hact`, `hKumF`, `hKumF'` are pre-existing hypotheses of `Model.frobEnvIso`, not §2c rows. Either say so, or ask for them to be added to §2c.
   - Same for `hG`, `hsurj`, `hL`, `hη13`.
   - State how the Frobenius-like inputs are defined.

VERDICT: CHANGES NEEDED
