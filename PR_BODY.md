# MR23 T9: mono-theta environments `envF` / `envD` and the Kummer isomorphism of one tempered Frobenioid (IUT II, Prop. 1.1–1.3)

This PR adds the Frobenius-like and étale-like mono-theta environments of one tempered Frobenioid, the Kummer isomorphism between them, and the compatibility of cyclotomic rigidity with that isomorphism. Files:

- `Iut/EtaleTheta/Env/CycTransport.lean`: the change of cyclotome for model environments (`Env.modelEnvCycIso`) and `Env.modelEnvIsoOfCohomologous`.
- `Iut/Multiradial/MonoTheta/Env.lean`: the main results.
- `Iut/HodgeTheater/TempEnv.lean`: the same results restated at `G = Π_v`.
- `Iut.lean`: imports.
- `scripts/shell_lint_allowlist.txt`: 16 entries, all `Prop` fields of `FrobThetaData`, tagged `def`.

## What is proved

Throughout, `T.Frob` is one tempered Frobenioid and `Θ : FrobThetaData T` is Frobenioid theta data on it.

- **`envF Θ htf`** (IUT II, Prop. 1.2; [EtTh] Lemma 5.9(iv)): the Frobenius-like environment. It is `Model.frobEnv` on `E^Π_N`.
- **`envD`** (IUT II, Prop. 1.1): the étale-like environment. It is `Env.modelEnv` on `G` with the étale theta cocycle `η`.
- **The inputs of the cyclotomic rigidity algorithm** ([EtTh] Cor. 2.18(i)):
  - `envDInputs` uses `rightSub` and `geomSub`.
  - `envFInputs` is defined on `E^Π_N` itself, without reference to `kummer`. `L` and `K` are the preimages of `L` and `Kθ` under the projection `(e, p) ↦ p`, and `D` is `ker (aug ∘ pr₂)`.
- **`kummer : envF ≅ envD`** (IUT II, Prop. 1.3). It composes three maps:
  1. `Model.frobEnvIso`;
  2. the change of cyclotome along `ι : μ_N(Y) ≃* μ`;
  3. the identification of cohomologous theta cocycles, using `hKummer`.

  Two lemmas describe it: `kummer_sPi` (it sends `s⊓-Π_N` to `s^alg`) and `kummer_inlE` (it is `ι` on the cyclotomes).
- **`kummer_e_right`**: `kummer` commutes with the projections to `G`. From this:
  - `envFInputs_eq_comap`: `envFInputs` is the preimage of `envDInputs` under `kummer`.
  - `kummer_respects`: `kummer` maps `envFInputs` onto `envDInputs`, via `map_comap_eq_self_of_surjective`. This is a real lemma; it does not hold by definition.
- **`isCyc_envF_iff_envD`**: `cyclotomicRigidity envF = cyclotomicRigidity envD ∘ kummer`.
- **`isCyc_envF_iff`** and **`isCyc_envF_iff_kummerUnit`**: the cyclotomic rigidity isomorphism of `envF` sends `s⊓-Π_N(l)` to `δ(l)`, and `δ(l)` is the inverse of the Kummer unit of `l` ([EtTh] Prop. 5.5, Lemma 5.9(v)). These use `ι_delta_eq`, which is derived from `Model.deltaE_eq_of_kummer`.
- **`TempEnv.lean`** restates these results at `G = Π_v` for an arbitrary `T`. This is scaffolding, not genuine data.

## Debts

None of these hypotheses are new in this PR.

- **§2c debts:** `hKummer` ([EtTh] Prop. 5.2(iii)) and `FISlim` (`hPY`).
- **Pre-existing hypotheses of `Model.frobEnvIso`:** `hact`, `hKumF`, `hKumF'`.
- **Layer-B hypotheses of `Env.cyclotomicRigidity_env`:** `hG`, `hsurj`, `hL`, `hη13`.
- **Parameters that are not yet constructed:**
  - `Θ`, `T` and `η` are parameters.
  - `Θ` is not yet built on the genuine `tempFrobV`.
  - With `hKummer`, `η := etaF Θ ι` always works, so `envD` is not yet built group-theoretically from `Π_v`.
- **The projective system `M^Θ_*` over `N`** is not built.
- **Shell #25** (`MonoThetaKummer.Compatible`) is not retired.

There is no `sorry`, `admit`, `axiom` or `native_decide` in the diff.

## Round-2 fixes

These fix the compile errors in `Env.lean` (`TempEnv.lean` imports it, so it had never been built):

- `import Iut.EtaleTheta.Env.Inputs` added to `Env.lean`.
- `noncomputable section` added to `Env.lean` and `TempEnv.lean`.
- The doc comment before `variable (ι …)` changed to a plain comment.
- VALIDATION_FIXES

## Validation

VALIDATION

🤖 Generated with [Claude Code](https://claude.com/claude-code)
