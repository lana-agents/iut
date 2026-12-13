Independent review of lana-agents/iut PR #7 at 4de265ff0b87a10854c95f49ae4b4d6230c59e3c

Third-round review. Scope: the full diff `upstream/main...4de265f`, which touches `Iut.lean`,
`EtaleTheta/Env/CycTransport.lean`, `Multiradial/MonoTheta/Env.lean`, `HodgeTheater/TempEnv.lean`
and `scripts/shell_lint_allowlist.txt`. Since round 2 (`820d2ef`) there are five commits:
`6155c31`, `c7d515e`, a merge of main (`b12523e`), `50aff3d`, `bb65ed3` and `4de265f`.
`CycTransport.lean` has not changed since round 1.

## 1. Build: OK (CI)

The pull_request run 49091109707 at this SHA ran `lake build --wfail`. I checked the log:
```
✔ [11105/11153] Built Iut.EtaleTheta.Env.CycTransport (9.2s)
✔ [12016/12229] Built Iut.Multiradial.MonoTheta.Env (17s)
✔ [12175/12282] Built Iut.HodgeTheater.TempEnv (8.8s)
```
The log has no `error:`, `warning:`, `⚠` or `✖` lines. The only failure is
`##[error]The action 'Build' has timed out after 320 minutes`, at 18:16, while unrelated
modules (`Iut.Reconstruction.Thm19.*`, tfg) were still building. `--wfail` turns linter
warnings into failures, so all three modules also pass the linters, including the 100-character
line limit. I also counted characters per line myself: no line is over 100. Nothing imports
`TempEnv`, so the modules that did not finish cannot be affected by this PR.

I did not run `scripts/shell_lint.sh`. It needs a full build, and CI does not run it. By hand:
the allowlist gains 13 entries, all `def`, plus 3 comment lines. Together they cover exactly the
13 `Prop`/instance fields of `FrobThetaData`: `isIso_s`, `isIso_t`, `hs`, `ht`, `hb`, `hsec`,
`hsfix`, `hπ`, `normal`, `hle`, `htfix`, `hFN`, `hKfix`. These are the defining conditions of
the data, i.e. the hypotheses of `Model.frobEnv`, so `def` is the right tag. The PR adds no other
structure or class.

## 2. Trust escapes: none

- The diff has no `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by` or
  `set_option`.
- **`envFInputs` is intrinsic.** `L`/`K` are `comap` of `L`/`Kθ` along
  `snd ∘ EPi.subtype : E^Π_N → G`, and `D = ker (aug ∘ snd ∘ subtype)`. The definition never
  mentions `kummer`. This matches `envDInputs` (`rightSub` / `geomSub`) and [EtTh] Cor. 2.18(i).
- **`kummer_respects` is a genuine lemma.** It combines `envFInputs_eq_comap` with the
  surjectivity of `kummer.e` and `Subgroup.map_comap_eq_self_of_surjective`.
- **`envFInputs_eq_comap` is now proved by `Iff.rfl`** (commit `bb65ed3`). This is not the
  round-1 problem coming back. It holds by unfolding because `kummer` is literally
  `(e, p) ↦ (ι(e·s⊓-gp(p)⁻¹), p)`: each of its three factors (`frobEnvIso`/`toEnvY`, `envXCyc`
  and `modelEnvIsoOfCohomologous`) keeps the `G`-coordinate definitionally. That is a true
  property of the construction, not something put into the definition of the inputs. Changing
  `kummer` would break this proof; it would not silently stay true.

## 3. Did the compile fixes weaken anything? No

- **The `include ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer in` lines** on `isCyc_envF_iff`,
  `isCyc_envF_iff_kummerUnit` and the two `TempEnv` theorems.
  - These statements mention only `envF`, `envFInputs`, `sPi`, `inlE`, `delta` and
    `kummerUnitAut`. They do not mention `kummer`, so the Kummer section variables must be
    included explicitly. Their proofs genuinely use them, since they transport
    `Env.cyclotomicRigidity_env` along `kummer`.
  - In round 2 the theorems were ill-formed: the variables were used only in the proofs, so Lean
    did not include them. There was no hypothesis-free version that this PR has now weakened.
  - The added hypotheses are exactly the ones already listed in the module docstring's Debts:
    - `hKummer`, a §2c debt;
    - `hact`, `hKumF` and `hKumF'`, pre-existing hypotheses of `Model.frobEnvIso`;
    - data `ι`, `η`, `Kum`, `ψ`, with `hψ`, `hKum`, `hη`.
  - The conclusions are unchanged and intrinsic: `s⊓-Π_N(l) ↦ δ(l)`, and
    `δ(l) = kummerUnitAut(l)⁻¹`.
- **The `kummer_e_right` statement** changed only in how the coercion is elaborated
  (`show envY … from …`). The content is unchanged: the `G`-component of `kummer x` equals
  `x.2`. It is proved from `toEnvHom_right`.
- **`ι_delta_eq`**: an explicit `change`, a closing `rfl`, and `have h' : … := h`. These are
  proof-only changes, and the statement is the same.
- **`mem_kumF`**: an extra `[Group Gk]` in the `omit`, an instance-hygiene fix.
- **`noncomputable section`, the import of `Env.Inputs`, and the doc comment turned into a plain
  comment**: no effect on any statement.

## 4. Faithfulness of the statements

- `envF` is the Frobenius-like environment `Model.frobEnv` on `E^Π_N` (IUT II Prop. 1.2; [EtTh]
  Lemma 5.9(iv)).
- `envD` is the étale-like environment `Env.modelEnv` (IUT II Prop. 1.1).
- `kummer : envF ≅ envD` is the Kummer isomorphism (IUT II Prop. 1.3).
- `isCyc_envF_iff_envD` says the Cor. 2.19(i) algorithm on `envF`, with its intrinsic inputs, is
  the algorithm on `envD` composed with `kummer`. That is the compatibility in IUT II Prop. 1.3.
- `isCyc_envF_iff(_kummerUnit)` identifies the Frobenius-like cyclotomic rigidity with the Kummer
  class of the theta function ([EtTh] Prop. 5.5).

None of these statements is vacuous. One limitation is stated openly in the PR description: `η`
is a parameter tied to `etaF` by `hKummer`, so the étale side is not yet built group-theoretically
from `Π_v`. `Θ` and `T` are parameters. This is the scope MR23 step 1 allows.

## 5. Minor (non-blocking)

- The proposed PR body on `reviews/iut-pr7-body` has three inaccuracies:
  - it says "16 entries" for the allowlist (it is 13 entries plus 3 comment lines);
  - it says `envFInputs_eq_comap` follows "from" `kummer_e_right` (it is now `Iff.rfl`, and
    `kummer_e_right` is a stand-alone lemma that documents the same fact);
  - it still has the placeholders `VALIDATION_FIXES` and `VALIDATION`.

  The summary below corrects these.
- `kummer_e_right` is now unused inside the file. It is harmless and useful API.

## Proposed PR description (for the manager)

**MR23 T9: mono-theta environments `envF` / `envD` and the Kummer isomorphism of one tempered
Frobenioid (IUT II, Prop. 1.1–1.3)**

Files:
- `Iut/EtaleTheta/Env/CycTransport.lean`: the change of cyclotome of model environments
  (`Env.modelEnvCycIso`, from `envXCyc` / `envYCyc`) and `Env.modelEnvIsoOfCohomologous`.
- `Iut/Multiradial/MonoTheta/Env.lean`: the main results, for one tempered Frobenioid `T.Frob`
  with Frobenioid theta data `Θ : FrobThetaData T` ([EtTh] §5).
- `Iut/HodgeTheater/TempEnv.lean`: the same results at `G = Π_v` (`tempEnvF`, `tempEnvD`,
  `tempKummer`, `tempEnvF_isCyc_iff_envD`, `tempEnvF_isCyc_iff_kummerUnit`).
- `Iut.lean`: imports.
- `scripts/shell_lint_allowlist.txt`: 13 entries tagged `def`. They are the `Prop`/instance
  fields of `FrobThetaData`, i.e. the defining conditions of the data and the hypotheses of
  `Model.frobEnv`.

What is proved:
- `envF Θ htf` (IUT II Prop. 1.2; [EtTh] Lemma 5.9(iv)): the Frobenius-like environment
  (`Model.frobEnv` on `E^Π_N`).
- `envD` (IUT II Prop. 1.1): the étale-like environment (`Env.modelEnv`).
- The inputs of the Cor. 2.18(i) algorithm:
  - `envDInputs` is built from `rightSub` / `geomSub`;
  - `envFInputs` is intrinsic on `E^Π_N`: `L` and `K` are preimages under `(e, p) ↦ p`, and
    `D = ker(aug ∘ pr₂)`.
- `kummer : envF ≅ envD` (IUT II Prop. 1.3) is the composite of `Model.frobEnvIso`, the change of
  cyclotome along `ι : μ_N(Y) ≃* μ`, and the identification of cohomologous theta cocycles
  (`hKummer`). The supporting lemmas are `kummer_sPi`, `kummer_inlE` and `kummer_e_right`.
- `envFInputs_eq_comap`: the intrinsic inputs are the preimages of `envDInputs`, because `kummer`
  preserves the `G`-coordinate definitionally.
- `kummer_respects`: `kummer` maps `envFInputs` onto `envDInputs`. It uses the surjectivity of
  `kummer`.
- `isCyc_envF_iff_envD`: `cyclotomicRigidity envF = cyclotomicRigidity envD ∘ kummer`.
- `isCyc_envF_iff`, `isCyc_envF_iff_kummerUnit`: the cyclotomic rigidity of `envF` sends
  `s⊓-Π_N(l)` to `δ(l) = kummerUnit(l)⁻¹` ([EtTh] Prop. 5.5, Lemma 5.9(v)). The proof uses
  `ι_delta_eq`, which is derived from `Model.deltaE_eq_of_kummer`.

Debts. None of the hypotheses are new:
- §2c debts: `hKummer` ([EtTh] Prop. 5.2(iii), MR18) and `FISlim` (`hPY`, MR13).
- Pre-existing hypotheses of `Model.frobEnvIso`: `hact`, `hKumF`, `hKumF'`.
- MR15 Layer-B hypotheses of `Env.cyclotomicRigidity_env`: `hG`, `hsurj`, `hL`, `hη13`.
- `Θ`, `T` and `η` are parameters:
  - `Θ` is not yet built on the genuine `tempFrobV`;
  - because of `hKummer`, `η := etaF Θ ι` is always admissible, so `envD` is not yet
    built group-theoretically from `Π_v`;
  - the projective system `M^Θ_*` over `N` is not built.
- Shell #25 (`MonoThetaKummer`, `LogLink/Thm311Rest.lean`) is not retired yet.

The diff has no `sorry`, `admit`, `axiom` or `native_decide`.

Validation: CI pull_request run 49091109707 (`lake build --wfail`) built
`Iut.EtaleTheta.Env.CycTransport`, `Iut.Multiradial.MonoTheta.Env` and `Iut.HodgeTheater.TempEnv`
with no errors or warnings. The job then reached the 320-minute limit on unrelated modules.

VERDICT: APPROVE 4de265ff0b87a10854c95f49ae4b4d6230c59e3c
