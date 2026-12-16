Independent review of lana-agents/iut PR #23 at 7910ca13e8d2551d3ed8b1937adca764068afda8

Reviewed diff: `git diff origin/main...7910ca1` (merge base e69516b). It touches 6 files, +529/−2:
`Iut/EtaleTheta/Env/Normalized.lean` (new), `Iut/Multiradial/MonoTheta/ConstMult.lean` (new),
`Iut.lean`, a TODO comment in `MonoTheta/Rigidity.lean`, an appended entry in ROADMAP Appendix C,
and `scripts/debts.txt`.

## Short answer to the manager's question

**MR23c did not prove constant multiple rigidity ([EtTh] Cor 2.19(iii)), and it did not discharge `hn`.**
The PR says so itself, but the "reduction of `hn`" is weaker than it sounds:

- **`hn` is moved, not gone.** The new env-level theorem `isNormalizedEnv_envD_mul_kummer_iff` still
  takes `hn` (now in the form `IsNormalizedEnv … (evalSplit …)`, which is equivalent to the old
  `IsNormalizedAt` by `isNormalizedEnv_envD_iff`). The lemmas in `Rigidity.lean`
  (`isNormalizedAt_mul_kummer_iff_cohomologous_mem`, `isNormalizedAt_etaF_mul_kummer_iff_cohomologous_mem`)
  still take `hn`, and nothing in the repository consumes the new results.
- **`hEvalKummer` is `hn` restated.** Take `Kμ = kum(μ_m)` and the multiple `η' = η·kum(Θ̈(i)⁻¹)`.
  Then `hn` for `η'` says `x^*η ~ kum(ζ·Θ̈(i))` for some `ζ ∈ μ_m`, and `hEvalKummer` is the case
  `ζ = 1`. So the "reduction" (`isNormalizedAt_mul_kummer_of_evalKummer`, `_rootOfUnity`,
  `_iff_of_evalKummer`) is two lines of coset algebra plus the field identity `normalized_iff`.
  Moreover `kum : Kˣ →* (Gk → μ)` is an arbitrary homomorphism (no Kummer property), `η`, `x` are
  abstract, and `i : Kˣ` is arbitrary with `Θ̈(i) ≠ 0`. There is **no** hypothesis `i ^ 2 = -1`, yet
  the docstrings and debts.txt call it "Prop 1.4(iii) at the `√-1` evaluation point". So
  `hEvalKummer` is not a classical theorem about genuine objects (ROADMAP, item 6 "Staging recommended": named classical theorems stated about genuine objects). It is an
  abstract input about an abstract cocycle. The real work is the link to `thetaClassTemp` (MR15
  Layer B), and this PR does not start it.
- **The rigidity is not stated at the level of environments in Mochizuki's sense.**
  `IsNormalizedEnv M inc pr Kμ E` takes the cyclotome `inc`, the augmentation `pr` and the
  evaluation splitting `E` as **extra data**. Invariance (`Iso.isNormalizedEnv_iff`) holds only when
  `E` is transported along the isomorphism. In `isNormalizedEnv_envD_mul_kummer_iff` the splitting is
  held fixed at `evalSplit x` for both `envD η` and `envD (η·κ)`. But `kummerIso` does not carry
  `evalSplit x` to `evalSplit x` (it twists it), so this theorem is `IsNormalizedAt` with an
  environment wrapper around it. At the level of environments alone, `isNormalizedEnv_kummerIso_iff`
  shows that every `K^×`-multiple is normalised at *some* transported splitting. So the
  environment does not detect the constant multiple until `E` is built from `M`
  ([EtTh] Prop 1.8 / Cor 2.19(iii)). The PR is candid that this is open and does not label its
  theorems "Cor 2.19(iii)", which is correct.

## 1. Shells and trust escapes

- No `sorry`, `admit`, `axiom` or `native_decide` in the diff (grep).
- No new structure fields. New theorem-argument hypotheses: `hn` (kept), `hEvalKummer` (new,
  recorded in debts.txt with max 13), `hKummer` (pass-through of `kummer`; debts max 61 → **71**).
- Nothing is true by definition and then presented as a deep theorem, except that
  `isNormalizedEnv_envD_iff` is a one-line wrapper of `isNormalizedEnv_modelEnv_iff` (fine, and it is
  documented as a bridge).
- The mathematics I checked is correct. `IsNormalizedEnv` is a sensible definition.
  `isNormalizedEnv_modelEnv_iff` really characterises it for model environments (both directions,
  via `mem_thetaSubgroups_iff`, with the `κ ↦ κ⁻¹` bookkeeping). `kummer_map_evalSplitF` and
  `isNormalizedEnv_envF_iff` transport correctly along `kummer` with the compatibilities `kummer_inlE`
  and `kummer_e_right`.

## 2. Are the statements faithful?

- `Normalized.lean`: faithful as a *definition plus invariance lemma*. Not vacuous: the
  model-environment iff makes it non-degenerate.
- `isNormalizedEnv_envD_mul_kummer_iff` / `_unique`: correct, but they are cocycle statements
  (see above). The file title "Constant multiple rigidity for mono-theta environments with an
  evaluation splitting" and the docstring "Constant multiple rigidity for `envD` with a fixed
  evaluation splitting" oversell them. "towards" is used in the docstring, which helps.
- `isNormalizedAt_mul_kummer_iff_of_evalKummer` is labelled "constant multiple rigidity on the
  level of cocycles". That is a paper-result label for what is coset algebra under a hypothesis
  that is essentially the conclusion. This is the mislabelling pattern the programme wants to avoid.
- `hEvalKummer` / `isNormalizedAt_mul_kummer_of_evalKummer` say "[EtTh] Prop 1.4(iii) at
  `i = √-1`" and "`hn` for the normalised theta class (from Prop 1.4(iii) and Thm 1.10)". But
  `i` is unconstrained and `η`, `kum` are abstract, so neither Prop 1.4(iii) nor Thm 1.10 is used.

## 3. Build

- PR CI run 49718216887 on 7910ca1: **success** (`lake build --wfail`, "Build completed
  successfully (12515 jobs)", ✔ `Iut.EtaleTheta.Env.Normalized`, ✔ `Iut.Multiradial.MonoTheta.ConstMult`,
  no Lean warnings).
- `scripts/shell_lint.sh --debts` passes on the PR head.
- **The PR does not merge cleanly into current main (104e940, after #22):**
  `git merge-tree` reports conflicts in `scripts/debts.txt` and `Iut/Multiradial/ROADMAP.md`. Both are
  append-region text conflicts and should be trivial to resolve. The PR has not been built on top of
  #22 (cj pin fead165), but the touched modules do not import anything #22 changed in an obvious way.

## 4. PR description accuracy

- Mostly accurate and candid about what remains. Inaccuracies:
  - It says the `hKummer` max goes from 61 to **70**. The head commit sets **71**.
  - "reduces `hn` to [EtTh] Prop. 1.4(iii)" overstates it (see above: the hypothesis is `hn` for
    the specific multiple, about an abstract cocycle and an arbitrary `kum`, at an arbitrary `i`).
  - "Validation: ConstMult … validated by this PR's CI": CI did pass (see §3).

## 5. Conventions and duplication

- No duplicates found (`prY`, `evalSplit`, `inl_mul_mk_mul_inl_inv`, `twistY_inlY` are new and do
  not exist in `Env/Model.lean` or `Rigidity.lean`). ROADMAP entry is append-only. Naming and style
  match the surrounding files.

## Accurate summary

- **Proved:** the definition `IsNormalizedEnv` (normalisation of the theta datum at a *given*
  evaluation splitting) and its invariance under `inc`/`pr`-compatible isomorphisms with
  transported splitting; its characterisation for model environments / `envD` at `s^alg(x(G_K))`
  (= `IsNormalizedAt`); compatibility with `kummerIso`; the Frobenius-side splitting
  `s⊓-Π_N(x(G_K))`, its image under `kummer`, and `envF`-normalisation ⇔ `IsNormalizedAt η`
  (under `hKummer`). Also: the normalised `K^×`-multiples at a fixed splitting form at most one
  `Kμ`-coset (unconditional), and exactly one under `hn`. Under `hEvalKummer`, the multiples
  `η·kum(ζ·Θ̈(i)⁻¹)` are normalised for `Kμ = kum(μ_m)`.
- **Remaining:** [EtTh] Cor 2.19(iii) / IUT II Cor 1.12 itself (construct the evaluation
  splitting from the environment, Prop 1.8); `hn` (still a hypothesis; `hEvalKummer` is an
  equivalent-strength restatement for abstract `η`, `kum`, `i`); the link to the genuine class
  `thetaClassTemp` (MR15 Layer B); `Kμ` = Kummer image of `μ_{2l}` for a genuine Kummer map; shell #25.
- **Validation:** CI green on 7910ca1; debts lint passes; conflicts with current main.

## Required changes

1. Rebase on current `main` (104e940), resolve the conflicts in `scripts/debts.txt` and
   `Iut/Multiradial/ROADMAP.md`, and re-run CI and `scripts/shell_lint.sh --debts`.
2. Fix the labels:
   - Drop "constant multiple rigidity on the level of cocycles" from
     `isNormalizedAt_mul_kummer_iff_of_evalKummer`.
   - Make `hEvalKummer` and its uses faithful to "at `√-1`". Either add a hypothesis
     `i ^ 2 = -1` or remove the `√-1` / "Prop 1.4(iii)" / "Thm 1.10" attribution from the docstrings of
     `hEvalKummer` and `isNormalizedAt_mul_kummer_of_evalKummer`, and from the debts.txt line.
   - Retitle `ConstMult.lean` (e.g. "Normalised constant multiples at a fixed evaluation
     splitting") so that it does not claim constant multiple rigidity.
3. State honestly, in the ROADMAP Appendix C entry and in the `TODO(MR23)` comments of `Rigidity.lean` and
   `ConstMult.lean`, that `hn` is **not** discharged. `hEvalKummer` is `hn` for the multiple
   `η·kum(Θ̈(i)⁻¹)` up to `μ_m`, for an abstract `η` and an arbitrary homomorphism `kum`.
   Discharging it needs MR15 Layer B (a genuine Kummer map and `thetaClassTemp`).

VERDICT: CHANGES NEEDED
