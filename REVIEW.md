# Review of lana-agents/iut PR #17, round 3 (wave 2, T9b)

Reviewed: `git diff c43e9aa 65f0c29fbf4b861a4ea03b149b9fb538f2e2a296`.

## Scope check
- `65f0c29` has parent `69aec0c`, a merge of `upstream/main` (b832742) into `c43e9aa`.
- The merge brings in only main's files (PivBad, Belyi, shell_lint, etc.).
- `git diff c43e9aa 69aec0c` touches no PR file except `ROADMAP.md` and `debts.txt`, which are merged text.
- `git diff 69aec0c 65f0c29` (the fix commit) touches exactly two files: `Iut/Multiradial/ROADMAP.md` and `scripts/debts.txt`.
- `Rigidity.lean`, `Local.lean` and `Iut.lean` are byte-identical to `c43e9aa` (empty diff under `MonoTheta/` and `LogLink/`). No Lean source changed.

## Requirement 1: ROADMAP note
The T9b note is rewritten as one entry. The stacked "review fixes" correction is gone. I checked each item:
- **Discrete rigidity** is claimed as proved, citing [EtTh] Cor 2.19(ii). IUT II Prop 1.5 appears only as "tentative numbering". The declarations are `kummerN`, `discreteRigidity_envF`, `frobSystem`, `frobSystem_isoModel` and `envDCongr`.
- **Normalisation lemmas** are listed under their current names: `evalRes`, `IsNormalizedAt`, `isNormalizedAt_mul_kummer_iff_cohomologous_mem`, `isNormalizedAt_etaF_iff`, `isNormalizedAt_etaF_mul_kummer_iff_cohomologous_mem`. The note says explicitly that they are **not** rigidity and involve no environment.
- **Constant multiple rigidity** appears only as an open debt (Cor 2.19(iii), IUT II Cor 1.12 per §6.4).
- "IUT II Prop 1.4" does not appear. The stale name `isNormalizedAt_mul_kummer_iff` does not appear. The grep for "constant multiple rigidity" finds it only in the open-debt list.
- The debts list is sensible: `hn` and `ThetaValues.normalized_iff`, `Kμ` = Kummer image of `μ_{2l}`, transition maps, `tempFrobV`, shell #25.

Met.

## Requirement 2: debts
- `scripts/shell_lint.sh --debts` at `65f0c29` prints "named debts checked" and passes.
- The same run at main (b832742) **fails**: "debt PivCountable spread: 35 lines > recorded 29".

Raised maxima, compared with the actual counts:

| Debt | Old max | New max | Actual on main | Actual at head | Source of the increase |
|---|---|---|---|---|---|
| `FISlim` | 66 | 68 | 66 | 68 | `Rigidity.lean`, 2 lines. One is a doc line naming the `Env.discreteRigidity_env` tower data. The other is the argument `(hPY : Envelope.FISlim PY)` of `discreteRigidity_envF`. Both pass the existing hypothesis through. |
| `hKummer` | 47 | 61 | 47 | 61 | `Rigidity.lean`, 14 lines. These are the `hKummer` arguments of the normalisation transfer lemmas and the `∀ n` form in the discrete rigidity statements, all passed through. |
| `PivCountable` | 29 | 35 | 35 | 35 | **Not from this PR.** `Rigidity.lean` has 0 uses. The 6 extra lines are in `PrimeStrip/PivBad.lean`, which came in with main's #14. |

Each maximum equals the actual count, so there is no slack. No new debt identifiers were added. There are no `sorry` or `axiom` in `Rigidity.lean`.

Note for the PR description: the `PivCountable` change repairs a ratchet that main left red after #14. It is not a pass-through by T9b. It is harmless, since T9b adds no `PivCountable` uses, but it should be disclosed as such.

## Verdict reasoning
Both requested changes are made honestly, the diff is exactly merge plus those two edits, and nothing else changed.

## Summary of the whole PR, for the PR description
**Proved** (`Iut/Multiradial/MonoTheta/Rigidity.lean`, imported from `Iut.lean`):
- Discrete rigidity for the Frobenius-like mono-theta environments ([EtTh] Cor 2.19(ii); IUT II Prop 1.5, tentative numbering): `kummerN : envF (Θ n) ≅ modelN n`, `discreteRigidity_envF`, `frobSystem` / `frobSystem_isoModel`, and `envDCongr` with the `Cohomologous` equivalence and group lemmas.
- Normalisation lemmas, which are **not** rigidity: `evalRes`, `IsNormalizedAt`, `isNormalizedAt_mul_kummer_iff_cohomologous_mem`, `isNormalizedAt_etaF_iff`, `isNormalizedAt_etaF_mul_kummer_iff_cohomologous_mem`.
- A wording-only change in `LogLink/Local.lean` docs ("constant" → "the same for all `P`").

**Remaining** (`TODO(MR23)`):
- Constant multiple rigidity at the level of environments ([EtTh] Cor 2.19(iii); IUT II Cor 1.12 per §6.4).
- Normalisation of the genuine theta class at the `√-1` points (hypothesis `hn`; link to `ThetaValues.normalized_iff`).
- `Kμ` = Kummer image of `μ_{2l}`.
- Frobenioid-constructed transition maps, `Θ` on `tempFrobV`, `envD` from `Π_v`.
- Shell #25 remains.
- No new hypotheses beyond the existing `hKummer` (levelwise), `hlift` and the tower data of `Env.discreteRigidity_env` (including `FISlim`).

**Validation:**
- CI is green at `65f0c29`.
- `scripts/shell_lint.sh --debts` passes at the head. I ran it.
- I did not rebuild Lean myself; I relied on CI.
- Debts maxima: `FISlim` 68, `hKummer` 61, `PivCountable` 35. Only the first two come from this PR.

VERDICT: APPROVE 65f0c29fbf4b861a4ea03b149b9fb538f2e2a296
