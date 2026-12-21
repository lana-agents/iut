Independent review of lana-agents/iut PR #34 at 1df045208b413eee411b0430050e5bad3fa34fee

Reviewer: independent orchestra agent. Diff reviewed: all of `git diff origin/main...1df0452` (6 files, +624/-4):
`Thm19/ConstStageKummer.lean` (new), `PrimeStrip/LocalConstKummer.lean` (new), `Iut.lean`, `ROADMAP.md`,
`Plans/MR9Plan.md`, `scripts/debts.txt`. As instructed, the authoritative status is the last commit message, not
the (stale) PR body.

## 1. Shells / trust escapes: none found
- The added lines contain no `sorry`, `admit`, `axiom` or `native_decide` (checked with grep).
- No new structure fields. The only new Prop-valued hypothesis is the named debt `LocalConstKummer` (+ `LocalConstKummerAt`).
  It is tracked in `scripts/debts.txt` and is only ever used as a hypothesis of reductions. `ConstStageConjEquivariant`
  and `KummerConstCompatConst` are generic predicates that appear as theorem hypotheses. They are the constant-stage
  restrictions of the existing `StageConjEquivariant`/`KummerConstCompat`. They are not debts.
- Nothing is true merely by definition and presented as a theorem. `localConstKummer_of_localNFConstKummer` and
  `localConstKummer_of_constStageMap` are short, but each applies a genuinely proved lemma
  (`constStageConjEquivariant_restrictConst`, `kummerConstCompatConst_restrictConst` (via `kummerNF_eq_ofG_const`),
  `constStageConjEquivariant_constStageMap`).

## 2. Statements
- **(1) Is the formal weakness genuine?** Yes. `localConstKummer_of_localNFConstKummer` restricts `H` to the constant
  stages (`restrictConst H := H ∘ ofG (constStage K)`). It proves both restricted properties. The content really
  is smaller, not just renamed:
  - `ConstStageConjEquivariant` quantifies only over the source stages `U_K`, where `StageConjEquivariant`
    quantifies over all stages `V`. That includes the stages removing non-NF points, which have no Belyi
    cuspidalisation over `k/Q_p`.
  - `H` is only a family `H_K` on the constant-stage groups, not a map of the whole colimit.
  - The σ-condition is the same condition evaluated through `H_K`.
  - The converse is not claimed. Correctly, the PR says only "formally weaker" and not "strictly weaker".
- **"H part proved canonically"**: `constStageMap αX ψ he χ hχ` together with `constStageConjEquivariant_constStageMap`
  is a real proof that uses `h1Congr_stageConj`, a constructed lift `a₂` and the normaliser argument
  `mem_fieldOf_conj_of_normalizes`. It takes no lift data. A precision for the wording "the H part is not an input":
  `localConstKummer_of_constStageMap` still takes `ψ`, `he` and an `αX`-equivariant `χ : Ẑ(1) ≃ₜ* Ẑ(1)` together with σ
  in its hypothesis. `ψ` is essentially forced by `αX`. The existence of `χ` (local cyclotomic synchronisation)
  is not proved in this PR. The debt `LocalConstKummer` itself still asks for `∃ H σ` coupled through
  `KummerConstCompatConst`. The docs phrase this correctly ("for some ψ and αX-equivariant χ"; "σ compatible with the
  canonical family suffices"), so this is not blocking. The σ part is correctly said to have **moved**, not shrunk.
- **(2) Do constant stages suffice?** Yes, and this is checked by the kernel, not just argued.
  `coe_galois_of_kummerConstCompatConst` is a full, self-contained proof that uses only `ConstStageConjEquivariant` and
  `KummerConstCompatConst`. It applies `hH` only at the stage `constStage (fieldOf N₁)` and `hσ` only at
  `fieldOf N₁`, and finishes with `ofG_stageConj_eq` and `kummerNF_injective`, like the original.
  `exists_qbarConj_of_kummerConstCompatConst` gives the `NFConj` shape. `localNFStageConj_of_localConstKummer` and
  `localNFStageConjAt_of_localConstKummerAt` close the path to `LocalNFStageConj(At)`, so nothing is lost.
- **(3) Non-vacuity and plausibility of `LocalConstKummer`.**
  - It cannot be satisfied trivially. With `H_K = 1`, `KummerConstCompatConst` would force `kummerNF(σ c) = 1` for
    every algebraic `c ∈ K^×`. That is impossible because `kummerNF` is injective (take `c = 2`). The same argument
    applies to `LocalNFConstKummer` (see the PR #32 review).
  - It is not stronger than anything already accepted: it is implied by `LocalNFConstKummer`, which was
    reviewed and accepted in wave 8.
  - The premise is word for word that of `LocalNFStageConj`/`LocalNFConstKummer`.
  - `LocalConstKummerAt` is `LocalConstKummer (pv D v) (Kv D v) D.orb.XKu.E`, the same pattern as
    `LocalNFConstKummerAt`.

## 3. Build
- **CI on the head 1df0452 is green**: "Lean Action CI" run 50767919589, `lake build --wfail`, "Build completed
  successfully (12566 jobs)". The log shows `✔ Built Iut.Reconstruction.Thm19.ConstStageKummer` and
  `✔ Built Iut.Multiradial.PrimeStrip.LocalConstKummer` with no warnings (and `--wfail` is set). The parent d498620 is also green
  (run 50766887678). The head commit only adds 2 lines to MR9Plan.md.
- **(4) Import order**: on the head I ran `lake exe mk_all --lib Iut --git --check` on Iut.lean with its 6-line
  header stripped. The result was "No update necessary" (exit 0), so both new imports are correctly placed.

## 4. Debts (counts exact)
- `scripts/shell_lint.sh --debts` on the head exits 0 with no "spread" and no "shrank" lines, so every recorded count
  is exact. The counts are LocalConstKummer 9, LocalConstKummerAt 4, LocalNFConstKummer 10, LocalNFConstKummerAt 4,
  LocalNFStageConj 12 and LocalNFStageConjAt 9, as the commit message says.
- The At alias has its own line. No other new def or abbrev wraps a debt (lesson from the PR #29 review). The new
  generic predicates are not debt aliases.
- Nothing is discharged, and the PR says so.

## 5. Description and docs
- The PR body is stale: it only announces the attack on `LocalNFConstKummer`. The last commit message is accurate,
  and so are ROADMAP.md (wave 9 entry), MR9Plan.md "Wave 9" and the debts.txt comment block. Replace the PR body
  with the summary below when merging.

## 6. Conventions / duplication (non-blocking nits)
- `piToGk_surjective_galois` (generic `X`) nearly duplicates `piToGk_surjective_curve` (ArithBridgeGk.lean, for
  `C.Xbar`) and `piToGk_surjective` (ConstGk.lean). It has the same one-line proof. Acceptable because the
  hypotheses differ, but it could be unified later.
- `mem_fieldOf_conj_of_normalizes` generalises `mem_fieldOf_conj` (normal subgroup), so it is not a duplicate.
- `set_option maxHeartbeats` uses carry explanatory comments, following the repo convention.

## Summary for the manager (usable as the final PR description)

**Wave 9 (MR9, `FieldLiftEtAlg` critical path): `LocalNFConstKummer` replaced by the formally weaker
`LocalConstKummer`. Its `H` part holds for a canonical family. Not discharged.**

The proof of the conjugation property (`coe_galois_of_kummerConstCompat`) uses the colimit map `H` only at the
constant stages `U_K` (`K/k` finite). `LocalNFConstKummer` asked for `H` on the whole colimit, equivariant at every
stage, including the stages removing non-NF points, which over `k/Q_p` have no Belyi cuspidalisation.

Proved (no sorry/axiom, no new structure fields):
- `Thm19/ConstStageKummer.lean` (generic, one curve over a torally Kummer-faithful `k`):
  - definitions `constStage`, `ConstStageMaps`, `ConstStageConjEquivariant`, `KummerConstCompatConst` (the hypotheses
    restricted to the constant stages);
  - `restrictConst`, `constStageConjEquivariant_restrictConst`, `kummerConstCompatConst_restrictConst` (the old
    hypotheses imply the new ones);
  - `coe_galois_of_kummerConstCompatConst`, `exists_qbarConj_of_kummerConstCompatConst` (the conjugation property
    from the weaker hypotheses);
  - `mem_fieldOf_conj_of_normalizes`, `piToGk_surjective_galois`;
  - the canonical family `constStageMap αX ψ χ` (`constH1Iso` followed by the class map of `U_{ψ(K)}`) and
    `constStageConjEquivariant_constStageMap`, for any `αX`-equivariant `χ`, via `h1Congr_stageConj`, with no lift
    data.
- `PrimeStrip/LocalConstKummer.lean`: new named debt `LocalConstKummer` (+ `LocalConstKummerAt`), together with
  - `localConstKummer_of_localNFConstKummer` (the new debt is formally weaker);
  - `localNFStageConj_of_localConstKummer`;
  - `localConstKummer_of_constStageMap` (σ compatible with the canonical family, for some `ψ` and some
    `αX`-equivariant `χ`, suffices);
  - the forms at `v`: `localNFStageConjAt_of_localConstKummerAt`, `localConstKummerAt_of_localNFConstKummerAt`.

Honest scope: the σ part (σ ∈ Aut(Q̄) compatible on Kummer classes of algebraic numbers at the constant stages, i.e.
local [AbsTopIII] Thm 1.9 (e) for the NF constants, the local `RecTripleIso` chain restricted to constants)
**moved** into `LocalConstKummer` and did not shrink. The existence of the `αX`-equivariant `χ` used by the canonical
family is not proved here. The converse `LocalNFStageConj → LocalConstKummer` is not proved.

Debts (`scripts/shell_lint.sh --debts` passes, counts exact):
- added: `LocalConstKummer` 9, `LocalConstKummerAt` 4;
- changed: `LocalNFConstKummer` 6 → 10 and `LocalNFConstKummerAt` 3 → 4 (no longer on the path to
  `LocalNFStageConj`); `LocalNFStageConj` 11 → 12 and `LocalNFStageConjAt` 8 → 9 (conclusions of the new
  reductions);
- discharged: none;
- still open: `LocalNFStageConj(At)`, `AutPreservesNFPoints(At)`, `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`,
  `TauLift`.

Docs: ROADMAP.md (wave 9), Plans/MR9Plan.md ("Wave 9"), scripts/debts.txt.
CI: `lake build --wfail` green on head 1df0452 (run 50767919589, 12566 jobs). `mk_all --check` passes.

VERDICT: APPROVE 1df045208b413eee411b0430050e5bad3fa34fee
