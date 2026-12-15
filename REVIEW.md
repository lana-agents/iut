Independent review of lana-agents/iut PR #17 at c43e9aa0dcf6ab20110d76bc36f8178318d79289

Second-round review (first round: branch `reviews/iut-pr17`, CHANGES NEEDED). Reviewed the whole
diff `origin/main...c43e9aa` (`Iut.lean`, `Iut/Multiradial/MonoTheta/Rigidity.lean`,
`Iut/Multiradial/LogLink/Local.lean`, `Iut/Multiradial/ROADMAP.md`), and the fix commits
`35c5675..c43e9aa` separately.

## Checks

1. **No shells or trust escapes: OK.** No `sorry`/`admit`/`axiom`/`native_decide` (grep);
   `scripts/audit_trust.sh` passes on c43e9aa. No new structure fields. Theorem hypotheses:
   - `hn` (`isNormalizedAt_mul_kummer_iff_cohomologous_mem`,
     `isNormalizedAt_etaF_mul_kummer_iff_cohomologous_mem`) is now an honest premise of an
     "if `η` is normalised, then ..." lemma. The lemmas no longer claim to be rigidity. That the
     genuine theta class satisfies `hn` is recorded as an open debt (`TODO(MR23)` comment above
     the section, module docstring "Debts", ROADMAP). It is not added to `scripts/debts.txt`;
     I accept that, because `hn` is a generic binder name and a whole-word grep ratchet on it
     would count unrelated code.
   - `hKummer`, `hact`, `hKumF`, `hKumF'` (from `Env.kummer`) and `hlift`, `FISlim`, the tower
     data (from `Env.discreteRigidity_env`) are threaded through. They are existing debts, not
     new ones.
2. **Statements: OK.**
   - `discreteRigidity_envF` / `frobSystem_isoModel`: genuine corollaries of
     `Env.discreteRigidity_env` ([EtTh] Cor 2.19(ii)) composed with the levelwise Kummer
     isomorphisms `kummerN`. `System.IsoModel` is a real compatibility statement (levelwise
     isos commuting with the transition maps), so the statements are not vacuous. That
     `frobSystem_isoModel` holds for arbitrary `γ` is correctly explained as a consequence of
     rigidity.
   - The normalisation lemmas are correctly labelled, in the module docstring, section header
     and each docstring, as "not `K^×`-multiple rigidity". The docstrings say they involve no
     environment and that `IsNormalizedAt` is not an isomorphism invariant of the environment.
     This addresses first-round item 1. In the fix commits the Lean code changes only by the
     two renames (`…_iff` → `…_iff_cohomologous_mem`) and the call site; everything else is
     comments. Nothing was weakened.
   - Citations: [EtTh] Cor 2.19(ii)/(iii) are now primary. IUT II Prop 1.5 is marked
     "tentatively", and IUT II Cor 1.12 matches ROADMAP §6.4 (l.212, l.618). This addresses
     item 2. I could not check the IUT II numbering myself: the IUT II text is not in the repo.
   - `Cohomologous.refl/symm/trans/mul/inv` are new. They do not duplicate existing lemmas
     (grep). Optional: move them next to `def Cohomologous` in `EtaleTheta/MonoTheta.lean`.
3. **Build: OK.** The "Lean Action CI" run on c43e9aa succeeded
   (https://github.com/lana-agents/iut/actions/runs/49576108037). I did not build locally.
   A merge with the current `main` (b832742) has no conflicts.
4. **`Local.lean` and audit edits: comment-only, OK.** `audit_trust.sh` rejects the whole-word
   token `constant`. Both `Local.lean` hunks rephrase "is constant there" as "is the same for
   all `P` there", once in the module docstring and once in the docstring of `logLinkField`.
   No code changed, and the meaning is unchanged.

## Problems found

A. **ROADMAP still contains the withdrawn rigidity claim.** The PR adds the note
   "MR23, step 2 (wave 2, T9b)" at `ROADMAP.md` l.970 (merged numbering). That note still says
   "constant multiple rigidity and discrete rigidity … (IUT II Prop. 1.4, 1.5 …)" and
   "Constant multiple (algebraic form): … `isNormalizedAt_mul_kummer_iff` …". The latter
   declaration no longer exists. The correction sub-bullet below it is accurate, but the PR
   introduces both bullets. The reviewed task requires no rigidity claim anywhere beyond what
   is proved, so the first note itself has to be correct. It is not history that must be kept.

B. **Named-debt ratchet (`scripts/debts.txt`, added on main by #15 after this PR branched).**
   On the merge of c43e9aa into main, `scripts/shell_lint.sh --debts` reports:
   `hKummer` 61 > 47 (+14, all in `Rigidity.lean`), `FISlim` 68 > 66 (+2). The spread is only
   the existing `Env.kummer` / `discreteRigidity_env` hypotheses being threaded through. I have
   reviewed it and accept it as justified, but the recorded maxima must be raised in the PR so
   that main's ratchet stays consistent. (`PivCountable` 35 > 29 also fails, but that comes
   from main itself (#14 after #15) and is not this PR's responsibility; the manager should
   fix it separately.)

## Summary for the PR description

- **Proved:** discrete rigidity of the Frobenius-like mono-theta environments, [EtTh]
  Cor 2.19(ii) (tentatively IUT II Prop 1.5). `kummerN : envF (Θ n) ≅ modelN n`;
  `discreteRigidity_envF`: every projective system levelwise isomorphic to `envF (Θ n)` is
  isomorphic to MR15's model system; `frobSystem γ` and `frobSystem_isoModel` (for any
  transition isomorphisms `γ`). Also `envDCongr`, and the `Cohomologous` equivalence and
  group lemmas.
- **Normalisation lemmas (not rigidity):** `evalRes`, `isCocycle_evalRes`,
  `cohomologous_evalRes`, `evalRes_mul_kummer`, `IsNormalizedAt`,
  `isNormalizedAt_iff_of_cohomologous`, `isNormalizedAt_mul_kummer_iff_cohomologous_mem`,
  `isNormalizedAt_etaF_iff`, `isNormalizedAt_etaF_mul_kummer_iff_cohomologous_mem`. These are
  group arithmetic on cocycles and involve no environment.
- **Remaining debts (`TODO(MR23)`):** `K^×`-multiple (constant multiple) rigidity, [EtTh]
  Cor 2.19(iii) / IUT II Cor 1.12, at the level of environments is **not proved**. Also open:
  the normalisation of the genuine theta class at the `√-1` points (hypothesis `hn`; [EtTh]
  Thm 1.10, link to `ThetaValues.normalized_iff`); `Kμ` = Kummer image of `μ_{2l}`;
  Frobenioid-constructed transition maps; `Θ` on `tempFrobV`; `envD` from `Π_v`. The inherited
  hypotheses `hKummer`/`hact`/`hKumF`/`hKumF'` and `hlift`/`FISlim` remain. Shell #25 remains.
- **Validation:** CI green at c43e9aa; `audit_trust.sh` passes; no sorry/axiom; `Local.lean`
  edits are comment-only.

## Required changes

1. Rewrite the ROADMAP note "MR23, step 2 (wave 2, T9b)" so that it claims only what is proved:
   discrete rigidity ([EtTh] Cor 2.19(ii), IUT II Prop 1.5 tentative) and the normalisation
   lemmas under their current names. Drop "constant multiple rigidity", "IUT II Prop. 1.4" and
   the stale name `isNormalizedAt_mul_kummer_iff`. Then fold the "review fixes" sub-bullet
   into it, or shorten that sub-bullet to the open debts.
2. Merge current `main` and raise `hKummer` to 61 and `FISlim` to 68 in `scripts/debts.txt`
   (or whatever `scripts/shell_lint.sh --debts` reports after the merge), so that this PR does
   not make the debt ratchet fail.

VERDICT: CHANGES NEEDED
