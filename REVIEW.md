Independent review of lana-agents/iut PR #26 at 237ed18858faa7cbf34809e6dc4c28827cab099c

Scope: `git diff origin/main...237ed18` (merge base 104e940): two commits (439029e WIP, 237ed18),
6 files: new `Iut/Multiradial/PrimeStrip/QbarContinuity.lean` (765 lines), `PrimeStrip/FieldLiftNF.lean`
(+71/-6), `Iut.lean` import, ROADMAP Appendix C entry, `Plans/MR9Plan.md` "Wave 3b", `scripts/debts.txt`.
(The PR conflicts with current main; ignored per instructions.)

## 1. Shells / trust escapes — none found
- No `sorry`, `admit`, `axiom`, `native_decide` or `set_option` added in the diff.
- No new structure fields or theorem hypotheses standing in for proofs. The only new `Prop` definitions are
  `FieldLiftAlgOf` and `FieldLiftEtAlg`. They are open statements, not assumed anywhere. `FieldLiftEtAlg` is
  recorded as a debt (`FieldLiftEtAlg 4` in `scripts/debts.txt`).
- The external input `TemperedFundamentalGroups.eq_of_isHenselianDVR'` (tfg `Setup/Schmidt.lean` at the pinned
  `beadadc`) is a real proof. It derives from `eq_of_isHenselianDVR` and `isSepClosed_of_isHenselianDVR_of_ne`,
  and the file has no `sorry`/`axiom`.
- Nothing is true merely by definition. `continuous_of_preserves_fixed` is a genuine argument:
  - `O_F` = unit ball of `F = Q̄^{G_L}` is a DVR and henselian (both proved in the file).
  - Schmidt then gives `τ₀(O_F) = O_F`.
  - Integrality over `O_F` (`exists_monic_root`) then gives `τ₀(O_{Q̄}) ⊆ O_{Q̄}`.
  - Hence the Lipschitz bound `‖τ₀ x‖ ≤ p‖x‖` and `continuous_of_bound`.
- `preserves_fixed_of_compat` is proved directly from the compatibility hypothesis, `π` surjective and `σ` surjective.

## 2. Statements
- `FieldLiftAlgOf π` is exactly `FieldLiftNFOf π` with the `Continuous τ₀` conjunct dropped. So
  `fieldLiftNFOf_iff_fieldLiftAlgOf` (`π` surjective, `[FiniteDimensional ℚ_p L]`) is a non-trivial
  equivalence: the backward direction is the automatic-continuity theorem.
- `fieldLiftEt_iff_fieldLiftEtAlg` holds at every `v`, with no extra hypothesis. Surjectivity comes from
  `piToGX_surjective`, and finiteness of `K_v/ℚ_p` from `LocalConstruct.finite_padicAlgebra` and `eL`.
- The mathematics is sound. `F = Q̄ ∩ L` is the algebraic part of a finite extension of `Q_p`, so it is
  henselian and discretely valued and not separably closed, which is what F. K. Schmidt's theorem needs.
- Citing [AbsTopIII] Cor 1.10 (h) for the continuity part is fair. The docstrings call the result "continuity
  is automatic" / step (d), and do not claim Cor 1.10 (h) in full.

## 3. Build
- CI run 50518584132 at 237ed18 is green.
- It is a full `lake build --wfail`, which ended with "Build completed successfully (12520 jobs)", not a timeout.
- `QbarContinuity` (40s) and `FieldLiftNF` (14s) were built in that run.
- Locally, `scripts/shell_lint.sh --debts` passes on the PR head.

## 4. PR description / honesty
- The description is accurate. It states plainly that **`FieldLift`, `PFixedLift`, `TauLift` and
  `TempAutExtends` are NOT discharged**.
- The open input moves from `FieldLiftEt` to the equivalent field statement without continuity,
  `FieldLiftEtAlg`, and this holds at all `v`.
- At `V^bad`, `TempAutExtends` is still needed. The PR's note that tfg `beadadc` has no
  profinite-completion/density statement for `temperedToEtale` is an honest record of a blocker, not a claim.
- ROADMAP, MR9Plan and debts.txt match the code. No reduction is presented as a proof.

Suggested accurate summary for the PR description:
- **Proved:**
  - Step (d) of the MR9 Wave 3 plan: a field automorphism of `Q̄ ⊆ Q̄_p` that preserves `Q̄^{G_L}`
    (`L/Q_p` finite) is continuous (`continuous_of_preserves_fixed`, via F. K. Schmidt for the henselian DVR `O_F`).
  - Compatibility with `Aut(P)` along `P ↠ G_L` forces that preservation (`preserves_fixed_of_compat`).
  - Hence `FieldLiftNFOf π ↔ FieldLiftAlgOf π` for surjective `π`, and `FieldLiftEt D v ↔ FieldLiftEtAlg D v` at every `v`.
- **Remaining:**
  - `FieldLiftEtAlg D v` (steps (a)–(c): bridge to `arithmeticExt` over `K_v`, NF-points to NF-points,
    local `RecTripleIso`).
  - `TempAutExtends (Xv D v)` at `V^bad` (needs a tfg profinite-completion statement first).
  - Consequently `FieldLift`/`PFixedLift`/`TauLift` stay open at every `v`.
- **Validation:** CI full `lake build --wfail` green at 237ed18; `shell_lint.sh --debts` passes; no new sorry/axioms.

## 5. Conventions / duplication (non-blocking nits)
- The module docstring of `QbarContinuity.lean` lists `FieldLiftAlgOf` and `fieldLiftNFOf_of_fieldLiftAlgOf`
  as if they were in that file. They are defined in `FieldLiftNF.lean`, so the docstring should point there.
- `unitBall`, `henselianLocalRing_of_ringEquiv` and `eval_map_apply'` are small general helpers in the
  `Iut.Multiradial.PrimeStrip` namespace. Mathlib has related API (e.g. `Valued.integer`,
  `eval₂_at_apply`), but none is a direct duplicate in this form. They could later be moved to a general
  location. Not blocking.

VERDICT: APPROVE 237ed18858faa7cbf34809e6dc4c28827cab099c
