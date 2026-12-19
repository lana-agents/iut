Independent review of lana-agents/iut PR #24 at e47c12c47a7bdaa6b419a521ebaf05777d621bab

Reviewer: independent agent (orchestra#1643). Diff reviewed: `git diff origin/main...e47c12c` after
`git fetch origin main` (9 files, +1136/−7: FibreIso, BasePoint, GenuineRep, PivBadTransfer,
PivBadH3 (new), PivBad (docs only), Iut.lean, ROADMAP Appendix C (append only), scripts/debts.txt).

## Answer to the manager's question: which T6c debts are discharged?

**Neither.**

- **H3 at V^bad (`PiToGQuotient D v`, `v ∈ V^bad`)**: still not proved. It is *reduced*.
  `piToGQuotient_of_pivCountable (hv) (hc : PivCountable D v) (hs : PivGalSurj D v)
  (hr : PivRatPoint D v) : PiToGQuotient D v`. Two **new** hypotheses (`PivGalSurj`,
  `PivRatPoint`) are introduced and registered as debts. The PR body says this correctly ("reduced, not discharged").
- **`PivCountable`**: untouched, not discharged. It is now consumed by one more theorem.
- **`scripts/debts.txt` counts did not drop.** `PivCountable` was **raised** 35 → 45. New entries:
  `GalFibreSurj 13` (MR13), `PivGalSurj 8` (MR13), `PivRatPoint 9` (MR20).
  `scripts/shell_lint.sh --debts` passes locally on the PR head.

The real progress is the change of base point for tfg's tempered fibre functors (built for real;
see below), and the correction that `X̲_v` has `pm = false` (`Xv_pm`, already on main), so the
"orbifold `Kummer.galA`" half of the old debt was never needed (`DGv_HL : … := rfl`). That is a
correct observation, not a result "true by definition presented as a theorem": it is labelled a
`lemma` and documented as holding by definition.

## 1. Shells / trust escapes

- No `sorry`, `admit`, `axiom` or `native_decide` in the diff.
- `set_option synthInstance.maxHeartbeats 200000 in` on `tempQuotient_of_ratPoint`, with a comment.
  `set_option linter.unusedSectionVars false` is file-wide in BasePoint.lean. Both are cosmetic.
- Hypotheses standing in for proofs: `PivGalSurj` / `GalFibreSurj` and `PivRatPoint` are `def … : Prop`
  inputs taken as theorem arguments. They are listed in debts.txt with `TODO(MR13)`/`TODO(MR20)` and
  stated as inputs in the PR body and ROADMAP note. That matches the project's debt-ratchet convention.
  I checked that they are not degenerate or false:
  - `GalFibreSurj O R A Ω`: every morphism between two `galO` objects (tfg's orbifold Galois objects,
    which by `galClassO` are connected: connected `Z`, connected `B`, universal covering) is
    surjective on `tempFibre V` for every base point `V`. This is the standard fact that a map between
    connected (Galois) tempered coverings is surjective on fibres. It is true mathematically and is a
    natural MR13 input. It does not trivialise the conclusion.
  - `PivRatPoint D v := Nonempty (RatPoint (DGv D v))`. cj's `RatPoint` is a place of `Ω` containing `k`
    with rational residues on the function field of the proper curve. Cusps are explicitly allowed, so
    a point over the origin of `E_v/M` (a `K_v`-rational point) gives one. This is satisfiable and is
    correctly attributed to MR20.
- `PivCountable` enters only through `hctbl_of_pivCountable`, which just transports along
  `Xv_pm` (`cases`/`subst`). There is no hidden strengthening.

## 2. Statements

- `piToGQuotient_of_pivCountable` concludes exactly `PiToGQuotient D v`, the H3 predicate of PR #14
  (PivBad.lean unchanged apart from docs), at `v ∈ D.VBad` (`rw [if_pos hv]`). It is faithful.
- `tempQuotient_of_ratPoint` (generic Galois data, `H_L = H`): it chooses `V' ≤ A`, gets
  `tempFibre V ≅ tempFibre V'` (`exists_tempFibre_iso`), uses tfg's compact lift `Kummer.galA` at `V'`
  with `piToGk_galA_surjective`, and transports by `quotient_of_conj`. The proof is genuine and the
  statement is the natural one.
- `FibreIso.lean` (formal): `IsRigidTo`, `IsCompatibleTo`, `natIsoOfCompatible`,
  `exists_compatibleTo` (chain construction from a dominating sequence), `exists_natIso`, `conjEquiv`,
  `restrict_conjEquiv`. These are real constructions. Nothing in tfg/pi1 duplicates them (grep for
  `IsRigidTo`/`conjEquiv` is empty).
- `BasePoint.lean`: `fibreMap_eq_of_preMap_eq₂` / `fibreMap_eq_of_eq₂` / `isRigidTo_galClassO`
  re-run tfg's rigidity proof with the conclusion at a second base point. `nonempty_fibre_galClassO`
  and `exists_tempFibre_iso` are proved. `temperedToEtale_conjEquiv` is correct up to an inner automorphism.
- `quotient_of_ker`, `quotient_of_conj`, `GenuineRep.*` (representatives through `HEq`/`cast_heq`
  instead of definitional unfolding) and `piToGX_piEquivGenuine_eq_one` are honest lemmas.
- No lemma is labelled with a result it does not prove. "H3 at V^bad from PivCountable" is always
  qualified with "and PivGalSurj, PivRatPoint".

## 3. Build

PR CI run 50526299034 (event `pull_request`, headSha `e47c12c…`) is **success**. The log shows
`✔ Built` for FibreIso, PivBad, GenuineRep, BasePoint, PivBadTransfer and PivBadH3, and then
`Build completed successfully (12528 jobs)` under `lake build --wfail`. I did not build locally.

## 4. PR description

The content is accurate about what is proved and what remains. One section is **stale**: "Validation:
Nothing has been compiled yet". Replace it with the CI result. The title omits the two new inputs.
Suggested replacement summary for the merged description:

> **Proved:** change of base point for tfg's tempered fibre functors (`FibreIso.lean` formal criterion,
> `BasePoint.lean`: cross-base-point rigidity of `OrbGal.obj`, `exists_tempFibre_iso` given `hctbl`
> and `GalFibreSurj`); `tempQuotient_of_ratPoint`; comparison of iut's `piToG` with tfg's
> `piToGk ∘ tempToPi` (`GenuineRep`, `PivBadH3`); **`piToGQuotient_of_pivCountable`: H3 at `v ∈ V^bad`
> from `PivCountable D v`, `PivGalSurj D v`, `PivRatPoint D v`**. `X̲_v` is a curve (`pm = false`),
> so there is no orbifold case.
> **Remaining (not discharged):** H3 at V^bad itself. Its inputs are `PivCountable` (MR18, unchanged),
> `GalFibreSurj`/`PivGalSurj` (MR13, new: morphisms between connected Galois tempered objects are
> surjective on fibres) and `PivRatPoint` (MR20, new: a place over a `K_v`-rational point of `X̲_v`).
> debts.txt: PivCountable 35→45, new GalFibreSurj 13, PivGalSurj 8, PivRatPoint 9. No debt count decreased.
> **Validation:** CI run 50526299034 green at e47c12c (`lake build --wfail`, all six touched/new
> PrimeStrip modules built); `shell_lint.sh --debts` passes.

## 5. Conventions

Copyright headers, module docstrings, namespaces and `Iut.lean` imports are sorted (mk_all check in
CI). ROADMAP is append only. Minor and not blocking: the file-wide `linter.unusedSectionVars false`
in BasePoint.lean; the namespace `Iut.Multiradial.PrimeStrip.GaloisLimit` shadows tfg's
`TemperedFundamentalGroups.GaloisLimit`, which is opened alongside it (it works, but could confuse).

## Verdict

The PR is an honest, compiled reduction. It introduces no shells. The new inputs are precise,
satisfiable and registered as debts, and the description labels the result correctly as a reduction.
Approve, on the condition that the manager uses the corrected Validation/summary above. Neither T6c
debt is discharged, and the debt counts went up, not down.

VERDICT: APPROVE e47c12c47a7bdaa6b419a521ebaf05777d621bab
