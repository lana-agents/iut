Independent review of lana-agents/iut PR #11 at e299525f96b8f0d6b7e642a620941969d0c3fad5

Scope: `git diff origin/main...pr11`. The files are `Iut.lean`, `Iut/Concrete/LocalConstruct/LocalField.lean` (new),
`Iut/Reconstruction/Thm19/CvLine.lean` and `Plans/MR9Plan.md`. When this review was written the base had moved to 8b8ab19 (#6, CI only).
The PR does not touch the workflow, so it has no conflict with #6.

## 1. Shells / trust escapes — none found
- No `sorry`, `admit`, `axiom` or `native_decide`. No new structure fields or hypothesis arguments.
- `instIsNonarchimedeanLocalFieldCompletionAt` is Mathlib's real class `IsNonarchimedeanLocalField`. It needs
  `IsValuativeTopology`, `LocallyCompactSpace` and `IsNontrivial`, and each is proved:
  - the topology is proved equal to the valuation topology via `ValueGroupWithZero.orderMonoidIso`;
  - local compactness comes from the existing `instProperSpaceCompletionAt` on main;
  - nontriviality comes from a uniformizer.
  It takes no hypothesis on `w`.
- `isTorallyKummerFaithful_completionAt` is `Fact.out`, through the pre-existing instance
  `fact_isTorallyKummerFaithful_localField`. That is a legitimate corollary. It is not true by definition.

## 2. Statements
- These match STATUS.md T3: an `IsNonarchimedeanLocalField` instance for `adicCompletion` of a number field at every
  finite place, and CvLine uses it at `Kv = completionAt k₀ w` with no Kummer-faithfulness parameter
  (`mKappaAt`, `mInfKappaAt`, `mInfKappaTimesAt`, `mKappaRatAt`).
- The `ValuativeRel` is `.ofValuation Valued.v`, and the topology is the completion's own uniform topology, so this is the
  intended local-field structure. This is the same pattern Mathlib uses for `ℚ_[p]`. Side effect: Mathlib's low-priority
  `Valued R (ValueGroupWithZero R)` helper instance now also applies to `completionAt`. `Valued.v` still resolves to the
  `ℤᵐ⁰` instance at default priority, and the whole downstream build succeeded, so I don't consider this a blocker.

## 3. Build
CI run 48956879672 (head e299525) completed the full build in time:
- `✔ Built Iut.Concrete.LocalConstruct.LocalField` and `✔ Built Iut`.
- The **only** failure is under `--wfail`:
  `warning: Iut/Reconstruction/Thm19/CvLine.lean:30:100: This line exceeds the 100 character limit`.
  The offending line is the module-doc line ``  `(F_mod)_v = completionAt k₀ w` at a finite place `w` of `k₀`, where torally Kummer-faithfulness is``.
  So CI is red and the PR cannot be merged as is.

## 4. PR description
The PR is titled "WIP" and says the full build "was not confirmed". CI has now confirmed that everything elaborates.
Once the lint fix is in, the title and body should drop WIP and say what is proved. The MR9Plan.md entry is accurate.

## 5. Conventions / duplication
No existing `ValuativeRel`/`IsNonarchimedeanLocalField` instance for `adicCompletion`/`completionAt` in Mathlib or the
pinned dependencies (grep). Naming and docstrings are consistent with the surrounding code. Minor (optional):
`instCompatibleCompletionAt` has no docstring.

## Required changes
1. Fix the line-length lint at `Iut/Reconstruction/Thm19/CvLine.lean:30` (rewrap the module docstring) so `lake build --wfail` passes, and get CI green.
2. Update the PR title and body: remove "WIP" and "not confirmed", and state what is proved (as in the MR9Plan.md entry).

VERDICT: CHANGES NEEDED
