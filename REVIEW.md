Independent review of lana-agents/iut PR #14 at 51b70cc882c2d4dc154eca293a6091d8644e85be

Scope: `git diff origin/main...pr14` against current main (15af01d) is 2 files, +233 lines:
`Iut.lean` (one import) and the new `Iut/Multiradial/PrimeStrip/PivBad.lean`.
(Against a stale `origin/main` the diff looks like 2.4k lines; those are already-merged commits.)

## 1. Shells and trust escapes: none
- No `sorry`, `admit`, `axiom` or `native_decide`. No new structure, Prop field or `def` of a Prop.
- No edits to `scripts/shell_lint_allowlist.txt`, ROADMAP, or the consumers
  (`Cor53Bij.lean`, `MonoAn.lean`, `VdashRes.lean` still take `PiToGQuotient` / `PivCountable`).
- The theorems are explicit reduction lemmas: their hypotheses are the remaining inputs, and the PR
  and file docstring say so. Nothing is presented as discharging a debt.

## 2. Statements
- `quotient_of_compact_lift`: f continuous, H Hausdorff topological group, P compact topological
  group, φ continuous, f∘φ surjective ⇒ f surjective and sends open subgroups to open subgroups.
  This is correct and not vacuous. The proof uses `isOpen_map_of_compactSpace` (PiToGGood) on
  φ⁻¹(U) plus `Subgroup.isOpen_mono`.
- `piToGQuotient_of_compact_lift`: the conclusion is exactly `PiToGQuotient D v` (Local.lean:274),
  the H3 definition. This is a correct reduction.
- `GaloisLimit.exists_ptGal_seq_of_cofinal`: from (gal), (dom) and a sequence of pointed objects
  that is cofinal for 𝒢-objects, it gets a sequence of pointed Galois objects dominating every
  pointed Galois object. The conclusion has the same shape as `tempCountable` / `hctbl`. The
  argument is right: dominate each Y n by a pointed Galois object, then align base points with the
  Galois automorphism.
- `tempHctbl_of_cofinal`, `tempCountable_of_cofinal` and `pivCountable_of_cofinal` conclude
  `hctbl`, `tempCountable X` (PivTemp.lean:91) and `PivCountable D v`. The hypothesis no longer
  needs base points to be compatible or objects to be Galois, so it is strictly weaker than
  the conclusion. This is a real (if modest) reduction, not a restatement.
- The hypotheses are satisfiable in principle (they are the expected inputs: a compact
  decomposition group, and countability of covers/models). Nothing is degenerate.

## 3. Build
CI run 49506543651 (Lean Action CI, `lake build --wfail`) on head 51b70cc: **success**.
Its log shows `✔ Built Iut.Multiradial.PrimeStrip.PivBad` and `Build completed successfully (12505 jobs)`.
I did not build locally.

## 4. PR description
It is accurate about what is proved and what remains. The only stale part is "Validation" ("Results
will be added below"). Replace it with the CI result above.

## 5. Conventions and duplication
- I found no duplicate in iut or tfg: `isOpen_map_of_compactSpace` is reused, not reproved, and
  tfg has no cofinal→PtGal lemma. Copyright header, module docstring and `TODO(MR20)` /
  `TODO(MR18)` comments follow repo conventions. The import is added to `Iut.lean` in sorted order.
- Minor and not blocking: `quotient_of_compact_lift` could live next to
  `isOpen_map_of_compactSpace` in `PiToGGood.lean`. That is fine as is.

## Suggested PR description summary (for the manager)
**Proved** (`PrimeStrip/PivBad.lean`, sorry-free):
- H3 reduced to a compact lift: `quotient_of_compact_lift`, `piToGQuotient_of_compact_lift`.
- `PivCountable` reduced to a cofinal sequence of pointed tempered objects:
  `GaloisLimit.exists_ptGal_seq_of_cofinal`, `tempHctbl_of_cofinal`, `tempCountable_of_cofinal`,
  `pivCountable_of_cofinal`.

**Remaining debts (unchanged, still arguments of the consumers):**
- H3 `PiToGQuotient D v` at v ∈ V^bad. It needs the compact lift: a change of base point for
  tfg's tempered fibre functors, and an orbifold (`H_L ≠ H`) version of `Kummer.galA`.
- `PivCountable D v`. It needs the cofinal sequence: countably many finite étale covers of
  X̲_v up to domination, and countably many semistable models of each.

**Validation:** CI run 49506543651 on 51b70cc passed (`lake build --wfail`, full build, PivBad ✔).

T6 in STATUS.md is **not** completed by this PR. It is a partial step.

VERDICT: APPROVE 51b70cc882c2d4dc154eca293a6091d8644e85be
