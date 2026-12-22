Independent review of lana-agents/iut PR #45 at c601149b46ebabc3cea8267baee6b37a538a0e89

Scope: `git diff origin/mr30-phase1-plan...c601149` (6 files, +838/−118):
`PrimeStrip/ArcLogShell.lean` (new, 682 lines), `PrimeStrip/VdashGroupoid.lean` (new, moved from
`Main.lean`), `Main.lean` (groupoid section removed, import added), `Iut.lean` (2 imports),
`ROADMAP.md` (1 status line), `Plans/MR30Phase1.md` (WP-A2 status). I read every line of the Lean diff.
The final status is taken from the last commit message (c601149).

## 1. Shells / trust escapes: none found
- No `sorry`, `admit`, `axiom`, `native_decide` in the added lines (grep of the diff).
- No hypotheses: no structure carries a Prop field standing for a theorem. `OneParam` has the fields
  `continuous` and `map_add`; these define "continuous homomorphism ℝ → Mˣ" and do not assert a result.
  The theorems take no extra hypotheses beyond their real mathematical premises: `map_eq_neg_of_conj`
  takes `he`, which identifies `e` as conjugation.
- No new debts. `scripts/shell_lint.sh --debts` passes: "named debts checked against scripts/debts.txt".
  debts.txt is untouched.
- Nothing is "true by definition" and presented as a theorem. The key results are real proofs:
  - `circleHom_eq_exp_mul`: covering lift plus additivity from uniqueness of lifts, then
    `map_real_smul`;
  - `csInf_periods_circleExp`;
  - `OneParam.map_eq_or`: every continuous automorphism of `O^▷_ℂ` acts on `S¹` as `u^{±1}`. The proof
    shows k ∈ ℤ, k ≠ 0 by injectivity, and k = ±1;
  - `logShellMap_eq_or`, which transports this to any `TM^⊢` object through `iso_orhd`.
  `arcLogShell_ofThetaData` is a `def` (an `Equiv`), not a theorem. It is `equivClosedBall` because the
  arc constituent of `ofThetaData` is the model, and the file says this openly.
- Genuine construction (ROADMAP §1.3 L1–L3): the log-shell is computed from the `TM^⊢` constituent `C`
  alone, as the closed π-disc in `ℝ × OneParam C` with the intrinsic norm `2π / least period`. It uses no
  user-supplied data and no stand-in. The functor `arcLogShellFunctor D v : DVdashStrip D ⥤ Type` acts
  through the `TM^⊢` component of strip isomorphisms.

## 2. Statements: faithful, with deviations honestly flagged
- This matches plan §4 WP-A2: "the closed unit disc / radius-π region and its ℤ/2-action". On the model
  the shell is the closed π-disc of ℂ (`equivClosedBall`), and the involution is complex conjugation
  (`conj_equivClosedBall`).
- `TM^⊢` automorphisms act through ℤ/2, and both cases occur (`logShellMap_tmIsoOfConj`). The result is
  neither vacuous nor degenerate. The ℤ/2 acts as `Multiplicative (ZMod 2)`, exactly the `V^arc` factor of
  `IsmAll` in `Main.lean`.
- Deviations, stated in the module docstring, the ROADMAP line and the commit message (non-blocking,
  marked **(verify)** against [AbsTopIII] Prop 5.8 (v)):
  (a) The radial line is an abstract `ℝ`. It does not use the ray `C→`. The justification is sound: the
      radial rescalings `z ↦ (z/|z|)|z|^λ` are automorphisms of `(O^▷_ℂ, (0,1])`, so `log` of the ray has
      no intrinsic scale. As a consequence, the radial coordinate carries no information from the strip.
  (b) Only the ℤ/2 coming from automorphisms is an action. The radial sign of `LogLink.ArchPolyIso` is
      not one.
  Someone with the paper should confirm whether Prop 5.8 (v) / Thm 3.11 (Ind2) at `V^arc` is ℤ/2 or
  (ℤ/2)². If it is (ℤ/2)², the issue lies in `IsmAll` (merged in #38), not in this PR.
- Minor, harmless: for a general monoid with an aperiodic one-parameter subgroup, `angNorm = 2π/sInf ∅ = 0`.
  This never happens for a `TM^⊢` object, since `M ≅ O^▷_ℂ`.

## 3. Build
- CI on c601149: check run `build` **completed / success**
  (https://github.com/lana-agents/iut/actions/runs/50937744160). The log shows
  `✔ Built Iut.Multiradial.PrimeStrip.VdashGroupoid`, `✔ Built Iut.Multiradial.Main`,
  `✔ Built Iut.Multiradial.PrimeStrip.ArcLogShell`, "Build completed successfully".
- `scripts/check_root_imports.sh` passes on the PR tree ("No update necessary" ×2). The PR predates #41,
  so I ran main's copy of the script; the root import order is sorted.
- Line lengths are ≤ 100 in both new files (checked with python).
- I did not build locally; CI is green and authoritative.

## 4. Description / status
The last commit message correctly lists what is constructed and proved, the absence of debts, and the
deviations. Two claims in it are stale:
- "the CI result on this head is checked after the push": CI is green.
- The ROADMAP/plan line counts ("about 650", "~670" lines) are approximate; the file has 682 lines.

## 5. Conventions / duplication
- No duplicate declarations found. A grep for `OneParam`, `circleUnit`, `unitCircle`, automorphisms of
  `orhdC` and the `isCoveringMap_exp` lift found no prior equivalent; `ArcRigid.lean` deals with arcs and
  Frobenioid rigidity, which is different.
- The `VdashGroupoid.lean` move is verbatim, with one exception: the base later added a "Caveat H5"
  sentence to the groupoid docstring (commit 4715ab3, in #38 → main). The PR does not carry it, because
  it branched earlier. See the merge note below.

## Merge note (required before merging, not a defect of the PR's content)
GitHub reports the PR as `dirty` against `main`, because it conflicts in `Iut/Multiradial/Main.lean`.
Main merged #38 with the H5-caveat docstrings, and this PR deletes that section. When merging main:
- keep the deletion of the groupoid section from `Main.lean`;
- put the sentence "Caveat H5: at `V^arc` the `D_v` is the fixed torus `E_{Λ₀}`, not the orbispace of
  `E_v`." into the docstring of `DVdashStrip.groupoid` in `PrimeStrip/VdashGroupoid.lean`;
- keep main's other H5 mentions in `Main.lean`, at lines 26 and 211;
- re-run CI.
The scripts from #41 (`check_root_imports.sh`, the import-order check) will then also run in CI.

## Summary for the manager (usable as the final PR description)

**WP-A2 (MR30 Phase I, plan §4 Stage 1): archimedean mono-analytic log-shells of `D⊢`-prime-strips, from `TM^⊢`.**

New file `Iut/Multiradial/PrimeStrip/ArcLogShell.lean`. It is genuine and has no hypotheses, no new debts,
and no sorry/axiom.
- `OneParam C`: the angular line `log(C^×)`, i.e. the continuous homomorphisms `ℝ → C^×`, with the
  intrinsic norm `angNorm = 2π / (least period)`.
- `ArcLogShell C`: the closed disc of radius `π` in `ℝ × OneParam C`, with the involution `conj` and a
  `MulAction` of `ℤ/2 = Multiplicative (ZMod 2)` (the `V^arc` factor of `IsmAll`).
- `circleHom_eq_exp_mul`: every continuous homomorphism `ℝ → S¹` is `exp(i c ·)`, and `c` is unique
  (`circleExp_mul_injective`).
- Model `O^▷_ℂ`: `OneParam.equivReal`, `angNorm_ofReal = |c|`, and `ArcLogShell.equivClosedBall` (the
  log-shell is the closed π-disc of ℂ, with `conj` = complex conjugation).
- `TMVdash.Iso.logShellMap` is functorial and ℤ/2-equivariant. `logShellMap_eq_or`: every
  `TM^⊢`-automorphism acts trivially or by `conj`, and both cases occur.
- `DVdashStrip.arcLogShellFunctor D v : DVdashStrip D ⥤ Type`. It is ℤ/2-equivariant, automorphisms act
  through ℤ/2, and its value at `∘D⊢` is the closed π-disc (`arcLogShell_ofThetaData`).
- The groupoid instance on `D⊢`-strips and the `CatIsom`/`TMVdash.Iso` laws moved unchanged from
  `Main.lean` to `PrimeStrip/VdashGroupoid.lean`, to avoid an import cycle.

Debts: none added; #15 `AbsTopIIICor27` was not needed.
Deviations, to verify against [AbsTopIII] Prop 5.8 (v):
- the radial line is the abstract `ℝ`, normalised by the metric on the units (IUT III Rem 1.2.1 (ii)),
  and is not `log` of the ray `C→`, which has no intrinsic scale;
- only the automorphism-induced ℤ/2 acts; the radial sign of `LogLink.ArchPolyIso` does not.

Remaining for WP-A2: nothing. Log-volumes and tensor packets are WP-A3.
CI green on c601149. Main must be merged in before merging (conflict in `Main.lean`; carry the H5
caveat into `VdashGroupoid.lean`).

Generated by [orchestra](https://github.com/chrisflav/orchestra/) using claude (opus), task orchestra#2537

VERDICT: APPROVE c601149b46ebabc3cea8267baee6b37a538a0e89
