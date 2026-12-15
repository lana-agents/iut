Independent review of lana-agents/iut PR #19 at dec3418028dbfc34cbd210349260c145c69cdd9d

Scope: `git diff origin/main...dec3418` with main at b832742 (2 commits: 93b3a3c pin bump, dec3418 R8b step 3 + `PFixedLift` reduction).
That is 10 files and +621/−30 lines. The 30-file stat you get against a stale `origin/main` includes already merged PRs.

## 1. Shells and trust escapes: none found
- No `sorry`, `admit`, `axiom`, `native_decide`, `opaque` or `implemented_by` among the added lines.
- The hypotheses are named and recorded. None is presented as a theorem:
  - `hDGCp : LocAn.ForallMLF p (fun L _ _ ↦ RelIsomDGC.Exists L)` is a theorem argument of
    `belyiCuspSpecPadic`, `belyiCuspSpecPadic_completionAt`, `map_mem_ptDecomps_padic'` and
    `map_mem_ptDecomps_completionAt`.
    - It is the same literature theorem as `hDGC` ([LocAn] Thm A), widened to finite extensions of ℚ_p.
    - STATUS.md T2 records this widening as the lead decision, so it is allowed.
    - It is recorded in `scripts/debts.txt` (MR7).
  - `HasGaloisBelyiData` is an explicit premise inside clauses (b) and (d) of `BelyiCuspSpecPadic`, and a conjunct of `ptDecompsBelyi`.
    - It is cj's definition: Belyi data over a finite extension M' of K with a Galois cover.
    - It is not degenerate. Over number fields it is proved (`hasGaloisBelyiData`, used in `ptDecompsBelyi_eq`).
    - Over K_v it should hold for opens defined over a number field, by base change.
    - Recorded in debts.txt with TODO(MR9).
  - `FieldLift D v` is a `def … : Prop`. Only `pFixedLift_of_fieldLift` and `tauLift_of_fieldLift` take it as a premise.
    - It is not consumed anywhere else (`grep` confirms) and is recorded in debts.txt.
    - Its content is [AbsTopIII] Cor 1.10 (h) at v: every σ ∈ Aut(Π_v) is compatible with a continuous field automorphism of \bar{ℚ}_p.
    - That is a faithful and plausible target, not a vacuous one. Continuous automorphisms of \bar{ℚ}_p are exactly G_{ℚ_p}, and Cor 1.10 (h) gives them functorially.
- `PFixedLift`/`TauLift` are **not** discharged, and the PR says so.
  - The maxima go from 9 to 11 and from 12 to 13. I checked the extra lines: they are the docstring line `PFixedField.lean:11` and the reduction conclusions at `:128` and `:137`. No new consumers.

## 2. Statements
- **`pFixedLift_of_fieldLift`** is a genuine proof. It shows that a continuous τ fixes ℚ_p (dense ℚ, `equalizer`), so it preserves the spectral norm, and therefore `ord` and `p`. The conclusion is exactly `PFixedLift` (`VdashRes.lean:312`).
- **`BelyiCuspSpecPadic`** mirrors `BelyiCuspSpec` (a)–(e). The only differences are the `HasGaloisBelyiData` premise in (b) and (d), and in (d) the second curve over a finite K₂/ℚ_p. It is a direct restatement of cj's `belyiCusp_spec_padic`.
- **`DecompIso.lean` generalisation** (NumberField → `[CharZero K] [IsSlimGk K Ω]`):
  - The NF theorems `map_mem_ptDecomps` and the following `Φ(ptDecomps)=…` keep their statements. They now go through `map_mem_ptDecomps_of_lift`.
  - `ptDecomps` and `IsCentredOnU` gain no new assumptions (`omit [IsSlimGk K Ω]`), only the weaker `CharZero` in place of `NumberField`.
- **`map_mem_ptDecomps_padic`/`'`/`_completionAt`** map `ptDecompsBelyi` into `ptDecomps`, which is weaker than "onto `ptDecompsBelyi`". The module docstring states this honestly under "Not yet".
- **Pin bump cb06131 → c3fe84d.** I read the curves-jacobian diff:
  - `IsGeomCandidate₂` changed literally: `NumberField M'` became `CharZero M'`, alongside the existing `FiniteDimensional K M'`. For K a number field the two are equivalent, so clause (a) of iut's `BelyiCuspSpec` has the same meaning.
  - `StrictlyBelyiInput`/`GaloisBelyiInput` drop `[NumberField M]`, which only generalises them.
  - cj's `hDGC` became `RelIsomDGCFin K`. iut's `BelyiSpec.lean` is textually unchanged and still compiles, so its statement is unchanged.
  - The `…_of_ext` theorems in `LocAn/ThmCMLF.lean` were renamed to `…_of_padicExt`, and iut does not use them.
  - **No existing iut statement was weakened.**

## 3. Build
- PR CI `Lean Action CI` run 49619137624 at head dec3418 is SUCCESS (`lake build --wfail`, "Build completed successfully (12512 jobs)").
- The log shows ✔ for `PFixedField`, `BelyiSpecPadic`, `DecompIso` and `DecompIsoPadic`.

## 4. `scripts/shell_lint.sh --debts`
It exits 1 with exactly one message:
`debt PivCountable spread: 35 lines > recorded 29 (removed by MR18)`.
On main b832742 it gives the identical failure, and the PR doesn't touch `PivCountable`. The new debts `hDGCp`, `HasGaloisBelyiData` and `FieldLift`, and the raised `PFixedLift`/`TauLift`, all pass. So the PR adds no lint failure. The main-branch `PivCountable` ratchet must be fixed separately.

## 5. PR description
It is accurate. Clarifications and a corrected summary:
- "The number field statements are unchanged" is true of the iut/cj NF theorem statements. Strictly, cj's `IsGeomCandidate₂` definition did change (`NumberField M'` → `CharZero M'` with `FiniteDimensional K M'`), but over NF K it is equivalent.
- Goal (1) said "adapt `BelyiSpec.lean`". No adaptation was needed, and the file is unchanged.
- Corrected summary: the pin is bumped. The local Belyi input over K/ℚ_p and at K_w is consumed, assuming `hDGCp` (MR7) and `HasGaloisBelyiData` (TODO(MR9)). The decomposition groups of points with Galois Belyi data map into those of all closed points; "onto the Belyi points" is not proved. `PFixedLift` (all v) and `TauLift` (v ∉ V^bad) are reduced to the open `FieldLift` and are **not** discharged. Remaining steps 1–5 are as listed in the PR, `Plans/MR9Plan.md` and ROADMAP Appendix C.

## Non-blocking suggestions
1. `exists_pr_cor38Fill_gen`, `ker_cor38Fill_gen` and `arithInertia_le_ker_fillMap_gen` copy cj lemmas that are only NF-sectioned in cj. Upstream the generalisation to curves-jacobian and delete the copies on the next pin bump.
2. The `FieldLift` docstring cites the profinite [AbsTopIII] Cor 1.10 (h). At v ∈ V^bad, `Piv D v` is tempered, so a note on how the tempered case follows would help, for example through the profinite completion or [SemiAnbd].
3. The `BelyiSpecPadic.lean` module docstring has a bullet that names a non-existent `belyiCuspSpec_iff_padic_of_numberField`-style comparison. Reword it or drop it.

VERDICT: APPROVE dec3418028dbfc34cbd210349260c145c69cdd9d
