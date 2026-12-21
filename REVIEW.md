Independent review of lana-agents/iut PR #37 at 1b5105c4f459fdcbf847c59f3ca887d0217b9aee

Scope: the whole diff `upstream/main...1b5105c` (3 commits; 6 files: `Iut.lean`,
`Thm19/DecompIsoAutGen.lean` (new, 68 lines), `PrimeStrip/LocalNFDescent.lean` (new, 200 lines),
`ROADMAP.md`, `Plans/MR9Plan.md`, `scripts/debts.txt`). Last commit message read as the authoritative status.

## 1. Shells / trust escapes — OK
- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `opaque` or `unsafe` in the added Lean lines.
- No new structures and no new Prop fields. The new hypotheses are the two named debts `SubPadicDGC` and
  `NFHenselComparison(At)`, both `def ... : Prop` and both recorded in `scripts/debts.txt`. This is the
  "reduce to a standard published theorem stated as a named debt" mode that Christian approved. `hE : E₀.Ψ₂Sq.Splits` is
  an existing explicit hypothesis, discharged at `v` by `splits_Ψ₂Sq_XKu`.
- Nothing is true by definition and presented as a theorem. `autPreservesNFPoints_of_nfHenselComparison` has a real
  proof: it conjugates by `c`, applies Thm 1.9 (a) over `K₁`, and pulls back along `c⁻¹`.

## 2. Statements
**`map_mem_ptDecomps_aut_gen`** (Thm 1.9 (a) for `Δ`-preserving automorphisms over a general `K`). It assumes
`[CharZero K] [IsSlimGk K Ω] [CycNoExponent K Ω 3]`, `K ⊇ K₀` with `K₀` a number field, `E[2]` rational, and
`hDGC : RelIsomDGCFin K`. The conclusion is the same as `map_mem_ptDecomps_padic_aut`:
`ptDecompsNF → ptDecomps`. The proof has the same shape as the p-adic one (`map_mem_ptDecomps_of_lift`, `isoOfAut`, cj's
generic `cor38_exists_of_data`, `hasGaloisBelyiData_bcExt_numberField`). There are no hidden hypotheses: the only
instance beyond the p-adic version is `CycNoExponent`, which the p-adic version gets from `cycNoExponent_padic`.
- `CycNoExponent K₁ Ω₁ 3` is **not proved at `K₁ = Q̄ ∩ k`**. It is one of the existential conjuncts of
  `NFHenselComparison`. It is true there: `G_{K₁} ≅ G_k`, or directly, `K₁` is an infinite-degree subfield of a p-adic
  field and contains only finitely many 3-power roots of unity. So including it in the debt is legitimate and the
  descriptions say so.
- Minor, not required: `map_mem_ptDecomps_padic_aut` is now a special case of the generic theorem (via
  `RelIsomDGCFin.of_padic` and `cycNoExponent_padic`). A follow-up could derive it instead of keeping two parallel proofs.

**`NFHenselComparison p k E₀`**. For every `Ω`, it asserts that there exist `K₁` (with `K₀ → K₁ → k`), `Ω₁`
(`G_{K₁}` slim, `CycNoExponent K₁ Ω₁ 3`) and `c : Π_{X_k} ≃ₜ* Π_{X_{K₁}}` such that:
(i) `c` matches `ker pr`;
(ii) `c(ptDecompsNF_k) ⊆ ptDecompsNF_{K₁}`;
(iii) `c⁻¹(ptDecomps_{K₁}) ⊆ ptDecompsNF_k`.

- **No automorphism appears.** It is a comparison statement and not a disguised restatement of
  `AutPreservesNFPoints`. Its content is the natural restriction map for `K₁ = Q̄ ∩ k`, `Ω₁ = Q̄ ⊆ Ω`.
- **I checked that it is true.**
  - The restriction `Gal(M_Ω/k(X)) → Gal(M_{Q̄}/K₁(X))` is an isomorphism. On `G`: `K₁` is henselian with completion
    `k`, so Krasner gives `G_k ≅ G_{K₁}`. On `Δ`: invariance of `π₁` of curves under `Q̄ ⊆ Ω` in char 0 (SGA1 XIII).
  - Decomposition groups of a `Q̄`-point correspond: inertia `Ẑ(1)` maps isomorphically, and `G_{k(y)} ≅ G_{K₁(y)}`.
  - (iii) holds because every closed point of `X_{K₁}` is a `Q̄`-point. Its `K₀`-orbit gives the open `UX₀` that
    `ptDecompsNF` requires.
  - `G_{K₁}` is slim because `G_k` is. `CycNoExponent` was covered above.
- **It is not vacuous.** `K₁ = k`, `c = id` fails (iii), and MR9Plan notes this.
- The existential gives no compatibility between `K₀ → K₁ → k` and `K₀ → k`, and does not require `c` to be the
  restriction map. Both omissions make the debt weaker, so it is easier to discharge. That is fine.
- The universes are consistent: `K₁ : Type`, and `SubPadicDGC` quantifies over `Type`.

**`SubPadicDGC k := ∀ K₁ [Field K₁] [CharZero K₁] [Algebra K₁ k], RelIsomDGCFin K₁`.**
- The `K₁` range over the subfields of `k` up to isomorphism. These are sub-p-adic, and so are their finite
  extensions. [LocAn] Thm A / [Mzk5] Thm 4.12 are stated for sub-p-adic fields, so the statement is plausibly true and
  it is the same literature theorem as `hDGC` and `hDGCp`.
- It cannot be derived from `hDGCp`, because `K₁` is not complete, nor from `hDGC`, because `K₁ = Q̄ ∩ k` has infinite
  degree. Conversely it does not give `hDGCp`: it covers only the finite extensions of `k`, not all finite extensions
  of `Q_p`.
- So it is formally a third hypothesis form of one theorem. The PR says this honestly in debts.txt and MR9Plan.
- Suggestion, not required: a later wave could introduce one "rel-isom-DGC over all sub-p-adic fields" debt from
  which `hDGC`, `hDGCp` and `SubPadicDGC` all follow.
- Note: `fieldLiftEtAlg_of_nfHenselComparison_hj(_good)` takes both `hDGCp` and `SubPadicDGC (K_v)`. This is consistent,
  since `hDGCp` is still needed by `fieldLiftEtAlg_of_autPreservesNFPoints_hj`.

**The reduction itself.** `autPreservesNFPoints_of_nfHenselComparison` uses exactly `SubPadicDGC k` (at `K₁`), `hE` and
`NFHenselComparison`. It ignores the proviso `Φ(D) ∈ ptDecomps`, so it proves a slightly stronger statement, as claimed.
`autPreservesNFPointsAt_…` and `fieldLiftEtAlg_of_nfHenselComparison_hj(_good)` are straightforward instances.

## 3. Build — OK
- CI on the head: run 50894008442, "Lean Action CI", completed/success.
- I checked the log, because the PR's base contains the "timeout ends cleanly" CI change and a timeout could look like
  a success. The log shows `Built Iut.Reconstruction.Thm19.DecompIsoAutGen`, `Built Iut.Multiradial.PrimeStrip.LocalNFDescent`
  and `Build completed successfully (12568 jobs)` under `lake build --wfail`, with no timeout.
- `lake exe mk_all --lib Iut --git --check` on `Iut.lean` without its header: "No update necessary".
- `scripts/shell_lint.sh --debts`: passes, and no "shrank" messages, so every recorded maximum is exact.

## 4. Description — accurate, with one small fix
The last commit message is accurate: what is proved, the two new debts, nothing discharged, the count changes, and CI.
The PR body omits the `CycNoExponent K Ω 3` hypothesis of `map_mem_ptDecomps_aut_gen`, and it says that CI and the
final status are in the commit message. The summary below fixes both.

## 5. Conventions and conflicts
- Conventions are fine: copyright header, module docstrings, the `abbrev …At` pattern from earlier waves, a commented
  `maxHeartbeats` and debts.txt comments. No duplicate declarations, apart from the minor duplication noted in §2.
- **Expected conflicts with siblings.** `git merge-tree` of #37 with #35 and with #36 conflicts in
  `Iut/Multiradial/ROADMAP.md`, `Plans/MR9Plan.md` and `scripts/debts.txt`. These are append-only sections, so the merge
  keeps both sides. After merging, rerun `scripts/shell_lint.sh --debts`, because the shared counts interact:
  - #36 touches `DeltaCharacteristicEt`;
  - this PR raises `DeltaCharacteristicEt`, `DeltaCharacteristic`, `hDGCp`, `hDGC` and `FieldLiftEtAlg`.

  Each maximum must become the actual grep count on the merged tree.

## Summary for the manager
Text usable as the final PR description:

> Wave 10, track B: reduces the debt `AutPreservesNFPoints` (and its instance `AutPreservesNFPointsAt`) to two
> standard published theorems, each stated as a named debt. Nothing is discharged.
>
> **Route.** Let K₁ = Q̄ ∩ k. Every closed point of X_{K₁} is an NF-point, so the descent problem disappears over K₁.
> - `Thm19/DecompIsoAutGen.lean` proves `map_mem_ptDecomps_aut_gen`, [AbsTopIII] Thm 1.9 (a) for Δ-preserving
>   automorphisms of Π_U of (E₀ ∖ {O})_K. It holds over any K ⊇ K₀ of characteristic 0 with slim G_K and
>   `CycNoExponent K Ω 3`, and its only input is `RelIsomDGCFin K` (via cj's generic `cor38_exists_of_data`).
> - The comparison Π_{X_k} ≅ Π_{X_{K₁}} carries the automorphism over to K₁ and back.
>
> **New file `PrimeStrip/LocalNFDescent.lean`.** It proves `autPreservesNFPoints_of_nfHenselComparison` (even without
> the proviso that Φ(D) is a point decomposition group), its instance `autPreservesNFPointsAt_of_nfHenselComparison`,
> and `fieldLiftEtAlg_of_nfHenselComparison_hj(_good)`.
>
> **New debts (not proved).**
> - `SubPadicDGC k`: the rel-isom-DGC over the subfields of k and their finite extensions, i.e. [LocAn] Thm A over
>   sub-p-adic fields. This is the same literature theorem as `hDGC`/`hDGCp`, but formally a new hypothesis.
> - `NFHenselComparison` (+`At`): an isomorphism c : Π_{X_k} ≅ Π_{X_{K₁}} matching Δ, with
>   c(NF-point decomposition groups) ⊆ NF-point decomposition groups and c⁻¹(point decomposition groups of X_{K₁}) ⊆
>   NF-point decomposition groups of X_k. The existential also asks that G_{K₁} be slim with `CycNoExponent 3`. It
>   contains no automorphism. It is true for the restriction map, by Krasner (G_k ≅ G_{K₁}), invariance of the
>   geometric π₁ under Q̄ ⊆ Ω (SGA1 XIII 2.12, 4.6) and functoriality of decomposition groups.
>
> **Debt counts.**
> - New: `SubPadicDGC` 10, `NFHenselComparison` 8, `NFHenselComparisonAt` 6.
> - `AutPreservesNFPoints(At)` 7 → 12 each (conclusions and docstrings).
> - Pass-throughs: `hDGCp` 52 → 58, `FieldLiftEtAlg` 15 → 17, `DeltaCharacteristic` 37 → 38,
>   `DeltaCharacteristicEt` 12 → 13, `LocalNFStageConjAt` 9 → 11, `hDGC` 343 → 348.
>
> Still open on this path: `NFHenselComparison`, `SubPadicDGC`, `LocalNFStageConj` (via `LocalConstKummer`), hence
> `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift`.
>
> **Checks.** CI `lake build --wfail` is green on 1b5105c (run 50894008442). `mk_all --check` and
> `scripts/shell_lint.sh --debts` pass.

Merge note: this PR conflicts with #35 and #36 in ROADMAP.md, MR9Plan.md and debts.txt. Keep both sides, then
recompute the shared debt maxima with `scripts/shell_lint.sh --debts`.

Non-blocking follow-ups:
- Derive `map_mem_ptDecomps_padic_aut` from `map_mem_ptDecomps_aut_gen`.
- Unify `hDGC`, `hDGCp` and `SubPadicDGC` into one sub-p-adic DGC debt.

VERDICT: APPROVE 1b5105c4f459fdcbf847c59f3ca887d0217b9aee
