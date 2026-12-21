Independent review of lana-agents/iut PR #35 at a4fcb100958c4aeaa83d62f2584602237fb39567

Reviewer: independent agent (orchestra). Base: merge-base `c09a0bb` (main has since gained #36, `8e4a2a0`).
Diff reviewed: `git diff origin/main...a4fcb10`. It touches 6 files, +805/−4: `Iut.lean`,
`PrimeStrip/LocalAbsGCConst.lean` (new), `Thm19/ConstKummerConj.lean` (new), `ROADMAP.md`, `Plans/MR9Plan.md`, `scripts/debts.txt`.
The authoritative status is the last commit message ("Wave 10 track A: final status ..."). The PR body is stale:
it still lists `localConstKummer_of_localAbsGCConst` as "in progress".

## 1. Shells and trust escapes: clean

- The added lines contain no `sorry`, `admit`, `axiom` or `native_decide`.
- No new structures and no Prop fields. Apart from typeclass instances, the only hypotheses of the generic theorems
  in `ConstKummerConj.lean` are `s : kbar ≃+* kbar` and `hs : s (g·z) = αX(g)·s z`, which are exactly the
  conclusion of the new debt. The proof is genuine. `exists_constKummer_of_kbarConj` builds `ψ = gkConj s`,
  `χ = zHatConj s` and `σ = ratClosureRestrict s`. The Kummer-class transport `constH1Iso_kummerMapZHat_const`
  is a real cocycle computation: it uses the roots `z` and `s z`, and `eq_of_map_proj` detects classes on their
  `μ_n` components. Nothing is hidden in an extra hypothesis. `IsTorallyKummerFaithful k` comes from the existing
  `isTorallyKummerFaithful_of_finite_padic`.
- The new debt `LocalAbsGCConst` is a plain `def … : Prop`. It is used only as an explicit hypothesis of the
  reduction theorems, and it is registered in `debts.txt`.

## 2. Is `LocalAbsGCConst` a faithful consequence of the cited theorem? Yes. One citation precision issue (non-blocking)

I downloaded both versions of the paper from Mochizuki's page and extracted the text.

- **Author's revised version** ("Absolute Anabelian Cuspidalizations.pdf"): **Corollary 2.12** "(Curves of Belyi
  or Quasi-Belyi Type)". Let U, V be hyperbolic curves over nonarchimedean local fields, with Π_U, Π_V their étale
  fundamental groups, and suppose that (a) both are of quasi-Belyi type, or (b) U or V is of Belyi type. Then *any*
  isomorphism of profinite groups Π_U ≃ Π_V arises from a uniquely determined commutative diagram of schemes
  Ũ ≃ Ṽ over U ≃ V. Definition 2.9 defines (strictly) Belyi type. The end of Remark 2.13.2 says: "when g = 0, 1,
  every hyperbolic curve of type (g, r) that is defined over a number field is automatically of Belyi type". The
  PR's citations Cor 2.12, Def 2.9 and Rem 2.13.2 are therefore **correct for this version**.
- **The LaTeX version** ("Absolute Anabelian Cuspidalizations (LaTeX version).pdf") is typeset like the journal
  (J. Math. Kyoto Univ. 47 (2007) 451–539). It numbers the same results **Corollary 2.3**, **Definition 2.3** and
  **Remark 31** (last sentence). The PR attaches "J. Math. Kyoto Univ. 47 (2007)" to the numbering of the revised
  version. Recommended, not blocking: add "numbering of the author's revised version; Cor 2.3 / Def 2.3 / Rem 31 in
  the journal version" to the docstring, `debts.txt` and ROADMAP.
- I checked independently that `U = (E₀ ∖ {O})_k` is even of *strictly* Belyi type. Both maps below are finite étale:
  - `[2] : E ∖ E[2] → E ∖ {O}`;
  - `x : E ∖ E[2] → P¹ ∖ {4 points}`.

  So U is isogenous to a genus-0 hyperbolic curve, and hypothesis (b) holds.
- **Passage to the constants.** In `curveGaloisData` with the coordinate `xN`, `Pi D` = `H / ⟨inertia over U⟩` is
  π₁(U), with U the normalisation of the x-line, i.e. E ∖ {O}. The constants of Ũ are `kbar k Ω`, because constant
  extensions are étale. The scheme automorphism Φ of Ũ over αX preserves the constants. (Γ(U, O)^× = k^× since U has
  a single puncture, so Φ even preserves k.) It satisfies αX(g) = Φ g Φ⁻¹, possibly after replacing Φ by Φ⁻¹, since
  Cor 2.12 applies to every isomorphism. Restricted to `k̄`, this gives exactly `s (piToGk q z) = piToGk (αX q) (s z)`.
  The Lean debt also keeps the Δ-preservation and NF-point premises. Those only weaken it. **Plausibly true: yes.**
- **Not a restatement of `LocalConstKummer`.** The new debt asks for a field automorphism of `k̄` intertwining the
  `G_k` actions, the natural "constant-field part" of the absolute GC. `LocalConstKummer` asks for a family of
  H¹-maps and σ ∈ Aut(Q̄) with Kummer compatibility. The bridge between them is the 582-line cocycle computation.
  The PR says honestly that the new debt is *not* formally weaker, and calls this a reduction to a published
  theorem, not a discharge. This is the kind of reduction Christian accepts.
- **Not vacuous.** The conclusion quantifies over every admissible αX, and αX = id with s = id satisfies it. The
  premises are not contradictory: they are the premises of `LocalConstKummer`, which were already accepted.

## 3. Build: green

- CI on head `a4fcb10`: check run "build" **success**, run 50912150790
  (https://github.com/lana-agents/iut/actions/runs/50912150790/job/157159293622). The log shows
  `✔ Built Iut.Reconstruction.Thm19.ConstKummerConj (332s)`, `✔ Built Iut.Multiradial.PrimeStrip.LocalAbsGCConst (12s)`
  and `Build completed successfully (12568 jobs)`. CI uses `--wfail`.
- Import check, run locally as `.orchestra/validation.sh` does: `lake exe mk_all --lib Iut --git --check` on
  `Iut.lean` minus its 6-line header, with `LC_ALL=C`. Result: "No update necessary", rc = 0. The new imports are
  sorted correctly.
- `scripts/shell_lint.sh --debts` passes on the head: "named debts checked against scripts/debts.txt". The counts
  agree with `git grep -w -c` (LocalAbsGCConst 8, LocalAbsGCConstAt 4, LocalConstKummer 21, LocalConstKummerAt 5,
  LocalNFStageConj 16, LocalNFStageConjAt 10).
- I did not build locally; CI on the exact head is green.

## 4. Description and tracking

- The last commit message accurately states what is proved, the new debt, the count changes (conclusions and
  docstrings, not consumers) and what remains open (AutPreservesNFPoints(At), DeltaCharacteristicEt at V^bad,
  LocalAbsGCConst(At), hDGCp, hj).
- **The PR body is stale.** It says `localConstKummer_of_localAbsGCConst` is "in progress", but it is proved.
  Replace the body with the text below.
- **Aliases are tracked.** `LocalAbsGCConstAt` (an abbrev wrapping the debt) has its own `debts.txt` line. No other
  new def wraps a debt. ROADMAP and MR9Plan have entries.

## 5. Conventions and duplication: fine

- No duplicate declaration names. The new names (`gkConj`, `kbarMuAut`, `zHatConj`, `ratClosureRestrict`,
  `idxCast`, `projH1`, `muEquivKbar`, `muKbarConj`, `rootUnitK`) are each defined once in `Iut/` and not in the
  packages. `ratClosureRestrict` (an automorphism of a field L, restricted to Q̄ ⊆ L) is close to, but not the same
  as, `qbarRestrict` in `NFConstQbar.lean`, which works on NF-portion isomorphisms. Acceptable.
- Large `maxHeartbeats` (up to 8e6 on `constH1Iso_kummerMapZHat_const`). Each one has a comment. Acceptable.
- Observation (non-blocking): `localNFStageConj_of_localAbsGCConst` proves the critical-path consequence directly,
  in 3 lines. The 582-line `ConstKummerConj.lean` is needed only to show that `LocalConstKummer` itself follows.
  That is still worthwhile, since it validates the wave-9 interface. As the PR says, a version of the debt without
  the NF premise would also give `LocalNFConj` directly and bypass `AutPreservesNFPoints`. That decision is for the
  lead.

## Merge conflicts (expected, docs/ledger only)

- Against current main (#36 merged), `git merge-tree` reports conflicts in `Iut/Multiradial/ROADMAP.md`,
  `Plans/MR9Plan.md` and `scripts/debts.txt`. All are append-at-end or count-line conflicts. `Iut.lean` merges
  cleanly.
- **When resolving `debts.txt`:** #36 raised `LocalNFStageConjAt` 9 → 10 (new consumer
  `fieldLiftEtAlg_of_autPreservesNFPoints_hj_homRank`), and this PR also raises it 9 → 10. After the merge the
  correct count is **11**. Re-run `scripts/shell_lint.sh --debts` after resolving. Check the other changed lines
  (`LocalConstKummer`, `LocalNFStageConj`, the new `LocalAbsGCConst(At)`) the same way.
- Other open PRs that touch the same ledger/docs: #37 (Iut.lean, ROADMAP, MR9Plan, debts.txt), #38 (Iut.lean,
  debts.txt), #39 (ROADMAP, debts.txt), #40 (Iut.lean, ROADMAP, debts.txt). #41 touches none of these. Expect
  similar textual conflicts and count recomputations, whichever order they land in.

## Summary for the manager (usable as the final PR description)

Wave 10 track A of the `FieldLiftEtAlg` chain (MR9). This PR reduces `LocalConstKummer` to a published theorem.
That is a reduction, not a discharge.

**New named debt** `LocalAbsGCConst p k E₀` (+ `LocalAbsGCConstAt D v`), in `PrimeStrip/LocalAbsGCConst.lean`.
For the Δ-preserving, NF-point permuting automorphisms αX of the Galois model of `(E₀ ∖ {O})_k` (`k/ℚ_p` finite,
`E₀` over a number field), there is a field automorphism `s` of `k̄` with `s(g·z) = αX(g)·s(z)`. This is the
constant-field part of the absolute p-adic Grothendieck conjecture for hyperbolic curves of Belyi type:
Mochizuki, *Absolute anabelian cuspidalizations of proper hyperbolic curves*, J. Math. Kyoto Univ. 47 (2007).
In the author's revised version this is Cor 2.12, with Def 2.9 and Rem 2.13.2 (genus ≤ 1 over a number field ⇒
Belyi type). In the journal numbering it is Cor 2.3, Def 2.3 and Rem 31. `(E₀ ∖ {O})_k` is even of strictly Belyi
type, via `E ∖ E[2]`. The new debt is not formally weaker than `LocalConstKummer`: the content moved into the
published theorem. It is not proved here.

**Proved** (no sorry/axiom/native_decide):
- New generic file `Thm19/ConstKummerConj.lean`, for a field automorphism `s` of `k̄` compatible with αX:
  - `gkConj` (`ψ = s(·)s⁻¹` on `G_k`, with `piToGk_gkConj`);
  - `kbarMuAut` and `zHatConj` (`s` on `μ_n` and on `Ẑ(1)`, αX-equivariant);
  - `mk_eq_one_of_isMulCoboundary_proj` and `eq_of_map_proj` (`H¹(Π_U, Ẑ(1))` is detected on the `μ_n` components);
  - **`constH1Iso_kummerMapZHat_const`** (`constH1Iso αX ψ χ` maps `κ_K(c)` to `κ_{ψ(K)}(s c)`, by explicit Kummer
    cocycles);
  - `ratClosureRestrict`, `kummerConstCompatConst_of_kbarConj` and **`exists_constKummer_of_kbarConj`** (the
    conclusion of `LocalConstKummer`).
- In `PrimeStrip/LocalAbsGCConst.lean`: **`localConstKummer_of_localAbsGCConst`**,
  `localNFStageConj_of_localAbsGCConst` (directly, by restricting `s` to Q̄), and both forms at `v`.

**Debts.**
- None discharged.
- Added: `LocalAbsGCConst` (8) and `LocalAbsGCConstAt` (4).
- Count changes: `LocalConstKummer` 9 → 21, `LocalConstKummerAt` 4 → 5, `LocalNFStageConj` 12 → 16,
  `LocalNFStageConjAt` +1. All of these are conclusions and docstrings, not consumers. After the merge with #36,
  `LocalNFStageConjAt` is 11.
- Still open on the `FieldLiftEtAlg` path: `AutPreservesNFPoints(At)`, `DeltaCharacteristicEt` at V^bad,
  `LocalAbsGCConst(At)`, `hDGCp`, `hj`.
- Cor 2.12 needs no NF-point premise. A debt without that premise would also give `LocalNFConj` directly and bypass
  `AutPreservesNFPoints`. That is left to the lead.

**Checks.**
- CI green on `a4fcb10` (run 50912150790, `--wfail`).
- The `mk_all --check` import check passes.
- `scripts/shell_lint.sh --debts` passes.

Docs: ROADMAP (wave 10 track A), `Plans/MR9Plan.md` (Wave 10 track A), `scripts/debts.txt`.

## Non-blocking recommendations

1. Replace the stale PR body with the summary above.
2. Add the journal numbering (Cor 2.3 / Def 2.3 / Rem 31) next to "Cor 2.12 / Def 2.9 / Rem 2.13.2" wherever the
   paper is cited as "J. Math. Kyoto Univ. 47 (2007)".
3. On rebase, set `LocalNFStageConjAt` to 11 in `debts.txt` (the lint will enforce this).

VERDICT: APPROVE a4fcb100958c4aeaa83d62f2584602237fb39567
