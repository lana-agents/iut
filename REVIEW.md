Independent review of lana-agents/iut PR #36 at 75cc781e256f9c3309ac492f61b9a75f2e332dbf

Scope: `git diff origin/main...75cc781e` (main at c09a0bb). The PR changes 5 files: the new
`Iut/Multiradial/PrimeStrip/DeltaCharEt.lean` (348 lines), one import in `Iut.lean`, one ROADMAP
entry, a "Wave 10 track C" section in `Plans/MR9Plan.md`, and `scripts/debts.txt`.

## 1. Shells and trust escapes: none found
- `DeltaCharEt.lean` has no `sorry`, `admit`, `axiom` or `native_decide`. I checked this with grep,
  because the lakefile sets `warn.sorry = false`.
- The file adds no structure with Prop fields. Every hypothesis is a theorem argument whose name
  appears in `scripts/debts.txt`: `GkHomRankPadic`, its alias `GkHomRankAt` (an `abbrev` with its
  own ledger line, so the alias loophole from PR #29 does not apply), and `DeltaHomRankEt`.
  `hDGCp`, `hj`, `AutPreservesNFPointsAt` and `LocalNFStageConjAt` are passed through unchanged
  to the existing `fieldLiftEtAlg_of_autPreservesNFPoints_hj`.
- Nothing here is true by definition. `deltaCharacteristicEt_of_homRank` has a real proof
  through `map_eq_one_iff_of_homRank`. `DeltaHomRankEt` is a rank identity and is not a
  restatement of the goal "Δ is characteristic".

## 2. Mathematics and faithfulness of the statements
**Group theory (proved, generic).** I checked it step by step:
- `ker_le_iff_index_map`: comap φ (map φ H) = H ⊔ ker φ, so [G:φH] = [P : H⊔ker]. With
  relIndex·index this gives ker ≤ H ⇔ [G:φH] = [P:H]. Correct for finite-index H.
- `homRank_eq_of_open`: (G) and (P) are used in additive form, so there is no truncated ℕ
  subtraction. Together they give δ(H) := homRank p H − homRank ℓ H = [G:φH]·n.
- `ker_le_comap_of_homRank`: δ is α-invariant (`homRank_comap`, via `homRank_congr`) and
  [P:α⁻¹H] = [P:H]. Since n > 0, [G:φ(α⁻¹H)] = [G:φH] = [P:H] = [P:α⁻¹H]. So ker ≤ α⁻¹H.
- `map_eq_one_iff_of_homRank`: ker φ is closed, and in a profinite group a closed subgroup is
  the intersection of the open subgroups containing it
  (`ProfiniteGrp.closedSubgroup_eq_sInf_open`). The converse direction applies the result to α⁻¹.
- (G) and (P) are the right conditions and they suffice. This is [AbsAnab] Lemma 1.1.4 (ii) in
  its "dim_{Q_p} − dim_{Q_ℓ}" form, plus the formal deduction of Lemma 1.3.8. The author used
  the **difference** form on purpose. At V^bad the Tate-curve quotient T_ℓE ↠ Z_ℓ gives
  G-invariant homomorphisms Δ → Q_ℓ for every ℓ, so the naive condition "homRank p H =
  homRank p φH" would be false. The difference form is correct there.

**`GkHomRankPadic`.** For U = G_{k'} open in G_k with the Krull topology, the statement is:
homRank p U = [G_k:U]·[k:Q_p] + 1 = [k':Q_p] + 1, and homRank ℓ U = 1 for ℓ ≠ p. This is
correct. By local class field theory G_{k'}^ab ≅ (k'^×)^∧ ≅ Ẑ × μ(k') × Z_p^{[k':Q_p]}, and
continuous homomorphisms to Q_ℓ factor through G^ab. The statement is standard (Serre, Neukirch;
it is also the input of [AbsAnab] Prop 1.2.1 / Lemma 1.1.4) and is not vacuous: the "+1" and the
"= 1" exclude the degenerate value `finrank = 0`. The algebra instance is the canonical
`padicAlg D v`.

**`DeltaHomRankEt D v`.** For open H ≤ π₁(X̲_v) and ℓ ≠ p_v:
homRank p H + homRank ℓ φH = homRank ℓ H + homRank p φH.
- φH is surjected on by H, and Δ_H = H ∩ Δ is the kernel.
- Inflation–restriction gives 0 → Hom(G_H,Q_ℓ) → Hom(H,Q_ℓ) → Hom(Δ_H,Q_ℓ)^{G_H} → H²(G_H,Q_ℓ).
  By Tate duality H²(G_H,Q_ℓ) is dual to H⁰(G_H, Q_ℓ(1)) = 0, for ℓ = p as well.
- So each side is dim Hom(Δ_H,−)^{G_H}. That these dimensions agree for p and ℓ is exactly
  hypothesis (∗) of [AbsAnab] Lemma 1.1.4, which Lemma 1.1.5 verifies for hyperbolic curves over
  p-adic fields by the weight argument (semistable reduction; the toric and étale parts are
  handled there).
- Orbicurve subtlety (non-blocking): X̲_v is an orbicurve, so H may contain torsion. Taking
  coinvariants under a finite group is exact on Q-vector spaces, so the identity descends from a
  torsion-free (scheme) open normal subgroup. The statement is therefore still true. A sentence
  on this in the docstring would help, but it is not required.
- This is a standard published result stated as a named debt, which Christian's policy for this
  chain allows. It is plausibly true and not degenerate. The PR states explicitly that
  `homRank = finrank` would be 0 for an infinite-dimensional Hom space; that case does not arise,
  because π₁ is topologically finitely generated.

`deltaCharacteristicEt_of_homRank` concludes exactly `DeltaCharacteristicEt D v`, as defined in
`LocalOpenBridge.lean:293` (∀ α : ≃ₜ*, piConstX (α g) = 1 ↔ piConstX g = 1). It needs no
hypothesis on v, so it holds at V^bad too. The ℓ it uses is chosen internally as a prime > p,
and n = [K_v:Q_p] > 0.

## 3. Build
- CI on the head 75cc781e: check run "build" **success**
  (https://github.com/lana-agents/iut/actions/runs/50895588860). The log shows
  `✔ Built Iut.Multiradial.PrimeStrip.DeltaCharEt`.
- Run 50894628414 on 6d3ca23 shows `lake build --wfail` and `Build completed successfully
  (12567 jobs)`. 6d3ca23 → 75cc781e changes only `Plans/MR9Plan.md`.
- I ran the import check myself: `lake exe mk_all --lib Iut --git --check` on `Iut.lean` minus
  its header prints "No update necessary" (exit 0).
- `scripts/shell_lint.sh --debts` passes.

## 4. Description and status
The last commit message, the ROADMAP entry and the MR9Plan section all describe the result
accurately. It is a reduction of `DeltaCharacteristicEt` to two standard arithmetic inputs, the
group theory is proved, and none of the debts is discharged. The PR body is consistent with them,
but it carries an older task number in its footer. The replacement below fixes that.

## 5. Debt counts and conventions
- I recounted with `git grep -w -c` over `Iut/*.lean`, main → head. All counts match the ledger
  and the commit message:
  - `DeltaCharacteristicEt` 12 → 20
  - `DeltaCharacteristic` 37 → 39
  - `GkHomRankPadic`, `GkHomRankAt`, `DeltaHomRankEt` 0 → 6 each
  - `hDGCp` 52 → 54
  - `FieldLiftEtAlg` 15 → 16
  - `AutPreservesNFPointsAt` 7 → 8
  - `LocalNFStageConjAt` 9 → 10
- The +8 for `DeltaCharacteristicEt` is justified: the new file's docstrings plus the conclusion
  of `deltaCharacteristicEt_of_homRank`, with no new consumer.
- There is no duplication: `homRank` and `contHom` do not exist on main.
- Naming, docstrings and namespaces follow the neighbouring PrimeStrip files.

## Expected merge conflicts with the sibling PRs of wave 10
- **`scripts/debts.txt`**, against #37 (track B). Both PRs edit the lines for
  `DeltaCharacteristic`, `hDGCp`, `FieldLiftEtAlg`, `DeltaCharacteristicEt`,
  `AutPreservesNFPointsAt` and `LocalNFStageConjAt`. #35 (track A) also edits
  `LocalNFStageConjAt`, and all three PRs append a block at the end of the file.
  When resolving, **add the increments; do not pick one side**. For example, `hDGCp` would be
  52 + 2 (#36) + 6 (#37) = 60, and `LocalNFStageConjAt` would be 9 + 1 + 1 (#35) + 2 (#37) = 13,
  unless the other PRs are rebased first. Re-run `scripts/shell_lint.sh --debts` after each
  merge.
- **`Iut/Multiradial/ROADMAP.md` and `Plans/MR9Plan.md`**: all three PRs append at the end of
  the file. These are trivial conflicts; keep all the entries.
- **`Iut.lean`**: the imports are at different sorted positions, so there is probably no
  conflict. Re-run `mk_all --check` anyway.

## Summary for the manager (usable as the final PR description)

Wave 10, track C: `DeltaCharacteristicEt D v` is now a **theorem at every `v`**, including
`v ∈ V^bad`. It is proved from two named standard arithmetic inputs, the inputs of the published
proof of [AbsAnab] Lemma 1.3.8. `DeltaCharacteristicEt` says that every automorphism of the
profinite `π₁(X̲_v)` preserves `Δ = ker piConstX`.

New file `Iut/Multiradial/PrimeStrip/DeltaCharEt.lean`:
- `homRank ℓ U = dim_{ℚ_ℓ} Hom_cont(U, ℚ_ℓ)` (`contHom`). `homRank_congr` shows it is an
  invariant of topological groups.
- **Proved, generic** (`map_eq_one_iff_of_homRank`): the group-theoretic part of [AbsAnab]
  Lemma 1.1.4 (ii) and Lemma 1.3.8. Let `φ : P ↠ G` be a continuous surjection from a profinite
  group onto a Hausdorff group, `p ≠ ℓ` primes and `n > 0`. Assume
  - (G) `homRank p U = homRank ℓ U + [G:U]·n` for every open `U ≤ G`, and
  - (P) `homRank p H − homRank ℓ H = homRank p φH − homRank ℓ φH` for every open `H ≤ P`.

  Then every automorphism of `P` preserves `ker φ`. The proof goes through `ker_le_iff_index_map`
  and `ker_le_comap_of_homRank`.
- New named debts in `scripts/debts.txt`:
  - `GkHomRankPadic` (generic), with its instance `GkHomRankAt D v`: local class field theory,
    `dim Hom(G_{k'}, ℚ_p) = [k':ℚ_p] + 1` and `dim Hom(G_{k'}, ℚ_ℓ) = 1`.
  - `DeltaHomRankEt D v`: [AbsAnab] Lemma 1.1.5 (weights) with Tate duality `H²(G, ℚ_ℓ) = 0`,
    in the form of condition (P) for `piConstX : π₁(X̲_v) → G_v`.
- `piConstX_map_eq_one_iff_of_homRank`, `deltaCharacteristicEt_of_homRank` and
  `fieldLiftEtAlg_of_autPreservesNFPoints_hj_homRank`.

The difference form of (P) is essential. At `V^bad` the Tate-curve covers give `G`-invariant
homomorphisms from `Δ` to both `ℚ_p` and `ℚ_ℓ`, so the condition without the `ℓ` term would be
false.

Debts:
- Added `GkHomRankPadic` (6), `GkHomRankAt` (6) and `DeltaHomRankEt` (6).
- `DeltaCharacteristicEt` 12 → 20: docstrings and the conclusion of the new theorem. It keeps its
  ledger line because its consumers still take it.
- Raised by the new consumer and by docstrings: `DeltaCharacteristic` 37 → 39, `hDGCp` 52 → 54,
  `FieldLiftEtAlg` 15 → 16, `AutPreservesNFPointsAt` 7 → 8, `LocalNFStageConjAt` 9 → 10.
- Nothing is removed from the ledger.

Still open: the two new inputs, and on the `FieldLiftEtAlg` path `AutPreservesNFPoints` and
`LocalNFStageConj`/`LocalConstKummer`. The tempered `DeltaCharacteristic` at `V^bad` is not
touched.

Checks: CI `lake build --wfail` is green on the head 75cc781e (run 50895588860).
`mk_all --check` and `scripts/shell_lint.sh --debts` pass.

Generated by [orchestra](https://github.com/chrisflav/orchestra/) using claude (opus), task orchestra#2367

## Non-blocking suggestions
1. Add a sentence to the `DeltaHomRankEt` docstring: for orbicurves, H may have torsion, and the
   identity descends from a torsion-free open normal subgroup because coinvariants under a finite
   group are exact over Q.

VERDICT: APPROVE 75cc781e256f9c3309ac492f61b9a75f2e332dbf
