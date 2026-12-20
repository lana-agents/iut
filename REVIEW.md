Independent review of lana-agents/iut PR #30 at f652126a12872274d3d39b4ee65554317eaf184c

Reviewer: independent agent (orchestra). Scope: `git diff origin/main...f652126` (origin/main = 46fabe6, which
includes PR #29). There are 6 files, +868/-1: `PrimeStrip/LocalCoreExtend.lean` (new, 569 lines),
`PrimeStrip/LocalCoverIndex.lean` (new, 256 lines), `Iut.lean` (2 imports), ROADMAP (1 line), MR9Plan (+28),
`scripts/debts.txt` (+13/-1).

## 1. Shells and trust escapes: none found

- Neither new file contains `sorry`, `admit`, `axiom`, `native_decide` or `opaque`.
- `scripts/shell_lint.sh --debts` passes locally at f652126.
- The only new named hypothesis is `PivCoreSelfComm D v`
  (`def PivCoreSelfComm : Prop := ExtendAut.SelfComm (prCore (Xv D v).E)`). It is in `debts.txt` with count 6,
  and `git grep -w -c` gives exactly 6.
- **No unsupported aliases.**
  - `PivIndexOdd` is a `def` that is proved outright (`pivIndexOdd`), so it correctly has no debts line.
  - `AutExtendsOnce` (9 → 13) is the pre-existing generic definition. The 4 new occurrences are conclusions of
    general theorems over an arbitrary `X`, not hypotheses at `v`.
  - `autExtendsOnce_of_core` takes `SelfComm (prCore X.E)` as an argument. It is a general reduction lemma over
    any field, and is legitimate.
- **`PivAutExtends` 8 → 17.** I checked all 17 lines (`git grep -n -w`). The 9 new lines are:
  - `LocalCoreExtend.lean`: 14 (module title), 57 (module doc), 550 and 551 (docstring), 555 (the conclusion of
    `pivAutExtends_of_core`);
  - `LocalCoverIndex.lean`: 33 (module doc), 245 and 246 (docstring), 247 (the conclusion of
    `pivAutExtends_of_selfComm`).

  None of them consumes `PivAutExtends`. The 8 old lines (LocalOpenBridge, LocalNFPoints) are unchanged. The bump
  is honest.

## 2. Are the statements right?

### `pivAutExtends_of_selfComm : PivCoreSelfComm D v → PivAutExtends D v`

The target `PivAutExtends D v := AutExtendsOnce (Xv D v)` is unchanged from main, so this is a genuine reduction
of the existing debt.

**Is `PivCoreSelfComm` a good debt?** It is not a restatement. `PivAutExtends` is about extending
`Δ`-preserving automorphisms of `π₁(X̲_v)` to `π₁(E_v ∖ {O})`. `PivCoreSelfComm` is the core property of
`π₁(C_v)`: two open injections of a compact group, agreeing over `G_v` up to conjugation by some `g`, differ by
an inner automorphism of `π₁(C_v)`. That is [AbsTopII] Cor 3.3 (i), a standard literature statement. Its
number-field analogue is already a theorem in the repo (`HemiSelfComm.hemi_selfComm`, from the rel-isom-DGC),
with exactly the same `SelfComm` shape, including the `g`-twist.

Strictly speaking, neither debt formally implies the other. "Weaker" here means that it is closer to the
literature and to proved code. The reduction to it goes through the proved `ExtendAut.exists_extend`.

**Plausibility.** After conjugating by a lift of `g` (as in `hemi_selfComm`), the statement is: an isomorphism
of open subgroups of `π₁(C_v)` over `G_L` comes from `π₁(C_v)`. This follows from the p-adic relative
Isom-version of the Grothendieck conjecture ([LocAn] Thm A) together with `C_v` being a core. The core
condition needs `j(E) ∉ excJ`. For exceptional `j`, extra automorphisms of `C` could break `SelfComm`. For
initial Θ-data this is available: `DStarCore.j_notMem_excJ` derives it from `CanLift27ArithNonCM`, and IUT I
Def 3.1 makes `C_K` a `K`-core anyway. So `PivCoreSelfComm D v` is plausibly true for every `D`.

Non-blocking suggestion: say this in the `PivCoreSelfComm` docstring and debts line. It is true because
`j(E_v) = j(E_F) ∉ excJ`, and the debt would be false for an arbitrary `E`. That way nobody generalises it to
an arbitrary `E`, the same pitfall as `AutNFConj`.

### The case split on the slimness of `π₁(C)` (`autExtendsOnce_of_core`)

I checked the mathematics; it is correct.

- **`π₁(C)` slim.** `exists_extend_of_open` gives `β ∈ Aut π₁(C)` extending `α` along `j = piToCore ∘ piToOnce`.
  Then `le_map_of_odd_relIndex` says: `Y = π₁(E∖O)` has index 2, so `β(Y)` is normal of index 2. Hence
  `[Y : Y ∩ βY]` divides 2. It also divides `[Y : π₁(X)]`, which is odd, because `π₁(X) = β(π₁(X)) ≤ βY`.
  So `Y ≤ βY`, and the same holds for `β⁻¹`. Restriction (`exists_restrict_of_maps_range`) then gives `β'`.
  `Δ`-preservation transfers through `piConstX_piToCore`.
- **`π₁(C)` not slim.** We have `z ≠ 1` centralising an open `U`. Then:
  - `z ∉ Y`, by slimness of `Y` applied to `U ∩ Y`;
  - conjugation by `z` preserves `Y` (normal), and `x⁻¹ (z x z⁻¹)` centralises the open subgroup
    `V0 ∩ c_x⁻¹(V0)` (`comm_aux`, which I checked by hand), so `z x z⁻¹ = x`. Hence `z` centralises `Y`;
  - in `SelfComm`, a `γ ∉ Y` can be replaced by `γz ∈ Y` (`mul_mem_iff_of_index_two`), so `Y` is itself
    self-commensurating, and `exists_extend` applies on `Y` directly.

  This removes the need for a slimness debt on `π₁(C_v)`.
- **Hypotheses at `v` are discharged.** `isSlim_pivOnce` is proved via `piXArith` and the `arithmeticExt`
  `slim_G`/`slim_delta` with `isSlimGk_padic`. `Gal(K̄_v/K_v)` is slim by cj's `isSlim_galoisGroup_padic`.
  `piToOnce_cond_Xv` supplies `hℓ, hM, hpm`. Oddness is `pivIndexOdd`.

### The odd index replaces "Δ_X is the unique torsion-free index-2 subgroup of Δ_C" (`LocalCoverIndex.lean`)

This is correct, and it is a nicer argument.

- Since `#E(k)[ℓ] ≥ ℓ²` and `#E(Ω)[ℓ] ≤ ℓ²` (elliptic-curves' `card_torsion_le_sq'`), all of `E(Ω)[ℓ]` is
  `k`-rational.
- Therefore `σ ↦ σ(Q_ℓ) − Q_ℓ mod M̄` is a homomorphism on `Hgp E 1 ⊥ false`. Its kernel is
  `Hgp E ℓ M false` (`ker_divHom`, by the definition `mem_Hgp_false`).
- Its image is a finite ℓ-group, so the index is a power of the odd prime ℓ.
- The index in the quotient `π₁ = Hgp/⟨⟨inertia⟩⟩` divides it.
- At `v`: `XKu_type` gives `ℓ` prime and `#E_K(K)[ℓ] = ℓ²`, which injects into `E_v(K_v)[ℓ]`. `five_le` gives
  `ℓ` odd.

## 3. Build

CI run 50658105388 ("Lean Action CI", `lake build --wfail`) on head f652126 succeeded:
`✔ Built Iut.Multiradial.PrimeStrip.LocalCoreExtend (43s)`, `✔ Built ...LocalCoverIndex (8.8s)`,
`Build completed successfully (12553 jobs)`. I did not build locally.

## 4. PR description

The PR body is stale. It says "work in progress, nothing is proved yet". The last commit message (f652126)
is accurate, and I checked it against the code. The manager should replace the body with the summary below.

## 5. Conventions and duplication

- Naming, docstrings and the module-doc style match the PrimeStrip files.
- `isSlim_of_ker'` duplicates `HodgeTheater.isSlim_of_ker`, but the primed version exists because of different
  hypotheses, and the docstring says so. This is minor and not blocking.
- Small doc nit: the module title says "`C_v = X_v / {±1}`", where `X_v` means `E_v ∖ {O}`, consistent with
  the MR9 notation. This is fine.

## Expected conflicts with PR #31 (wave 7 track C, head 9fe8099)

`git merge-tree` reports content conflicts in `Iut/Multiradial/ROADMAP.md`, `Plans/MR9Plan.md` and
`scripts/debts.txt` (both PRs append at the same places). `Iut.lean` merges cleanly.

In `debts.txt`, both PRs edit the `PivAutExtends` line. #30 sets it to 17 (+9) and #31 to 10 (+2 pass-through
consumers). After merging both, the count must be **19** (8 + 9 + 2). Re-check with
`git grep -w -c PivAutExtends -- 'Iut/*.lean'`. Keep both comment blocks and the new lines `PivCoreSelfComm 6`,
`AutPreservesNFPoints`, `LocalNFStageConj`, etc.

## Summary for the manager (usable as the final PR description)

**Wave 6 track A: `PivAutExtends` reduced to `PivCoreSelfComm` (self-commensuration of π₁(C_v)); `PivIndexOdd` proved**

Proved (no sorry/axiom/native_decide, no new hypotheses besides the one debt below):
- `PrimeStrip/LocalCoreExtend.lean`:
  - the core `C = coreOrb E = (E, 1, ⊥, ±)`, and `piToCore : π₁(E ∖ {O}) ↪ π₁(C)`, an open embedding with
    image of index 2 (`index_range_piToCore`, from cj `hemi_orbiIncl`), compatible with `piConstX`;
  - group theory: `le_map_of_odd_relIndex`, `exists_restrict_of_maps_range`, and `exists_extend_of_open`
    (`ExtendAut.exists_extend` along an open embedding);
  - `isSlim_oncePunctured` (π₁(E ∖ {O}) is slim over a field with slim `G_K`, via `piXArith`);
  - **`autExtendsOnce_of_core`**: `AutExtendsOnce X` from slim π₁(E ∖ {O}), slim `Gal(k̄/k)`,
    `SelfComm (prCore X.E)` and odd `[π₁(E ∖ {O}) : π₁(X)]`. The proof splits on whether π₁(C) is slim:
    - if it is, extend to π₁(C) and restrict, with an index count in place of "Δ_X is the unique torsion-free
      index-2 subgroup of Δ_C";
    - if not, a central `z ∉ π₁(E ∖ {O})` makes π₁(E ∖ {O}) itself self-commensurating.
  - At `v`: `isSlim_pivOnce` and `pivAutExtends_of_core`.
- `PrimeStrip/LocalCoverIndex.lean`:
  - `odd_index_piToOnce`: E(Ω)[ℓ] is rational by `card_torsion_le_sq'`, so `σ ↦ σ(Q_ℓ) − Q_ℓ mod M̄` has a
    finite ℓ-group image;
  - **`pivIndexOdd`** (`PivIndexOdd D v` is a theorem);
  - **`pivAutExtends_of_selfComm : PivCoreSelfComm D v → PivAutExtends D v`**.

Debts (`scripts/debts.txt`):
- New: `PivCoreSelfComm` (6). This is π₁(C_v) self-commensurating over G_v, [AbsTopII] Cor 3.3 (i) at K_v. Over
  number fields the same statement is the proved `HemiCore.hemi_selfComm`. Over K_v it should follow from the
  p-adic rel-isom-DGC ([LocAn] Thm A) and the core property of C_v, which needs j(E) ∉ excJ (true for initial
  Θ-data).
- `PivAutExtends` 8 → 17. The new occurrences are conclusions of the reduction and docstrings, with no new
  consumers. It stays a named debt, now derivable from `PivCoreSelfComm`.
- Discharged: none. `DeltaCharacteristicEt` at V^bad is not attempted. `FieldLiftEtAlg`, `FieldLift`,
  `PFixedLift` and `TauLift` remain.

CI (`lake build --wfail`) is green on f652126.

Conflicts with PR #31 are in ROADMAP.md, MR9Plan.md and debts.txt. After merging both, `PivAutExtends` must be
19.

No required changes. Optional: mention in the `PivCoreSelfComm` docstring and debts line that its truth relies
on `j(E_v) ∉ excJ` (C_v a core), so it must not be assumed for an arbitrary `E`.

VERDICT: APPROVE f652126a12872274d3d39b4ee65554317eaf184c
