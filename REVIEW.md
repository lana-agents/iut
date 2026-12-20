Independent review of lana-agents/iut PR #29 at 48a81a6b29bd9647663577949068f65141ee889f

Scope: `git diff origin/main...48a81a6` (base `5594945`), 8 files, +394/−28:
`Thm19/AutConj.lean`, new `Thm19/DecompIsoPadicAut.lean`, `PrimeStrip/LocalOpenBridge.lean`, new
`PrimeStrip/LocalNFPoints.lean`, `Iut.lean`, `ROADMAP.md`, `Plans/MR9Plan.md`, `scripts/debts.txt`.

## 1. Shells and trust escapes

- The diff adds no `sorry`, `admit`, `axiom` or `native_decide`, and no new structure fields.
- The new theorems take only the named debts `hDGCp`, `DeltaCharacteristicEt` and `PivAutExtends` as
  hypotheses, plus `hE : E.Ψ₂Sq.Splits` in the generic lemmas. `hE` is legitimate: at `v` it is
  discharged by `splits_Ψ₂Sq_XKu`, which is proved from `D.global.six_torsion_rational`.
  `splits_Ψ₂Sq_of_sixTorsionRational` is a real proof: each root gives a 2-torsion point, which is
  rational.
- `map_mem_ptDecomps_padic_aut` instantiates the existing `map_mem_ptDecomps_padic_oncePunctured`
  with `ψ = autG α`. `exists_aut_bcExt_ptDecomps` conjugates the `AutExtendsOnce` extension `β` by
  `Ψ = piXArith ≫ Φ_bc`. Neither result is true by definition.
- **Trust-tracking escape (required change 1).** The debt consumed at `v` is now spelled
  `LocalNFConjAt D v`, a new `abbrev`. The ratchet in `scripts/shell_lint.sh` counts with
  `grep -rw LocalNFConj`, so it does **not** see `LocalNFConjAt`, and `LocalNFConjAt` has no line in
  `debts.txt`. The count change `LocalNFConj` 10 → 8 is therefore not a real reduction. The two
  consumers `fieldLiftEtAlg_of_localNFConj(_good)` moved to the untracked alias (`git grep -w -c
  LocalNFConjAt` = 3). New consumers of `LocalNFConjAt` could spread without failing the ratchet.
  - The same applies, more mildly, to `AutNFConj` (5 occurrences). It is the old debt body, now a
    plain definition. Its only hypothesis use is the generic reduction
    `fieldLiftAlgOf_of_autExtendsOnce (h : AutNFConj X.E)`, which is a conditional lemma and fine.
    Nothing in the ratchet would stop a later PR from taking `AutNFConj E` for an arbitrary `E`,
    which is exactly what the restriction was meant to prevent.

## 2. Are the statements the right ones?

- **`LocalNFConj` restriction (manager's check 1): faithful, no weakening of what the proof
  consumes.**
  - `LocalNFConjAt D v` unfolds to `AutNFConj ((E_K).map (algebraMap Kt K_v))`.
  - `Xv_E : (Xv D v).E = D.orb.XKu.E.map (algebraMap D.Kt (Kv D v)) := rfl`, so this is
    definitionally the old hypothesis `LocalNFConj (Xv D v).E` (old body). The proof of
    `fieldLiftEtAlg_of_localNFConj` is unchanged and CI accepts it.
  - The restricted debt is plausibly true. `(E₀ ∖ {O})_k` with `E₀` over a number field is of
    strictly Belyi type. For such curves over a finite `k/ℚ_p`, [AbsTopIII] Thm 1.9 / Cor 1.10
    reconstruct the NF-portion `\bar{ℚ}(X)` functorially in `Π_X`. `NFConj` asks only for a `σ` on
    `\bar{ℚ}` compatible with `αX`, and only for `Δ`-preserving `αX`.
  - The parameters `p`, `[Algebra ℚ_[p] k]` and `[FiniteDimensional ℚ_[p] k]` are not used in the
    body. They exist only to restrict where the debt may be assumed, which is the intent.
- **`isoOfAut` with `[CycNoExponent K Ω 3]` (manager's check 2): not a smuggled hypothesis.**
  - The section variable is introduced after `autG_pr`, so it only reaches `isoOfAut` and
    `isoOfAut_g`.
  - The only downstream caller (`AutConj.lean:174`, section `Bridge`) is over `[NumberField K]`,
    where cj's `instance cycNoExponent_numberField` fills it.
  - No `p`-adic caller of `isoOfAut` exists. `map_mem_ptDecomps_padic_aut` uses `autG`/`autG_pr`,
    which do not need the instance.
- **The second half of step (b) (manager's check 3): not silently assumed.**
  - No hypothesis of the form `ptDecompsNF → ptDecompsNF` occurs anywhere.
  - The conclusions of `map_mem_ptDecomps_padic_aut` and `exists_aut_{bcExt,piU}_ptDecomps` land in
    `ptDecomps` (all closed points), and their docstrings say so.
  - Since nothing consumes the gap, a `debts.txt` line is not needed. The record in
    `Plans/MR9Plan.md` "Wave 6" and in the module docstrings is sufficient. It explains why the gap
    needs `\bar{ℚ}`-descent of covers of `ℙ¹ ∖ {0,1,∞}` and finiteness of `Isom` schemes.
  - Suggestion (not required): when a later wave needs it as an input, introduce it as a named
    `Prop` (e.g. `AutPreservesNFPoints`) with its own debt line rather than inline.
- `exists_aut_bcExt_ptDecomps` / `exists_aut_piU_ptDecomps` are not degenerate:
  - `j` is an open embedding with `Δ_X = j⁻¹(ker pr)`.
  - `Φ` is `ker pr`-preserving and satisfies `Φ ∘ j = j ∘ α`.
  - The image condition is genuine (Thm 1.9 (a) functoriality via the `p`-adic Belyi
    cuspidalisation).

## 3. Build

PR CI run 50630771158 (Lean Action CI, `build`) **succeeded** at this head: `✔ Built` for
`Thm19.AutConj`, `PrimeStrip.LocalOpenBridge`, `Thm19.DecompIsoPadicAut` and
`PrimeStrip.LocalNFPoints`, then `Build completed successfully (12540 jobs)`. I did not build locally.
I ran `scripts/shell_lint.sh --debts` locally on the PR tree, and it passes.

## 4. PR description

- It is accurate about what is proved and what is not (second half of (b), step (c)), and about
  `FieldLiftEtAlg`/`FieldLift`/`PFixedLift`/`TauLift` remaining open.
- The debt table entry `LocalNFConj 10 → 8 (restriction)` is misleading (see 1). The real change is
  that two consumers moved to `LocalNFConjAt`.

## 5. Conventions and duplication

- No duplication found. `exists_openEmbedding_once_bcExt` is now derived from the new
  `exists_piEquiv_once_bcExt`, which is good.
- **Stale docstrings (required change 2).** The module docstring of
  `PrimeStrip/LocalOpenBridge.lean` still uses the old form:
  - line 26: "`(LocalNFConj E)`" (should be `AutNFConj E`);
  - line 40: "`LocalNFConj (Xv D v).E`" (should be `LocalNFConjAt D v`, i.e. `LocalNFConj` for
    `K_v`, `E_K`);
  - line 50: should say that the first half of step (b) is now in `LocalNFPoints.lean`.

## Expected conflicts with wave 6 track A (`PivAutExtends`)

- `PrimeStrip/LocalOpenBridge.lean`: the `AtV` section, around `PivAutExtends`, `LocalNFConjAt` and
  `fieldLiftEtAlg_of_localNFConj`, plus the module docstring.
- `scripts/debts.txt`: the `PivAutExtends` line (this PR raises it to 8 because of the consumer
  `exists_aut_piU_ptDecomps`). If track A discharges or reduces `PivAutExtends`, that consumer's
  `hext` must be updated as well.
- Tails of `Plans/MR9Plan.md` and `Iut/Multiradial/ROADMAP.md` (both append a wave 6 section/bullet).
- Possibly `Iut.lean` imports.

## Summary for the manager (usable as the final PR description, after the fixes)

**Wave 6, track B: `FieldLiftEtAlg` step (b), first half; `LocalNFConj` restricted (step (c) not discharged)**

Continues the `FieldLiftEtAlg` plan (`Plans/MR9Plan.md`, "Wave 6").

Proved (no new hypotheses):
- `Thm19/AutConj.lean`: `autG` now holds over any `K` of characteristic 0 with slim `G_K` (before:
  number fields only). `isoOfAut` takes `[CycNoExponent K Ω 3]`, an instance over number fields; its
  only caller is over number fields.
- `Thm19/DecompIsoPadicAut.lean`, `map_mem_ptDecomps_padic_aut`. Setting: `X = (E ∖ {O})_K`, with
  `K/ℚ_p` finite and `E` over a number field with rational `E[2]`. Then every continuous
  `Δ`-preserving automorphism of `Π_X` maps `ptDecompsNF` into `ptDecomps`. Input: `hDGCp`.
- `PrimeStrip/LocalNFPoints.lean`:
  - `splits_Ψ₂Sq_of_sixTorsionRational`;
  - `splits_Ψ₂Sq_XKu` (`E_K[2]` is rational, from the Θ-data);
  - `exists_aut_bcExt_ptDecomps` and `exists_aut_piU_ptDecomps`. These give an open embedding
    `j : Π_v ↪ Π_U` with `Δ_v = j⁻¹(ker pr)`. Every `α ∈ Aut(Π_v)` is `j`-compatible with a
    `ker pr`-preserving `Φ ∈ Aut(Π_U)`, and `Φ` maps NF-point decomposition groups to point
    decomposition groups. Inputs: `DeltaCharacteristicEt`, `PivAutExtends`, `hDGCp`.
- `LocalOpenBridge.lean`: `exists_piEquiv_once_bcExt`.

Not proved:
- The second half of step (b): `Φ(ptDecompsNF) ⊆ ptDecompsNF`. It needs `\bar{ℚ}`-descent of covers
  of `ℙ¹ ∖ {0,1,∞}` and finite `Isom` schemes, neither of which is available. It is not assumed
  anywhere and is recorded in the plan.
- Step (c), `LocalNFConj`: not discharged and not reduced.

`LocalNFConj` restricted (review remark on #28):
- The old body is now the plain definition `AutNFConj`.
- The debt is `LocalNFConj p k E₀ := AutNFConj (E₀.map (algebraMap K₀ k))`, for `k/ℚ_p` finite and
  `E₀` over a number field.
- `LocalNFConjAt D v` is its instance at `K_v`, `E_K`. It is definitionally the hypothesis consumed
  before (`Xv_E` is `rfl`), so `fieldLiftEtAlg_of_localNFConj(_good)` needs nothing weaker or
  stronger.

Debts: none discharged, none added. Counts change as follows:
- `hDGCp` 17 → 23;
- `DeltaCharacteristicEt` 9 → 10;
- `PivAutExtends` 7 → 8;
- `LocalNFConj` 10 → 8, together with the new tracked alias `LocalNFConjAt` at 3 (and `AutNFConj`,
  if tracked).

`FieldLiftEtAlg`, `FieldLift`, `PFixedLift` and `TauLift` remain open.

## Required changes

1. Make the debt ratchet see the consumers of `LocalNFConjAt`: add a `debts.txt` line for
   `LocalNFConjAt` (current count 3), or rename it so that `grep -w LocalNFConj` matches. Also
   consider tracking `AutNFConj` (count 5), so that it cannot later be assumed for an arbitrary `E`.
   Then correct the debt table in the PR description, `Plans/MR9Plan.md` ("Wave 6", Debts) and the
   `debts.txt` comment: the drop to 8 is a move to the alias, not a reduction.
2. Update the stale module docstring of `PrimeStrip/LocalOpenBridge.lean` (lines 26, 40, 50) to the
   new names `AutNFConj` / `LocalNFConjAt`, and to the fact that step (b)'s first half now exists in
   `LocalNFPoints.lean`.

VERDICT: CHANGES NEEDED
