Independent review of lana-agents/iut PR #27 at 791d040b625d9eecb218eafa581c90fbfd8e2b89

Reviewer: independent agent (orchestra). Base `main` = 26586e1, which is also the merge base. The real diff
has 9 files and about 420 added lines: `Iut.lean`, `PrimeStrip/LocalArithBridge.lean` (new),
`Thm19/ArithBridge{,Decomp,Gk}.lean`, `Cusp/Cor37c.lean`, `ROADMAP.md`, `Plans/MR9Plan.md` and `scripts/debts.txt`.
A stale `origin/main` makes the diff look like 53 files. That is an artefact.

## Summary for the manager

- **Steps (a)/(b)/(c) of `FieldLiftEtAlg`:**
  - **(a) is only partly done.** The plan defines (a) in `MR9Plan.md`, "Wave 3", item (a): the bridge
    from `π₁(X̲_v)` (the level-ℓ cover `Xv D v`) to cj `arithmeticExt`, including the open-subgroup bridge and the
    identification of `localize` with `bcExt`. What the PR proves, fully and with no sorry, axioms or hidden
    hypotheses:
    - the bridge for **`X = E ∖ {O}`** over any char-0 `K` with slim `G_K`: `piXArith`, `pr_piXArith` and
      `pr_piXArith_eq_one_iff`;
    - `kbarHemi_piConstX` and `piConstX_eq_one_iff`;
    - the generalisation of `ArithBridge*` and `Cor37c` from `[NumberField K]` to `[CharZero K] [IsSlimGk K Ω]`.

    Two parts of (a) are not done: the passage from `π₁(E_v ∖ {O})` to `Π_v = π₁(X̲_v)`, and `localize`/`bcExt`.
    The PR text and the module docstring say the open-subgroup passage remains. The `localize`/`bcExt` part is
    not mentioned again; it is implicitly subsumed.
  - **(b) is not attempted.** That step is: NF-points go to NF-points.
  - **(c) is not attempted.** That step is the local `RecTripleIso`, i.e. the local `exists_conj_of_aut`.
    The work on `AutConj.lean` that the implementing agent mentioned is **not** in the PR: the diff does not
    touch `Thm19/AutConj.lean`.
- **Debts discharged: none.** `FieldLiftEtAlg`, `FieldLift`, `FieldLiftNF`, `FieldLiftEt`, `PFixedLift`, `TauLift`
  and `TempAutExtends` all remain. The PR title, the description, the module docstring, the ROADMAP entry and the
  MR9Plan entry all say so explicitly (in bold). **There is no overclaim.**
- `scripts/debts.txt` raises two maxima by 1 each, and both are explained in the file:
  - `FieldLiftNF` +1: the `import …FieldLiftNF` line.
  - `FieldLiftEtAlg` +1: the conclusion of `fieldLiftEtAlg_of_conjConst`.

  I checked that `scripts/shell_lint.sh --debts` passes at the PR head and on the merge with main.

## 1. Shells / trust escapes

- None of `sorry`, `admit`, `axiom`, `native_decide` or `opaque` appears in the added lines. No new structure
  fields, so the allowlist is unchanged.
- Four theorems take hypotheses. All of them are conditional reductions that are clearly labelled, and none
  is consumed downstream:
  - `fieldLiftAlgOf_piToGX_of_conj (h : ConjConst X)`
  - `fieldLiftEtAlg_of_conjConst (h : ConjConst (Xv D v))`
  - `conjConst_oncePunctured_of_conj (h : …)`
  - `fieldLiftAlgOf_oncePunctured_of_nfConj (hΔ …) (h …)`

  No unconditional statement gains an input. `ConjConst` and `NFConj` are `def`s (Props), not structure
  fields. `ConjConst (Xv D v)` is at least as strong as `FieldLiftEtAlg D v`, so `fieldLiftEtAlg_of_conjConst` is
  a restatement step, not progress on the mathematics. The PR presents it that way.
- Minor (non-blocking): `fieldLiftAlgOf_oncePunctured_of_nfConj` takes `hΔ`, which says that automorphisms
  of `π₁(E ∖ {O})` preserve `Δ`. That is `DeltaCharacteristic`'s content written out inline. Because it is not
  under the debt's name, the debt ratchet does not see it. This is harmless while the lemma has no consumer.
  If a future PR uses this lemma, it should take `DeltaCharacteristic` (or a named analogue) instead.
- Minor wording issue: the claim "a definition, not assumed anywhere" means "not consumed by a downstream
  theorem". `ConjConst` *is* a theorem argument of two lemmas.

## 2. Statements

- `piXArith`, `pr_piXArith` and `pr_piXArith_eq_one_iff` together state an isomorphism of extensions over
  `G_K` (via `gkBridge`) that matches `Δ = ker piConstX` with `ker pr`. That is the right statement for the
  E ∖ {O} bridge.
- `kbarHemi_piConstX` is a genuine compatibility, proved through `galResConst_apply`, `galEquiv_apply` and
  `hemiGalEquiv_apply'`. It is not true by definition.
- The generalisation of `ArithBridge*` is sound: the old proofs only used `NumberField` to get `IsAlgebraic ℚ`.
  They are replaced by `K`-algebra-hom arguments (`σc_algebraMap_K`, `exists_algebraMap_eq_σc_of_mem_kbar`,
  through `exists_algebraMap_eq_of_isAlgebraic_Omega`). Number-field callers still build (CI).
- Note (non-blocking): the description says the hypothesis of `conjConst_oncePunctured_of_conj` is "the shape
  of the conclusion of `exists_conj_of_aut`". That is true of the conclusion. However, `exists_conj_of_aut` only
  gives it for **Δ-preserving** `αX` (`hαX`), while the hypothesis `h` quantifies over all `αX`. So even
  globally, `exists_conj_of_aut` does not plug in without `DeltaCharacteristic`. The later `NFConj` variant
  handles this correctly with `hΔ`.
- `ConjConst` is plausible for `p`-adic `k`, so the route is not vacuous. Ring automorphisms of `\bar{ℚ}_p` are
  continuous, so the statement asks for conjugation by an element of `G_{ℚ_p}`. That is what [AbsTopIII]
  Thm 1.9 / Cor 1.10 give for curves of strictly Belyi type.

## 3. Build

- PR CI run 50587131203 (Lean Action CI, `lake build --wfail`) on the PR merge commit **succeeded** and printed
  "Build completed successfully (12533 jobs)". These modules are each marked ✔: `Cor37c`, `ArithBridge`,
  `ArithBridgeDecomp`, `ArithBridgeGk` and `PrimeStrip.LocalArithBridge`.
- The branch merges cleanly into the current `main` (26586e1 is the merge base, and `main` has not moved).

## 4. PR description

The description is accurate about what is proved and is honest about what remains. It has small omissions,
none of them an overclaim:
- `NFConj`, `kbarHemiEquiv`, `piToGX_kbarHemiEquiv` and `fieldLiftAlgOf_oncePunctured_of_nfConj` are in the
  module docstring but not in the PR body.
- The body mentions only the `FieldLiftNF` +1 in `debts.txt`. The `FieldLiftEtAlg` +1 is explained only in
  `debts.txt`.

Ideally the manager adds these when merging. They do not block the merge.

## 5. Conventions / duplication

- No duplicate declarations found. `ConjConst` and `NFConj` are new, and `FieldLiftAlgOf` and `kbarEquiv` are
  reused.
- Docstrings and the ROADMAP/MR9Plan entries follow the existing style.

VERDICT: APPROVE 791d040b625d9eecb218eafa581c90fbfd8e2b89
