Delta review of lana-agents/iut PR #29: 48a81a6 → 151bb82564dca4e52570936562cac82956306a6e

Scope: `git diff 48a81a6 151bb82` (one commit, "Track LocalNFConjAt and AutNFConj debts; fix stale
docstrings and plan text"). It touches 3 files, +15/−7: `PrimeStrip/LocalOpenBridge.lean` (module
docstring only), `Plans/MR9Plan.md` and `scripts/debts.txt`. The previous review is `REVIEW.md` on
`reviews/iut-pr29`.

## 0. Only docstrings and comments changed in Lean code

- The only `.lean` file in the delta is `LocalOpenBridge.lean`. All 4 hunk lines are inside the
  module docstring `/-! … -/` (lines 26, 40–42, 51–52). No declaration, statement or proof changed.
- No `sorry`, `axiom` or `native_decide` was added.

## 1. Required change 1 (debt tracking): done

- `scripts/debts.txt` has new lines `LocalNFConjAt 4` and `AutNFConj 6`, and `LocalNFConj` is
  lowered 8 → 7.
- I recounted at 151bb82 exactly as `check_debts` in `scripts/shell_lint.sh` does
  (`grep -rw --include='*.lean' -- NAME Iut Iut4Sec1 | wc -l`):

  | name | count at 48a81a6 | count at 151bb82 | debts.txt |
  |---|---|---|---|
  | `LocalNFConj` | 8 | 7 | 7 |
  | `LocalNFConjAt` | 3 | 4 | 4 |
  | `AutNFConj` | 5 | 6 | 6 |
  | `hDGCp` | – | 23 | 23 |
  | `DeltaCharacteristicEt` | – | 10 | 10 |
  | `PivAutExtends` | – | 8 | 8 |

- All counts match exactly. `scripts/shell_lint.sh --debts` passes with no "spread" or "shrank"
  message: `shell_lint: named debts checked against scripts/debts.txt`, exit 0.
- The +1/−1 moves come only from the docstring edit. Line 26 changed from `LocalNFConj E` to
  `AutNFConj E`, which gives `LocalNFConj` −1 and `AutNFConj` +1. Line 40 now mentions
  `LocalNFConjAt`, which gives +1. That line also still contains `LocalNFConj`, so there is no
  change for that name there. The debts comment says this ("A further -1 on LocalNFConj is a
  docstring edit").
- The debts comment says the 10 → 8 drop "is NOT a reduction, it is a move of the two consumers …
  to the alias LocalNFConjAt". The `AutNFConj` line says it must not be assumed for an arbitrary
  `E`. With these lines in the ratchet, new consumers of the alias or of `AutNFConj` would now fail
  the lint.
- `Plans/MR9Plan.md` ("Wave 6", Debts) now says that `LocalNFConj` 10 → 8 is **not a reduction**
  but a move to the alias, and that both names are now tracked.

## 2. Required change 2 (stale `LocalOpenBridge.lean` docstring): done

- Line 26: `LocalNFConj E` → `AutNFConj E`. This is correct, because the generic lemma
  `fieldLiftAlgOf_of_autExtendsOnce` takes `AutNFConj X.E`.
- Line 40: now reads "`LocalNFConjAt D v` (the debt `LocalNFConj` at `K_v`, `E_K`)".
- "Not done here": it now names the second half of step (b) and step (c). It also says the first
  half of step (b) lives in `PrimeStrip/LocalNFPoints.lean`.

## 3. Build

- CI run 50643082964 ("Lean Action CI", `pull_request`, head_sha 151bb82564dc…) concluded
  **success**.
- The `Build` step runs `lake build --wfail`. The log shows
  `✔ Built Iut.Multiradial.PrimeStrip.LocalOpenBridge` and
  `Build completed successfully (12540 jobs)`.
- I did not build locally. That is not needed, because only docstrings changed.

## 4. Remarks (non-blocking)

- `Plans/MR9Plan.md:2386` (Wave 5, "The transfer" bullet) still says
  "`LocalNFConj (Xv D v).E` ⟹ `FieldLiftEtAlg D v`". The fix commit renamed `LocalNFConj E` to
  `AutNFConj E` two lines above, in the same bullet. It would be more consistent to also write
  `LocalNFConjAt D v` here. This is historical plan text and nothing uses it, so it does not block.
- The plan's Wave 6 Debts line says "`LocalNFConj` 10 → 8". The final recorded value is 7, because
  of the docstring −1. `debts.txt` explains this, and the plan does not need to.

## Summary for the manager (usable as the final PR description)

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

Debts: none discharged, none added (`scripts/debts.txt`, checked by `scripts/shell_lint.sh --debts`).
- `hDGCp` 17 → 23;
- `DeltaCharacteristicEt` 9 → 10;
- `PivAutExtends` 7 → 8.
- `LocalNFConj` 10 → 7 is **not a reduction**. The two consumers `fieldLiftEtAlg_of_localNFConj(_good)`
  moved to the alias `LocalNFConjAt` (the same debt at `K_v`, `E_K`), and one docstring mention
  moved to `AutNFConj`.
- New tracked lines: `LocalNFConjAt` 4 and `AutNFConj` 6. `AutNFConj` is the unrestricted body and
  must not be assumed for an arbitrary `E`.

`FieldLiftEtAlg`, `FieldLift`, `PFixedLift` and `TauLift` remain open.

VERDICT: APPROVE 151bb82564dca4e52570936562cac82956306a6e
