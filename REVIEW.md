Delta review of lana-agents/iut PR #47 at 3589babc284eedbfd403ca710f0f1d5ee531cc03 (previous review: ecf726a)

Reviewer: independent agent (orchestra). I compared head against the previous review's "Required changes".

## Required changes from the previous review

1. **Docstring rewording: done correctly.**
   - Commit 3882a87 rewrites the docstrings of `Mmod.proj_map` and `Mmod.toFmod_map`, and the docstrings of `MMOD_eq` and `MMOD_eq_MMOD`.
   - It also rewrites the "Unconditional" bullets in both module docstrings (`Mod.lean`, `NumberField.lean`).
   - They now say the compatibility holds **by construction** (model invariant set, trivial `N`-action).
   - They say it is **not** a proof of the coricity of IUT I Ex 5.1 (v), III Thm 3.11 (iii)(d) or Prop 3.10 (i) for the reconstructed `F_mod`. They say this needs the reconstruction algorithms on an abstract `π₁`.
   - `prop37i`'s docstring now says it is a composition of `starModEquivC` and `TorsorFrob.equivModel` at the model base.
   - **Leftover:** `scripts/debts.txt:209` (the comment added by this PR) still says "The coricity Mmod.proj_map, MMOD_eq and Mmod.nonInterference are unconditional." This is a comment only and cannot break any check. It is the one place the old claim survives. Please reword it.
2. **Plan status: done.**
   - `Plans/MR30Phase1.md` WP-C status now reads "partly done".
   - The deliverables "via `recFunctionField`", `F^⊩_mod` and `Prime ≅ V` on an abstract `D^⊚` are listed as open.
   - A new package WP-C2 holds them. It also covers the real coricity and the `V^arc` part.
   - WP-RAW now depends on C2 (§4), and §6 point 1 lists C2.
3. **Plan §1: done.** The `Input` argument is now based on the quoted text of Thm 3.11 (i) ("in the procession of `D⊢`-prime-strips `Prc(n,∘D⊢_T)`"). The parenthetical states that `proj_map` and `MMOD_eq_MMOD` hold by construction and are not evidence. The fallback paragraph is kept.
4. **PR body: NOT done.** `gh pr view 47` still shows the old "Work in progress" body. It still says `Mmod.proj_map` is "(unconditional) … i.e. `F_mod^×` is coric". It lists M_MOD, Prop 3.10 (ii), Prop 3.7 and the `Input` question as future work. The summary below should replace it.

## Nothing else changed

- `git diff ecf726a 3882a87` touches exactly four files: the three Lean docstrings (one `-- TODO` comment on `HShell`, which points to `LogShell/Frame.lean` `Shell` of #43, was added as well) and `Plans/MR30Phase1.md`.
  - There are no code or proof changes.
  - The only other additions are the WP-C2 plan lines.
- `git diff 3882a87 3589bab` is exactly the merge of main up to 155eed8:
  - `Iut/EtaleTheta/Env/Genuine.lean`, `PrimeStrip/ArcLogShell.lean`, `PrimeStrip/VdashGroupoid.lean`, `Main.lean`, `Iut.lean`, `ROADMAP.md`, `EtaleTheta/README.md`, `Plans/MR30Phase1.md` (+8 lines), `scripts/debts.txt`.
  - The PR's own Global files, its `Iut.lean` imports and its debts lines (`hDGC` 356, `hEl` 44 and the comment) are all kept. Main's debts and plan additions are kept too.

## Checks

- `scripts/shell_lint.sh --debts`: passes (rc 0), run at the head.
- `scripts/check_root_imports.sh`: "No update necessary" (rc 0), run at the head.
- CI on 3589babc: `build`, `changes` and `import-order` succeeded. The three lake-cache jobs were skipped (as on the previous head).
- **The head is behind main.** Main is now 8b0b88e (it includes #43, #44 and #48).
  - A trial merge of `origin/main` into the head conflicts in `scripts/debts.txt`; `Iut.lean` and `Plans/MR30Phase1.md` auto-merge.
  - The conflict is in the debts lines and the trailing comment block. The resolution is mechanical: recount `hDGC` and `hEl` with `shell_lint.sh --debts` after the merge.
  - It is not caused by this PR's fixes. The PR will need one more merge of main at integration time, and the debt counts must be rechecked then.

## Summary for the manager (usable as the final PR description)

> **MR30 WP-C: global data (c) as functors of `D^⊚` (IUT I Ex 5.1; IUT III Prop 3.7 (i), 3.10 (ii)); `Input` question settled**
>
> New files in `Iut/Multiradial/Global/`:
> - `DCirc.lean`: `DCircCat D` is a groupoid (morphisms are `CatIsom`).
> - `Contracted.lean`: `HShell`, the contracted product of identifications `X ≌ B(G)⁰` with a datum `S`, over a group `H` acting through `H →* Aut(G)`. It is functorial in `CatIsom`. Variant of WP-A1's `Shell` (#43), to be unified once #43 is on main (TODO in the file).
> - `Mod.lean`: `M^⊛_mod(†D^⊚)` is the model `(F̄^×)^{π₁(C_{F_mod})}` read on `A` through `A ≌ B(π₁(C̲_K))⁰` over `N(π₁(C̲_K))`. This is transport of structure: the reconstruction algorithms (`recFunctionField`) are **not** applied to an abstract `π₁`.
>   - `MmodFunctor : DCircCat D ⥤ Type`.
>   - `Mmod.proj_map`: compatibility with all isomorphisms holds **by construction** (`N` acts trivially on the invariants). It is **not** a proof of the coricity of IUT I Ex 5.1 (v) / III Thm 3.11 (iii)(d).
>   - `Mmod.projEquiv : Mmod D A ≃ F_mod^×` under `hEl`, `hDGC`, `hS`, `hj` (through `exists_normCK_eq`); `F_mod^× ≅ (F̄^×)^{π₁}` by infinite Galois theory.
> - `NumberField.lean`: `MMOD A ⊆ ∏_{V^non} K_v` (the same set for every `A`, by construction); Prop 3.10 (ii) transported from `LogLink.nonInterference_sect`; Prop 3.7 (i) at the model, composed from `starModEquivC` and `TorsorFrob.equivModel`.
>
> Plan §1: `Input` stays `Prc(n,∘D⊢_T)`, based on the text of Thm 3.11 (i). The fallback is documented.
>
> **WP-C is partly done.** New package **WP-C2** (WP-RAW depends on it): `recFunctionField` on an abstract `D^⊚`, `F^⊩_mod`, `Prime ≅ V`, `F^⊛_MOD` on an abstract `D^⊚`, the real coricity, the `V^arc` part. The embedding into `∏ I^ℚ(P_v)` belongs to WP-A3/RAW.
>
> Debts: `hDGC` 348 → 356 and `hEl` 37 → 44 (pass-through, no new names). No sorry, axiom, opaque or native_decide. CI green.

## Required changes

1. Update the PR body (item 4 above). The summary above can be pasted.
2. Reword `scripts/debts.txt:209`, which still calls `proj_map` / `MMOD_eq` "unconditional" coricity, to "hold by construction". This is the one leftover from required change 1.

Both are text-only. The Lean code is unchanged since the previously reviewed head and CI is green.

VERDICT: CHANGES NEEDED
