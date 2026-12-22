Independent review of lana-agents/iut PR #51 at b0aa57cb0dbac9cbf8a3ddc4b783c5cf3dfb34e5

Scope: `git diff origin/main...b0aa57c` (main = dbc8912). The changed files are `Iut.lean` (+1 import),
`Iut/Multiradial/MonoTheta/Genuine.lean` (new, 375 lines), `Plans/MR30Phase1.md` (status of WP-B0, table row #13,
WP-B0b steps) and `scripts/debts.txt` (4 new debts plus recounts).

## Checks run

- CI on the head b0aa57c (run 51142027879): `build` success (`✔ Built Iut.Multiradial.MonoTheta.Genuine`,
  `Build completed successfully (12583 jobs)`), plus `import-order` and `changes`. The lake-cache jobs were skipped.
  I did not build locally because CI already built this exact head.
- `scripts/shell_lint.sh --debts`: rc 0. `scripts/check_root_imports.sh`: no update necessary. The sorted
  `git ls-files 'Iut/*.lean'` matches the `import Iut.*` lines of `Iut.lean`.
- Diff grep: no `sorry`, `admit`, `axiom`, `native_decide`, `opaque` or `implemented_by`. No allowlist changes.
- Checked the statements against [EtTh] Cor. 2.18 and 2.19 (`references/etth.txt` l.3131–3500).

## Assessment

**Genuineness (L1–L3).** The construction is genuine.
- `augV` is the tfg augmentation composed with the canonical `pivEquivTemp`, which is `equivOfEq` followed by
  `temperedPi1EquivGalois`. No isomorphism is chosen.
- `piYV` and `piYddV` are kernels of `chiTemp` and `(chiTemp, epsTemp)` from the merged `PrimeStrip/PivTate.lean`.
  The only `choose` there is the square root `γ` and `q^{1/2}`, and the kernels do not depend on that choice.
- `μ_N`, `psiMu` and `contCocycles` are canonical. The side conditions are proved without hypotheses.
- This is a real improvement over PR #40's `monoThetaEnvTemp`.

**The theta class is still an input.** This is honestly stated in the module doc, the `envD` and `envDTemp`
docstrings, the plan and the PR body.

**Debts.**
- `EtThCor218` is `AutLiftsToEnv` at the genuine setting. It matches Cor. 2.18(i)+(iv) in the form already accepted
  for PR #40 (`TempThetaAutLift`), and it is scoped per class in both the docstring and debts.txt.
- `EtThCor218i` is Cor. 2.18(i) for `Π_Y̲`, `Π_Ÿ̲`. It involves no class.
- `EtThCor219` is `EtThCor219Cyc ∧ ThetaAutLift`. Its scope is stated.

**Proved results.**
- `etThCor218_of_etThCor219` is substantive (MR15's `autLiftsToEnv_of_thetaAutLift`).
- `etThCor219Cyc_of` is substantive, but it is a *reduction* (see item 4 below).
- `exists_iso_envD` and `cyclotomicRigidity_envD` are only re-packagings of the debts (item 2).
- `envDTemp_eq_envD` is `rfl` (item 2).

## Required changes

1. **Stale declaration names in the module docstring** (`MonoTheta/Genuine.lean`, "Consequences"):
   - `etThCor218i_of_etThCor218` does not exist. The actual theorem is `isCharacteristicT_piYV_of_etThCor218`, and it
     gives only the `Π_Y̲` half of `EtThCor218i`, not `Π_Ÿ̲`. Fix the name and do not claim the full `EtThCor218i`.
   - `etThCor219_cyc_of` should be `etThCor219Cyc_of`.
2. **By-construction disclosure in the declaration docstrings** (the same fix earlier PRs needed):
   - `envDTemp_eq_envD` holds by definition (`rfl`). Its docstring must say so.
   - `cyclotomicRigidity_envD` is `h.1`, the first conjunct of the debt `EtThCor219`. Say "restatement of the
     cyclotomic conjunct of the debt".
   - `exists_iso_envD` is `exists_iso_envOf h α _ _`, i.e. the debt `EtThCor218` transported along the canonical
     identification. Its content is the debt.
   - `envDIso` is `envOfIso`, an isomorphism by construction. Say so.
3. **`EtThCor219Cyc` is a per-class statement but is not scoped.**
   - Its docstring and its debts.txt line ("helper definition; follows from …") must say that it is intended (expected
     true) only for `x` = the theta class mod `N`.
   - It is not expected to hold for a general `x`. Its only justification, `etThCor219Cyc_of`, needs the vanishing
     `hx13` of the class on `thetaKV` ([EtTh] Prop. 1.3), which holds only for the theta class.
4. **"Not vacuous" overclaim.** This appears in the `etThCor219Cyc_of` docstring, the module doc, plan §4, the PR body
   and the final commit message.
   - `etThCor219Cyc_of` derives `EtThCor219Cyc` from hypotheses that are **not proved**: `FISlim Π_Y̲` (a debt),
     `G_{K_v}` centre-free, `Π_Y̲ ↠ G_{K_v}`, `hLgen` and `hx13` (true only for the theta class, see item 3).
   - This shows the debt reduces to these inputs. It does not show the debt is satisfiable or non-vacuous.
   - Reword along the lines of "reduces to the hypotheses of `cyclotomicRigidity_env` (listed); these are not
     discharged here; `hx13` is WP-B0b (MR14 Prop. 1.3)".
5. **Open "(verify)" not carried into the split-off remainder.**
   - The `thetaLV` docstring says that the `Δ_Θ` of `X̲_v` itself equals [EtTh]'s `l·Δ_Θ` **(verify)**.
   - `EtThCor219` and `EtThCor219Cyc` are stated in terms of `thetaLV`, so if the identification is wrong the debt is
     about the wrong subgroup.
   - List this check as an explicit open item of WP-B0b in plan §4, and mention it in the PR description.
6. **Duplication.** `map_transportSub_eq` and `isCharacteristicT_transportSub` re-prove an existing lemma:
   `isCharacteristicT_transportSub hS e` is `fun α => transportSub_map_of_char hS α e e`, with `transportSub_map_of_char`
   in `EtaleTheta/Env/Transport.lean`. Use the existing lemma, and drop `map_transportSub_eq` or move it to
   `Transport.lean`.
7. **Update the PR description.** It still says "Status: WIP until CI is green". Replace it with the final status and
   items 1–5. The "Summary for the manager" below can be used as the new description.

## Non-blocking remarks

- **`EtThCor218i` overlaps `EtThCor219`.** `EtThCor218i` has no consumer. Its content is also contained in the
  `ThetaAutLift` conjunct of `EtThCor219`, which requires `α` to preserve `Π_Y`, `Π_Ÿ`, and also the augmentation
  (`DeltaCharacteristic`-like) and the cyclotome. It would help to say in the `EtThCor219` docstring that
  `ThetaAutLift` bundles Cor. 2.18(i) + `DeltaCharacteristic` + Cor. 2.19(iii).
- **Cor. 2.19(iii) assumptions and overlap with debt #14.**
  - Cor. 2.19(iii) assumes the theta class is "of standard type" (Def. 1.9(ii), 2.7). Mention this in the scope.
  - For the theta class, the class-level form `ThetaAutLift` is essentially [EtTh] Thm. 1.6(iii). That is planned
    debt #14 `EtThThm16` (WP-B1).
  - Plan §3.1 should note the overlap so WP-B1 does not double-count it (e.g. derive the class part of `EtThCor219`
    from `EtThThm16`).
- **`EtThCor218` and `EtThCor219` are stated in the Galois presentation `TempPiv D v`.** This is equivalent along the
  canonical `pivEquivTemp`, and the docstrings say so. Fine.

## Summary for the manager

> WP-B0a (first half of WP-B0, `Plans/MR30Phase1.md` §4): the genuine theta setting of `Π_v` at `v ∈ V^bad`, built
> from `PrimeStrip.Piv D v` alone (`Iut/Multiradial/MonoTheta/Genuine.lean`).
>
> **Built (genuine, side conditions proved):**
> - the augmentation `Π_v → G_{K_v}` through the canonical `pivEquivTemp`;
> - `μ_N` with the cyclotomic character, and all continuous Kummer cocycles;
> - `Π^tp_Y̲ = Ker χ_v` and `Π^tp_Ÿ̲ = Ker(χ_v, ε_v)`.
>
> `envDTemp hv N x` is `MonoTheta/Env.lean`'s `envD` at this setting (by definition, `rfl`). `envD hv N x` is its
> transport to `Π_v` along the canonical identification (`envDIso`, an isomorphism by construction).
>
> **Still an input (by construction):** the theta class `x ∈ H¹(Π^tp_Ÿ̲, μ_N)`. WP-B0b constructs it.
>
> **New Phase I debts** (#13, debts.txt):
> - `EtThCor218i` ([EtTh] Cor. 2.18(i), no class);
> - `EtThCor218` (Cor. 2.18(iv), per class);
> - `EtThCor219` (Cor. 2.19(i) cyclotomic + (iii) in the class-level form `ThetaAutLift`, per class);
> - the helper `EtThCor219Cyc` (per class).
>
> The per-class debts are intended (expected true) only for the theta class mod `N`.
>
> **Proved:**
> - `etThCor218_of_etThCor219` (`EtThCor219` + `FISlim` ⇒ `EtThCor218`);
> - `etThCor219Cyc_of`, which reduces the cyclotomic conjunct to the hypotheses of MR15's `cyclotomicRigidity_env`
>   (`FISlim`, `G_K` centre-free, `Π_Y̲ ↠ G_K`, a generation statement for `thetaLV`, and the vanishing of the class
>   on `thetaKV`, true only for the theta class). None of these are discharged here.
>
> `exists_iso_envD` (functoriality) and `cyclotomicRigidity_envD` are restatements of the debts.
>
> **Open for WP-B0b:**
> - the class `x` itself (comparison of `X̲_v` with MR14's `E_q ∖ {O}`);
> - Cor. 2.19(ii);
> - `hx13`;
> - checking that `thetaLV` (the `Δ_Θ` of `X̲_v`) is [EtTh]'s `l·Δ_Θ`.
>
> No `sorry`/`axiom`/`native_decide`. CI green on the head.

1. Fix the stale names `etThCor218i_of_etThCor218` / `etThCor219_cyc_of` in the module doc, and do not claim the full `EtThCor218i`.
2. Add by-construction / restatement disclosures to `envDTemp_eq_envD`, `envDIso`, `exists_iso_envD` and `cyclotomicRigidity_envD`.
3. Scope `EtThCor219Cyc` (docstring and debts.txt) to the theta class.
4. Replace "not vacuous" with "reduces to the (undischarged) hypotheses of `cyclotomicRigidity_env`" in the docstring, module doc, plan and PR body.
5. Record the `thetaLV` "(verify)" (`Δ_Θ(X̲_v)` vs `l·Δ_Θ`) as an open WP-B0b item in plan §4 and the PR description.
6. Use `transportSub_map_of_char` instead of re-proving it (`map_transportSub_eq`, `isCharacteristicT_transportSub`).
7. Update the PR description to the final status (see the Summary for the manager).
VERDICT: CHANGES NEEDED
