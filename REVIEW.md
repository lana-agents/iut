Independent review of lana-agents/iut PR #52 at a92452fab18bd434df798c570f924937380ff00d

Scope: `git diff origin/main...a92452f` against main `dbc8912`. Five files changed:
`Iut.lean` (+1 import), `Iut/HodgeTheater/TempSlotModel.lean`, new `Iut/Multiradial/Theater/HT.lean`
(337 lines), `Plans/MR30Phase1.md` and `scripts/debts.txt`.

## Checks run

- **CI on the head:** all checks pass. Lean Action CI run 51156853426: `build` SUCCESS, with
  `✔ Built Iut.HodgeTheater.TempSlotModel`, `✔ Built Iut.Multiradial.Theater.HT` and
  `Build completed successfully (12584 jobs)`. `import-order` and `changes` are SUCCESS; the
  lake-cache jobs were skipped. I did not build locally, because CI already covers the changed
  modules and the modules that use them (`TempEnv`, `MonoTheta/Env`).
- `scripts/shell_lint.sh --debts`: passes, with no "spread" and no "shrank" message, so the
  recounted maxima in `debts.txt` are exact.
- `scripts/check_root_imports.sh`: "No update necessary".
- The diff adds no `sorry`, `admit`, `axiom`, `native_decide`, `opaque` or `unsafe`.
- The diff adds no new debt names and does not touch the allowlist. No new line in the two Lean
  files is over 100 characters.

## Findings

### 1. No shells or trust escapes: OK, with the remainder deferred honestly

- `HT` has two Prop fields, `isNF` and `isEll`. They are the same defining conditions as in the
  merged `DHT` (Def 4.6 (ii), Def 6.11 (ii)), not theorems.
- `tempSlotV` uses the genuine `PrimeStrip.tempFrobV`, which no longer has a field parameter
  (𝕂_v = `KbarCompl`, `PivTateFrob.lean:174`). That makes this a real improvement: `ThetaHT` is no
  longer instantiated on an abstract slot.
- The `TempSlotModel` change (`Comp v := ∀ hv : v ∈ V^bad, TempComp T v hv`) is honest:
  - the docstring says that at `v ∉ V^bad` there is only the empty function, and that its hull
    class is `refl`;
  - `ThetaHT` only reads the slot at `V^bad` (`temp : ∀ v, v ∈ D.VBad → T.Comp v`);
  - `tempSlot_eval_bijective` is trivial, but it is a helper lemma and is not presented as a result.
- The main theorems still assume IUT-internal statements:
  - `HT.isoToD_bijective` and `HT.nonempty_iso` take `hT : (tempSlotV D).Cor53iv`
    (IUT I Cor 5.3 (iv)), which is an existing debt line;
  - `cor53iv_tempSlotV` takes `hrig` (`AutRigid`, not a debts.txt name; the same shape as the
    existing `tempSlot_cor53iv`) and `TempAutLift`;
  - `_phase1` takes `TauLift` at `V^bad`.

  The plan entry says Cor 5.3 (iv) is to be proved in WP-H2 and "May need splitting". The PR
  splits it as WP-H2b and records it in §3.2 and §4 of the plan, in the module docstring and in
  the final-status commit. This is acceptable as a split.
- `isoToD_bijective` is mostly assembled from existing results (`ThetaHT.isoToD_bijective` and
  `FStrip.isoClassToD_bijective`), and the compatibility fields carry over verbatim from `HT.Iso`
  to `DHT.IsoClass`. The proof itself is genuine (injectivity, and surjectivity by `choose`). The
  module docstring states that `theta` and the capsules are not linked, so that the theorem is
  "a product statement". That is honest.

### 2. Faithfulness of the statements: the NF-bridge is misdescribed (needs fixing)

IUT I **Definition 5.5 (i)** (`references/iut1.txt` l.9270–9320) defines an NF-bridge as

    (‡F_J --ψ^NF--> ‡F^⊚ ⇢ ‡F^⊛)

It consists of:
- the capsule `F_J`;
- **categories `F^⊚`, `F^⊛` equivalent to the global Frobenioids of Example 5.1 (iii)**;
- the arrow `⇢`, made of a morphism `D^⊚ → D^⊛` and an isomorphism `F^⊚ ≅ F^⊛|_{D^⊚}`;
- a poly-morphism `ψ^NF` that *lifts* the D-NF-bridge `φ^NF : D_J → D^⊚`.

An isomorphism of NF-bridges also includes `F^⊚ ≅ F^⊚'`, lifting `D^⊚ ≅ D^⊚'`, and `F^⊛ ≅ F^⊛'`.

`HT` keeps only `Dcirc : DCircCat D` and the D-NF-bridge on the associated D-strips.
`F^⊚`, `F^⊛`, `⇢` and `ψ^NF` are absent. Even so, the docstrings present this as the paper's
notion and theorem:

- The module docstring says: "An NF-bridge `†F_J → †D^⊚` … is a capsule of F-prime-strips
  together with a D-NF-bridge … on the capsule of the associated D-prime-strips
  (Remark 5.2.1 (i))". For Def 5.5 (i) this is false. It is true only for the Θ^ell-bridge
  (Def 6.11 (ii), which I checked: `†F_T → †D^⊚±` really is just a D-Θ^ell-bridge on `D_T`).
- The `HT` structure docstring cites Def 5.5 (i) for "the NF-bridge". `HT.Iso` cites Def 5.5 (i)
  too. The `isoToD_bijective` docstring claims "Corollary 6.12 (i) / 5.6 (ii)".
- For NF-bridges, the paper's Cor 5.6 (ii) has real content: the global Frobenioid isomorphisms
  lift uniquely (Cor 5.3 (i), (ii)). Here that part holds trivially, because the data are missing.
- The "Not done here" list and the WP-H2b remainder in the plan do **not** mention this omission.
  So the description of the split-off remainder is incomplete.

The rest of the statements are faithful:
- the Θ^ell part matches Def 6.11 (ii) and the Θ^ell-bridge case of Cor 6.12 (i);
- the Θ-HT part is Cor 5.6 (i), and the slot is now genuine;
- `HT.Iso` compatibilities have the same shape as in the approved `DHT` (PR #44), with §0
  classes through `PolyMor.pullCls`. `pullCls` is well defined via `pull_congr`, so it is not
  vacuous.

### 3. Build: OK (CI, see above)

### 4. PR description: needs updating

The PR body still says "Work in progress", and it has no not-done list. The final status is in
the last commit message (a92452f), and it matches the code, apart from the NF-bridge omission in
finding 2. The text in "Summary for the manager" below can be used as the final description.

### 5. Conventions and duplication: OK, with notes that do not block

- `DHT.IsoClass` (the §0-class version of `DHT.Iso`, with `DHT.Iso.toClass`) and
  `PolyMor.pullCls` are new. They do not duplicate anything in `DHT.lean` or `Pull.lean`.
  `DHT.IsoClass` would fit better in `DHT.lean`.
- The local `OddPrime D.ℓ` instance is copied from `DHT.lean`. A shared instance would be cleaner.
- Not introduced by this PR, but it now affects the genuine slot: `tempHullClass` on main is
  chosen by `Classical.epsilon` to have the transported base equivalence. It is not the
  restriction of the isomorphism to the hull subcategory. The `TempSlotModel` docstring already
  says this; WP-H2b should keep it in mind.

## Summary for the manager (proposed final PR description)

> WP-H2 (plan `Plans/MR30Phase1.md` §4, Stage 2), first half (WP-H2a). No `sorry`, no axiom, no
> new debt. The pass-through maxima in `scripts/debts.txt` are recounted.
>
> - `HodgeTheater/TempSlotModel.lean`: the tempered data `T v hv` are now only needed at
>   `v ∈ V^bad`. At `v ∉ V^bad` a slot constituent is the empty function, with hull class `refl`.
>   This lets the slot take the genuine `PrimeStrip.tempFrobV` (over 𝕂_v, no parameter).
> - New `Multiradial/Theater/HT.lean`:
>   - `tempSlotV D` (the genuine tempered slot), `cor53iv_tempSlotV` (Cor 5.3 (iv) for it,
>     **reduced** to `AutRigid` and `TempAutLift` of `tempFrobV`, not proved) and
>     `thetaHTOfThetaData D`;
>   - `PolyMor.pullCls` and `DHT.IsoClass` (isomorphisms of D-HTs in the sense of IUT I §0);
>   - `HT D`: a Θ-HT, the capsules `F_T`, `F_J` of F-prime-strips, `D^⊚`, `D^⊚±`, the Θ^ell-bridge
>     (Def 6.11 (ii)), and the **D-part** of the NF-bridge (the D-NF-bridge on the associated
>     D-strips; the global Frobenioids `F^⊚`, `F^⊛` of Def 5.5 (i) are not yet included). Also
>     `HT.toDHT`, `HT.ofThetaData` and `HT.Iso`;
>   - `HT.isoToD_bijective`: `Isom(HT, HT') → Isom(D_>, D_>') × Isom(D-HT, D-HT')` is bijective
>     (IUT I Cor 5.6 (i) × the Θ^ell part of Cor 6.12 (i)), given `ResInputs` (Kummer through
>     `kummerLift`) and `Cor53iv` for `tempSlotV`. `HT.isoToD_bijective_phase1` gets
>     `ResInputs` from `AbsTopIIICor110h` (`resInputs_phase1_all`, still with `TauLift` at
>     `V^bad`). `HT.nonempty_iso` holds with the same inputs.
>
> Not done (WP-H2b, recorded in plan §4):
> - Prove Cor 5.3 (iv) for `tempFrobV` (`AutRigid`, `TempAutLift`).
> - Prove `TauLift` at `V^bad` (IUT I Ex 3.2 (vi)(f); needs WP-B1).
> - Add the global Frobenioids `F^⊚ ⇢ F^⊛` and the lift `ψ^NF` of the NF-bridge (Def 5.5 (i)).
> - Add the Θ- and Θ^±-bridges and the gluings (Cor 5.6 (iii), 6.12 (ii), Prop 6.7). They need
>   the D-Θ/D-Θ^± bridges in `DHT`. Until then `theta` and the capsules are unlinked, and
>   `isoToD_bijective` is a product statement.
> - Compare the D⊢-procession with `coricProc` (needs an object-level `D ↦ D⊢`).

## Required changes

1. **Make the NF-bridge docstrings honest about Def 5.5 (i)**, in `Iut/Multiradial/Theater/HT.lean`.
   - Fix the module-docstring sentence that describes an NF-bridge as "a capsule of F-prime-strips
     together with a D-NF-bridge on the associated D-prime-strips". Say instead that `HT` records
     only the D-part of the Def 5.5 (i) NF-bridge, and that the global Frobenioids
     `F^⊚ ⇢ F^⊛` and the lift `ψ^NF` are missing.
   - Make the same qualification in the `HT` and `HT.Iso` docstrings.
   - In the `isoToD_bijective` docstring, drop "5.6 (ii)", or say that it covers only the D-part
     of the NF-bridge.
   - Add the missing NF-bridge data to the module's "Not done here" list and to the WP-H2b
     remainder in `Plans/MR30Phase1.md` §4, with an owner (WP-H2b / WP-C).
   - The other option, adding `F^⊚`, `F^⊛` and `ψ^NF` to `HT`, is also acceptable, but it is
     larger.
2. **Update the PR description** with the final status, for example the "Summary for the
   manager" text above. The current body still says "Work in progress" and has no not-done list.

VERDICT: CHANGES NEEDED
