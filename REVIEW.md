Independent review of lana-agents/iut PR #47 at ecf726a0f11e5fa9b9802008883354524b5ca546

Reviewer: independent agent (orchestra). Scope: the whole of `git diff origin/main...ecf726a` (7 files:
`Iut/Multiradial/Global/{DCirc,Contracted,Mod,NumberField}.lean`, `Iut.lean`, `Plans/MR30Phase1.md`,
`scripts/debts.txt`). I read the final status from the last commit message (the PR body is stale: it still says
"work in progress" and lists M_MOD, Prop 3.10 (ii), Prop 3.7 and the Input question as future work).

## 1. Shells and trust escapes

- No `sorry`, `admit`, `axiom`, `opaque` or `native_decide` in the added lines (grep of the diff).
- No new structures, so no Prop fields. No IUT data is supplied by the user: every object is computed from `D`
  (L2 holds).
- Named debts: `hDGC` 348 → 356 and `hEl` 37 → 44. These are pass-through arguments of `Mmod.allRelated`,
  `projEquiv` and `projEquiv_apply`, plus docstring mentions. `debts.txt` explains them and
  `scripts/shell_lint.sh --debts` passes. `hS : BelyiCuspSpec` is proved in curves-jacobian from `hDGC`, so it
  correctly has no line. `hj` is a condition of the initial Θ-data (IUT I Def 3.1). No new debt names.
- **Some results are true by construction but are presented as proofs of cited IUT theorems (required change 1).**
  - `Mmod D A` is the contracted product of the identifications `A ≌ B(π₁(C̲_K))⁰` with a fixed model set
    `S = (F̄^×)^{π₁(C_{F_mod})}`.
  - The group `N(π₁(C̲_K))` acts on `S` *trivially* by definition, because `S` is a set of invariants
    (`invUnits.smul_eq`).
  - So the class `[(e, x)] ↦ x` is constant along every transport. `HShell.proj_map` is proved by `rfl` after
    destructuring.
  - `Mmod.proj_map`'s docstring calls this "**Coricity of `F_mod^×`** (IUT I, Example 5.1 (v); IUT III,
    Theorem 3.11 (iii)(d)) … Unconditional". `toFmod_map` repeats the claim, and so does `MMOD_eq_MMOD`
    ("vertical coricity … Proposition 3.10 (i)").
  - In the papers, coricity is a theorem about objects *reconstructed algorithmically* from `π₁(†D^⊚)`
    ([AbsTopIII] Thm 1.9 / [AbsTopII] Cor 3.3). Here it is a consequence of the definitional choice that the
    datum is the model's invariants.
  - The module docstring of `Mod.lean` ("What is not done here") is honest about the transport of structure. The
    individual theorem docstrings, the commit message ("Mmod.proj_map (coricity, unconditional)") and the plan
    §1 argument are not: the plan uses the "unconditional" coricity as evidence.
  - The one substantive statement is `Mmod.projEquiv` (bijectivity): it uses `Aut(π₁(C̲_K)) = conj(N)` via
    `exists_normCK_eq` and [Mzk2] Prop 3.2.
- `prop37i` / `prop37i_functor` compose existing equivalences (`starModEquivC` from `HodgeTheater/DStar.lean`
  and `TorsorFrob.equivModel` from `Frobenioid/GlobalTorsor.lean`). They live over the model `D^⊛`, not over an
  abstract `†D^⊛`. That is fine, but the docstring should say that the content is pre-existing (item 1 below).
- `Mmod.nonInterference` (Prop 3.10 (ii)) is the existing, previously reviewed `LogLink.nonInterference_sect`
  applied to `toFmod A s`. The transport is honest.

## 2. Statements

- `DCircCat.groupoid`: correct, with the groupoid laws proved. It mirrors `DVdashStrip.groupoid` in `Main.lean`
  and does not conflict with any existing instance (`Theater/Global.lean` defines no category structure on
  `DCircCat`).
- `HShell` (Contracted.lean): a correct contracted product. `Rel` is proved to be an equivalence relation,
  `map` is functorial (`map_refl_apply`, `map_trans_apply`) and `projEquiv` is bijective under `AllRelated`.
  `allRelated_of_surjective` is a genuine argument (`OrbitEquivRecon` + surjectivity of `ρ`).
- `invUnitsEquiv`: a genuine proof of `F^× ≅ (E^×)^P` by infinite Galois theory. `mmodModelEquiv` instantiates
  it at `piCmodPr`.
- `MMOD A`: the image in `∏_{V^non} K_v` only. The `V^arc` components are not formed, and the docstring says so.
- **Faithfulness to the plan §4 entry for WP-C** (required change 2). The entry asks for "`M_MOD`, `M_mod` from
  `n,∘D^⊚` via `recFunctionField` (`Reconstruction/Thm19`), `F^⊩_mod`, `Prime ≅ V`; Prop 3.7; Prop 3.10
  transported".
  - Delivered:
    - `M_mod` as a functor of `D^⊚`, by transport of structure of the model (not via `recFunctionField`);
    - `M_MOD` at `V^non`;
    - Prop 3.10 (ii) transported;
    - Prop 3.7 (i) at the model.
  - Not delivered:
    - the reconstruction on an abstract `π₁`;
    - `F^⊩_mod` and `Prime ≅ V` on an abstract `D^⊚`;
    - `F^⊛_MOD` read on `A`;
    - the `V^arc` part.
  - The commit message lists the missing items correctly. The plan's status line, however, says "**done** without
    WP-H1", which overstates what was delivered.

## 3. Build

- CI "Lean Action CI" run 51016398919 on head `ecf726a` succeeded. The build, import-order and changes checks
  passed; the lake-cache jobs were skipped.
- The run log shows `✔ Built Iut.Multiradial.Global.{DCirc,Contracted,Mod,NumberField}`.
- `scripts/check_root_imports.sh`: no update necessary. `scripts/shell_lint.sh --debts`: OK.
- I did not compile locally; the CI on the exact head is enough evidence.

## 4. The open question of plan §1 (does `Input` need `n,∘D^⊚` for (i)(c)?)

- Settled as: `Input` stays `Prc(n,∘D⊢_T)`.
- I checked the text myself (IUT III, PDF pp. 153–155, Thm 3.11 (i)). It says: "Then `n,∘R^LGP` may be
  constructed via an algorithm in the procession of `D⊢`-prime-strips `Prc(n,∘D⊢_T)` that is functorial with
  respect to isomorphisms of processions …". Datum (c) is written as `M̄^⊛_MOD(n,∘HT^{D-Θ±ellNF})_j ⊆
  I^ℚ(S^±_{j+1}; n,∘D⊢_{V_ℚ})` (cf. Prop 3.10 (i)).
- So the textual answer, keeping `Input = Prc`, is supported, and I agree with it.
- The *supporting* argument in plan §1 ("the number field is coric … `Mmod.proj_map`, unconditional") rests on
  the by-construction coricity of §1 above. It should be reworded (item 3 below). The fallback
  (`Procession … × DCircCat D`) is correctly documented, and `DCircCat` is now a groupoid.

## 5. Conventions, duplication

- Import order in `Iut.lean` is OK (CI import-order check passes). Copyright headers and module docstrings are
  present.
- `HShell` nearly duplicates WP-A1's `LogShell/Frame.lean` `Shell` (PR #43, not yet on main). Both are contracted
  products of `X ≌ B(G)⁰` with a datum, differing only in the acting group. This is not a blocker, since
  neither is on main yet. Follow-up: once #43 lands, derive one from the other, for example `Shell` as `HShell`
  with `H = (G ≃ₜ* G)`.

## Summary for the manager (usable as the final PR description)

> **MR30 WP-C: global data (c) as functors of `D^⊚` (IUT I Ex 5.1; IUT III Prop 3.7 (i), 3.10 (ii)); `Input` question settled**
>
> New files in `Iut/Multiradial/Global/`:
> - `DCirc.lean`: `DCircCat D` is a groupoid (morphisms are `CatIsom`, IUT I §0).
> - `Contracted.lean`: `HShell`, the contracted product of the identifications `X ≌ B(G)⁰` with a datum `S`,
>   over a group `H` acting through `H →* Aut(G)`.
>   - It is functorial in `CatIsom`.
>   - For a trivial action, `proj` is compatible with every transport. It is bijective when all
>     identifications are `H`-related (`allRelated_of_surjective`).
> - `Mod.lean`: `M^⊛_mod(†D^⊚)`, built as the model `(F̄^×)^{π₁(C_{F_mod})}` read on `A` through
>   `A ≌ B(π₁(C̲_K))⁰` over `N(π₁(C̲_K))`. This is transport of structure: the reconstruction algorithms
>   ([AbsTopIII] Thm 1.9, `recFunctionField`) are **not** applied to an abstract `π₁`.
>   - `MmodFunctor : DCircCat D ⥤ Type`.
>   - `Mmod.proj_map`: the map to `F_mod^×` is compatible with all isomorphisms of `D^⊚`s. This holds by
>     construction, because `N` acts trivially on the invariants.
>   - `Mmod.projEquiv : Mmod D A ≃ F_mod^×` under `hEl`, `hDGC`, `hS`, `hj`, through `Aut(π₁(C̲_K)) = conj(N)`
>     (`exists_normCK_eq`).
>   - `F_mod^× ≅ (F̄^×)^{π₁}` is proved by infinite Galois theory.
> - `NumberField.lean`:
>   - `MMOD A ⊆ ∏_{V^non} K_v`, which is the image of `F_mod^×` for every `A`;
>   - Prop 3.10 (ii), transported from `LogLink.nonInterference_sect`;
>   - Prop 3.7 (i), `F^⊛_mod ≌ F^⊛_MOD`, at the model, composed from the existing `starModEquivC` and
>     `TorsorFrob.equivModel`.
>
> Plan §1: `Input` stays `Prc(n,∘D⊢_T)`, following the text of Thm 3.11 (i) ("algorithm in the procession …").
> The fallback `Procession … × DCircCat D` is documented.
>
> **Not done:**
> - the reconstruction on an abstract `π₁`;
> - `F^⊩_mod`, `Prime ≅ V` and `F^⊛_MOD` on an abstract `D^⊚` (the model versions exist);
> - the `V^arc` components of `M_MOD`;
> - the embedding into `∏ I^ℚ(P_v)` (WP-A3/RAW).
>
> WP-C therefore remains partly open.
>
> Debts: `hDGC` 348 → 356 and `hEl` 37 → 44 (pass-through). No new debt names. No sorry, axiom, opaque or
> native_decide. CI is green on the head.

## Required changes

1. Reword the docstrings of `Mmod.proj_map` (Mod.lean:193), `Mmod.toFmod_map`, `MMOD_eq` / `MMOD_eq_MMOD`
   (NumberField.lean:104) and the "Unconditional" bullets in both module docstrings.
   - Say that the compatibility holds **by construction**: the datum is the model's invariant set, on which `N`
     acts trivially.
   - Say that it is *not* a proof of the coricity of IUT I Ex 5.1 (v), IUT III Thm 3.11 (iii)(d) or Prop 3.10 (i)
     for the reconstructed `F_mod`. Those require the reconstruction algorithms on an abstract `π₁`.
   - Likewise, say in `prop37i`'s docstring that it is a composition of the existing `starModEquivC` and
     `TorsorFrob.equivModel` at the model base.
2. `Plans/MR30Phase1.md` WP-C status (line 299): replace "done without WP-H1" with "partly done".
   - State that the plan's deliverables "via `recFunctionField`", `F^⊩_mod` and `Prime ≅ V` on an abstract
     `D^⊚` are still open.
   - Either keep WP-C open or create a follow-up package (e.g. WP-C2) for them, so that WP-RAW does not treat
     (c) as finished.
3. Plan §1 (settlement of the `Input` question): base the answer on the quoted text of Thm 3.11 (i), which is
   sufficient.
   - Remove or reword the claim that `Mmod.proj_map` / `MMOD_eq_MMOD` show that the value of (c) "does not depend
     on which `D^⊚` is chosen". Under the current construction this is true by definition, so it is not evidence.
   - Keep the fallback paragraph.
4. Update the PR body to the final state; it still says "work in progress". The "Summary for the manager" above
   can be used.

VERDICT: CHANGES NEEDED
