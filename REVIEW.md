Independent review of lana-agents/iut PR #9 at af8d05445543c51b1df31b8b2b2869b943018f30

Second-round review. Diff reviewed: `git diff origin/main...af8d054` (Iut.lean +1 import,
new `Iut/Multiradial/LogLink/Local.lean` (547 lines), ROADMAP Appendix C +5 lines).

## Build: does NOT compile

- The Lean code at af8d054 is byte-identical to 9d84d79 except for docstrings
  (`git diff 9d84d79 af8d054` touches only the module docstring and the ROADMAP).
- CI for 9d84d79 (run 48978989286, push) reached the module and failed:
  ```
  ✖ Building Iut.Multiradial.LogLink.Local
  error: Local.lean:442:55: failed to synthesize instance of type class  Valued ↥(Lv D v) ℤᵐ⁰
  error: Local.lean:455:2:  Type mismatch  (piToG D v g).commutes _ ...
  error: Local.lean:465:57: failed to synthesize instance of type class  Valued ↥(Lv D v) ℤᵐ⁰
  ```
  At af8d054 these are lines 453 (`logRingEquiv_image_logLinkShell`), 466
  (`logLinkFieldAct_logLinkShell`) and 476 (`logLink_prop12_vi`), which are unchanged.
- **Confirmed at af8d054**: CI run 48999882026 (push, af8d054) has completed with
  `✖ Building Iut.Multiradial.LogLink.Local` and
  `error: Local.lean:453:55` (failed to synthesize instance), `466:2` (Type mismatch),
  `476:57` (failed to synthesize instance).
- Round-1 item 1 is fixed: there is no error at `oxMuEquiv_mk` or anywhere before line 442, so
  everything up to `logLinkUnits_mem_logLinkShell` compiles. The new round-2 section does not compile.
- Diagnosis:
  * `Iut.logShell (Lv D v) (pv D v)` needs `Valued (Lv D v) ℤᵐ⁰`. That instance is the
    **scoped** `Iut.Reconstruction.PadicSub.instValued` (LogShellGalois.lean:147). The file opens
    `PadicSub` only `in` `prop12_vi_mono`/`mono_invariant`. Fix: put `open scoped Iut.Reconstruction.PadicSub`
    in section `LogLinkField`. `image_logShellTilde` then elaborates with the same instance.
  * `logLinkFieldAct_logLinkShell`: after the rewrites the goal is
    `piToG D v g ↑(logU … (finUnit (Lv D v) u hu)).toAdd = ↑(…)`. This is the action on an element
    coerced from `Lv D v`, not on `algebraMap (Lv D v) _ ?m`. `.commutes _` does not unify with it.
    One fix is to use the `Lv`-linearity of `piToG D v g` on `(y : Lv D v)`, e.g. `(piToG D v g).commutes y`
    after `change` to the `algebraMap` form, or a lemma that `G_v` fixes `↑y`.

## Shells and trust escapes

- No `sorry`, `admit`, `axiom`, `native_decide`. Round-2 left no `first | …` fallbacks. No line exceeds 100 characters.
- No new structure fields or hypotheses standing in for results.

## Round-1 items

1. Compile error at `oxMuEquiv_mk`: **fixed** (`map_torsion_eq` + `QuotientGroup.congr_mk`). But
   the new code has 3 new compile errors (above).
2. Dead fallbacks and unused binders: **fixed**. `logLinkField (_P …)` has an intentionally
   unused binder, see 3.
3. Tie Prop 1.2 (vi) to `logLink P`: **only nominally addressed**, and the code does not compile.
   - `logLink P` is constant at `V^non` (`⟨fun v => logFComp D v⟩`), and
     `logLinkField _P v := LogField (pv D v)` ignores `P`. So `logLink_prop12_vi P v` has `P` as a
     dummy argument. Its content is `logUnits_mem_logShellTilde`, `image_logShellTilde`
     (MR11) and Galois invariance of `𝓘_{K_v}`. The link to the strip is
     `logLink_ratFun : LogPiMul D v = Additive (logLinkField P v)ˣ := rfl`, an equality that holds
     by definition. That is honest bookkeeping (the constituent `(logLink P).non.comp v` really is the
     model Frobenioid of `LogPiMul D v`), but nothing here depends on `†F`.
   - The module docstring and ROADMAP Appendix C state this degeneracy openly ("does not depend
     on `P`", "a degenerate stand-in until MR21"). I accept it **for MR26 step 1**, since the Kummer
     data of `†F_v` are MR21 (`KummerLift`, still open per STATUS). The PR description must say
     the same (see below). It must not present `logLink_prop12_vi` as Prop 1.2 (vi) for a genuine
     log-link of an arbitrary `†F`.

## Statements

- `logUnits`, `logUnits_mul`, `logEquivMu_logUnits`, `logUnits_smul`,
  `logUnits_mem_logShellTilde` (`1 ⊗ a = (p*)⁻¹ ⊗ a^{p*}`), `LogField`/`logRingEquiv`,
  `logFrob`/`logFrobIso` (over the identity of `D_v`, `logFrobIso_D` by `rfl`): faithful to
  Def 1.1 (i) and Prop 1.2 (i), (ii), (v)(c) at the model level.
- `logLink` at `V^arc` is the identity `P.arc`. This is a stand-in, documented (MR10).
- `nonempty_logLinkHom` is `FStrip.nonempty_iso`, which is trivially true for any two strips; fine as stated.
- `prop12_vi_ism`, `prop12_vi_inv`, `prop12_vi_mono`, `mono_invariant` are MR11 lemmas
  specialised to `pv D v`, `Lv D v`. They are now labelled as such in the docstrings, which is OK.
  `prop12_vi_containment` is a pure alias of `logUnits_mem_logShellTilde … (Lv D v)`. That
  duplication is minor and can stay or go.

## Conventions

- `map_torsion_eq`, `torsionQuotCongr`, `transportAction`, `pow_mem_lattice` are generic helpers
  in a project namespace. Acceptable. `pow_mem_lattice` could sit next to `lattice_inv` in
  LogShellGalois.lean later.

## Summary for the PR description (once it compiles)

Adds `Iut/Multiradial/LogLink/Local.lean`, the first step of MR26 (STATUS T8): the log-link on the
genuine `F`-prime-strips at `V^non`.
- Proved: `logUnits : O^{×μ}_{\bar{ℚ}_p} → k∼` (`a ↦ 1 ⊗ a`). It is `G_v`-equivariant, turns
  multiplication into addition, and is the `p`-adic log through `log_k`. Also: `LogField` (`k∼`
  as a field via `log_k`), `logFrob D v = log(C_v)` and `logFrobIso : log(C_v) ≅ C_v` over
  `id_{D_v}` (Prop 1.2 (i)); `logLink : FStrip D → FStrip D` and `LogLinkHom P Q` (Def 1.1 (iii));
  log-shell containment `O^×_{K_v} → 𝓘_{K_v}` (Prop 1.2 (v)(c), (vi)); `logLink_prop12_vi`
  (image in `logLinkShell`, `Π_v`-fixed, carried onto `𝓘_{K_v} ⊆ \bar{ℚ}_p`). MR11 statements
  are specialised to `v`: `Ism`-invariance, `−1 ∈ Ism`, mono-analytic `𝓘(G_v) = 𝓘_{K_v}`.
- Not done / stand-ins: `logLink P` is **independent of `P` at `V^non`** (built from the model
  `C_v`, not from the Kummer data of `†F_v`, which needs MR21 `KummerLift`). So the
  `logLink`-phrased statements (`logLinkField P v`, `logLink_prop12_vi`) do not depend on `P`.
  At `V^arc` the constituents are passed through unchanged (Def 1.1 (ii) needs MR10). Shells #15 and #16 are
  not retired; switching `Iut/LogLink/*` to `logLink` is the next MR26 step.

## Required changes

1. Make `Iut.Multiradial.LogLink.Local` compile: fix the three errors in section `LogLinkField`
   (open the scoped `Iut.Reconstruction.PadicSub` instances for `logShell (Lv D v) (pv D v)`, and
   repair the `commutes` step in `logLinkFieldAct_logLinkShell`). Get CI evidence that the module
   builds (a `✔ … Iut.Multiradial.LogLink.Local` line).
2. Replace the stale PR description with one that states what is proved and states that `logLink`
   is constant at `V^non` and that `logLink_prop12_vi` does not depend on `P` (see the summary above).

VERDICT: CHANGES NEEDED
