Independent review of lana-agents/iut PR #9 at 7c531d7063f6cf79ad773819736f5e93f1b50bbc

Third-round review. Diff: `git diff origin/main...7c531d7` (origin/main = ad998c8, which was merged
into the branch at 89b18a5). Net PR content: `Iut.lean` (+1 import),
`Iut/Multiradial/LogLink/Local.lean` (new, 551 lines), `Iut/Multiradial/ROADMAP.md` (Appendix C, +5 lines).
Since round 2 (af8d054), the only Lean change is in `Local.lean` (6 lines): `open scoped
Iut.Reconstruction.PadicSub` in section `LogLinkField`, and the `commutes` step of
`logLinkFieldAct_logLinkShell` goes through `hfix : ∀ y : Lv D v, piToG D v g ↑y = ↑y`.

## Build: compiles (verified in the CI log)

- The only run on this head is run 49034660600 (`pull_request`, created 2026-12-12T22:30Z, `lake build --wfail`).
  I checked its log myself (`gh run view 49034660600 --log-failed`):
  `2026-12-13T08:27:06Z ✔ [12137/12265] Built Iut.Multiradial.LogLink.Local (27s)`.
- The whole log has **0 `error:` lines, 0 `warning:` lines and no ✖/⚠ lines**. The job then hit the
  320-minute limit at `[12258/12323]` (`##[error]The action 'Build' has timed out after 320 minutes.`),
  which is the known infrastructure timeout. Because the build ran with `--wfail`, the
  module is also free of linter warnings, including the 100-char line linter.
- The root `Iut` module was not reached before the timeout, but this PR only adds one import line to `Iut.lean`.
  I did not build locally, because the dependency closure is far beyond sandbox limits (see earlier rounds).

## Shells and trust escapes

- No `sorry`, `admit`, `axiom`, `native_decide`, or `set_option` escapes. No new `structure`/`class`.
  The shell-lint allowlist is unchanged.
- No theorem argument stands in for its conclusion. The only hypotheses are
  `oxMuEquiv x ∈ lattice (Lv D v)`, i.e. "x is a unit of `O_{K_v}`", which is the right hypothesis.
- `logLink_ratFun` (`LogPiMul D v = Additive (logLinkField P v)ˣ := rfl`) and `logLink_non_comp` are
  `rfl` bookkeeping lemmas. They are presented as identifications, not as results, which is fine.

## Round-1 and round-2 required changes

- R1.1 compile error at `oxMuEquiv_mk`: **fixed** (`map_torsion_eq`).
- R1.2 dead fallbacks and unused binders: **fixed**. The `--wfail` CI shows no warnings.
- R1.3 / R2.2 documentation of the degeneracy: **fixed in the code and ROADMAP**. The module docstring,
  the `logLinkField` docstring, the `TODO(MR26)` at `logLink`, and ROADMAP Appendix C all say that
  `logLink` is constant at `V^non`, that `logLinkField P v` ignores `P`, and that the `prop12_vi_*`
  are MR11 statements specialised to `pv D v`.
- R2.1 three compile errors in section `LogLinkField`: **fixed** (see the Build section).
- R2.2 PR description: **not done**. The current GitHub description is still the round-0 text. It says
  "the new file has not been compiled" and "the proofs carry fallbacks (`all_goals first | rfl | …`)",
  and it does not mention `logLinkField`/`logLinkUnits`/`logLinkShell`/`logLink_prop12_vi`.
  This is not a content problem. The manager should replace the description with the summary below
  before merging.

## Statements

- Prop 1.2 (vi) is now stated for `logLink`. The statement is honest, and the degeneracy below is disclosed:
  `logLink_prop12_vi P v hx` says that `logLinkUnits P v x ∈ logLinkShell P v`, that the value is fixed by
  `logLinkFieldAct P v g` for every `g ∈ Π_v`, and that `logRingEquiv` carries it into `𝓘_{K_v} ⊆ \bar{ℚ}_p`
  (`Iut.logShell (Lv D v)`). `logLinkField P v` is the field whose unit group is the rational-function
  module of `(logLink P).non.comp v = logFrob D v` (`logLink_ratFun`). `logLinkFieldAct` is
  definitionally that module's `Π_v`-action (`logLinkFieldAct_ratFun`, `rfl`). So the statement is about
  the constituent of `logLink P`, not merely about `k∼`.
  Caveat (disclosed, accepted): `logLink P` is constant at `V^non`, so `P` is a dummy argument.
  Building `log(†F_v)` from the Kummer data of `†F_v` needs MR21 `KummerLift`, which STATUS still lists as open.
- Faithfulness: the following all match IUT III at the model level:
  - `logUnits` (`a ↦ 1 ⊗ a`, Def 1.1 (i));
  - its additivity (Prop 1.2 (ii)), its `G_v`-equivariance, and its agreement with the `p`-adic log;
  - `logFrobIso` over `id_{D_v}` (Prop 1.2 (i));
  - the log-shell containment `1 ⊗ a = (p*)⁻¹ ⊗ a^{p*}`, which has a real proof via `pow_mem_lattice` and a tensor computation.
  Nothing is weakened: the round-2 statements are unchanged.
- `nonempty_logLinkHom` is `FStrip.nonempty_iso`. This is trivially true and stated as such.
- No duplication: `pow_mem_lattice`, `map_torsion_eq`, `torsionQuotCongr` and `logLink` exist nowhere else in `Iut/`.
  `prop12_vi_containment` is an alias of `logUnits_mem_logShellTilde`. That is minor and can stay.

## Summary for the PR description (manager: please use this)

Adds `Iut/Multiradial/LogLink/Local.lean`, MR26 step 1 (STATUS T8): the log-link on the genuine
`F`-prime-strips at `V^non`, and IUT III Prop 1.2 (vi) for it. The module builds in CI (run 49034660600,
`✔ Built Iut.Multiradial.LogLink.Local`, `--wfail`, no errors or warnings). The job later hit the 320-min timeout.
The file has no `sorry` or `axiom` and declares no new structures.

Proved:
- `logUnits : O^{×μ}_{\bar{ℚ}_p} →+ k∼` (`a ↦ 1 ⊗ a`, Def 1.1 (i)). It turns multiplication into addition
  (Prop 1.2 (ii)), is `G_v`-equivariant, and is the `p`-adic log through `log_k` (`logEquivMu_logUnits`).
  `oxMuEquiv` identifies `O^{×μ}` of `PrimeStrip/Mu` with `unitsMu` of MR11.
- `LogField` (`k∼` as a field via `log_k`), `logFrob D v = log(C_v)`, and `logFrobIso : log(C_v) ≅ C_v`
  over `id_{D_v}` (Prop 1.2 (i)).
- `logLink : FStrip D → FStrip D`, `LogLinkHom P Q := (logLink P).Iso Q` (Def 1.1 (iii)), `logLinkTautNon`.
- Log-shell containment `O^×_F → 𝓘_F` for any finite `F/ℚ_p` (`logUnits_mem_logShellTilde`, Prop 1.2 (v)(c)).
- **`logLink_prop12_vi`** (Prop 1.2 (vi) for the log-link): the image of `O^×_{K_v}` in the field
  `logLinkField P v` of `(logLink P).non.comp v` lies in `logLinkShell P v`, is fixed by `Π_v`, and is
  carried by `log(†F)_v ≅ C_v` onto `𝓘_{K_v} ⊆ \bar{ℚ}_p`.
- `prop12_vi_ism`, `prop12_vi_inv`, `prop12_vi_containment`, `prop12_vi_mono`, `mono_invariant`: MR11
  statements specialised to `p_v`, `K_v` (they do not mention `logLink`).

Remaining debts (`TODO(MR26)`):
1. `logLink P` does **not** depend on `P` at `V^non`. It is built from the model `C_v`, not from the
   Kummer data of `†F_v` (that needs MR21 `KummerLift`). So `logLinkField P v` and `logLink_prop12_vi` do not depend on `P`.
2. The archimedean constituents are passed through unchanged (`P.arc`). Def 1.1 (ii) needs MR10.
3. Shells #15 and #16 are not retired yet. The next MR26 steps are switching `Iut/LogLink/*` to `logLink`, and
   Prop 1.2 (iii), (iv), (vii)–(ix) on strips.

## Verdict

The content is correct, the round-1 and round-2 Lean issues are fixed, and the module builds per the CI log I checked.
The only open round-2 item is the stale GitHub PR description. It does not affect the code, and the
summary above is ready for the manager to use as the description. Approving on that basis.

VERDICT: APPROVE 7c531d7063f6cf79ad773819736f5e93f1b50bbc
