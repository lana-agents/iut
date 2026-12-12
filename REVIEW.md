Independent review of lana-agents/iut PR #9 at 3cd9c7343f1530e4d24ee7385d2f65ebe6409c6e

Scope: `git diff origin/main...3cd9c73`. It adds `Iut/Multiradial/LogLink/Local.lean` (412 lines), one import in `Iut.lean`, and an append-only "Appendix C. Progress notes" in `Iut/Multiradial/ROADMAP.md`.

## Build: the PR does not compile

- **CI (Lean Action CI, `pull_request` run 48943509204, job 150533665599): FAILURE.** The job reached the new module and failed there:
  ```
  ✖ [12139/12264] Building Iut.Multiradial.LogLink.Local (20s)
  error: Iut/Multiradial/LogLink/Local.lean:115:31: don't know how to synthesize placeholder for argument `he`
  context:
  p : ℕ
  inst✝ : Fact (Nat.Prime p)
  u : ↥(unitsOneBar p)
  ⊢ Subgroup.map (↑(MulEquiv.subgroupCongr ⋯)) (CommGroup.torsion ↥(unitsOneBar p)) =
      CommGroup.torsion ↥(unitsΩ p (PadicAlgCl p))
  error: Lean exited with code 1
  ```
  The error is in `oxMuEquiv_mk`, in the term `QuotientGroup.congr_mk _ _ _ _ u`. The `he` argument (the equality of the mapped torsion subgroups) cannot be inferred by unification. The rest of the job then timed out at the 320-minute limit. The `push` run 48943464798 builds the same commit and was still running when this review was written.
- **Local build:** I started `LEAN_NUM_THREADS=2 lake build Iut.Multiradial.LogLink.Local`, but it did not finish. About 1,600 dependency modules had no cache, and the machine was heavily loaded (load around 26–29). Once CI had shown the failure, I stopped the local build. `.orchestra/validation.sh` was not run.
- CI also reports these warnings in the new file:
  - `Local.lean:127` and `:161`: the `all_goals first | rfl | …` fallback branches are never executed (`linter.unusedTactic` / `unreachableTactic`).
  - `Local.lean:220–221`: in `logRingEquiv`, the binders `x y` of `map_mul'` and `map_add'` are unused.

The PR description says honestly that the file had not been compiled. CI has now confirmed that it does not compile.

## Shells / trust escapes

- The file contains no `sorry`, `admit`, `axiom` or `native_decide`.
- It declares no new `structure` or `class`, so the shell-lint allowlist is unchanged.
- No theorem takes a hypothesis that assumes its own conclusion. `prop12_vi_containment` takes as hypothesis that `x` lies in the lattice of `O^×_{K_v}`, which is the correct hypothesis for that statement.
- The ROADMAP edit is append-only (a new Appendix C) and accurately describes the work.

## Statements

- `logUnits`, `logUnits_mul`, `logEquivMu_logUnits`, `logUnits_smul` (the log-link on `O^{×μ}`, `a ↦ 1 ⊗ a`) and `logUnits_mem_logShellTilde` correctly describe IUT III Def 1.1 (i), Prop 1.2 (ii), and the log-shell containment `1 ⊗ a = (p*)⁻¹ ⊗ a^{p*}`. The last of these does real work.
- **`logLink P` does not depend on `P` at `V^non`.** It is a constant function there and passes `P.arc` through unchanged. So `LogLinkHom P Q` is just "an isomorphism from a fixed strip to `Q`", and `nonempty_logLinkHom` is `FStrip.nonempty_iso`. The PR discloses this as debt 1 (it needs MR21 Kummer data). This is a degenerate stand-in for the roadmap's "`logLink` as a construction", not that construction. I accept it as a disclosed first step, not as the MR26 deliverable.
- **The "Prop 1.2 (vi)" theorems are not stated for `logLink`.**
  - `prop12_vi_ism`, `prop12_vi_inv`, `prop12_vi_mono` and `mono_invariant` are one-line re-exports of the MR11 lemmas `ismTilde_logShellTilde`, `⟨invMu_mem_Ism, ismLogEquiv_inv⟩`, `image_galoisMonoLog` and `galoisMonoLog_invariant`, specialised to `pv D v`. None of them mentions `logLink`, `logFrob` or `FStrip`.
  - `prop12_vi_containment` is a specialisation of `logUnits_mem_logShellTilde`.
  - The STATUS T8 row asks for Prop 1.2 (vi) "proved for it", i.e. for `logLink`. That link exists only informally: `LogField` is a type synonym of `kTilde`. The PR description should say plainly that these are restatements of MR11 in the codomain field `k∼` and are not yet connected to `logLink P`. Not blocking on its own.

## PR description

The description is accurate about the debts and the missing compilation. It overstates the Prop 1.2 (vi) results as being "for" the log-link, as explained above.

## Required changes

1. Make the file compile. In `oxMuEquiv_mk` (Local.lean:115), supply the `he` argument of `QuotientGroup.congr_mk` explicitly, or prove the lemma by `rfl` / `QuotientGroup.congr_mk _ _ _ (torsionQuotCongr-proof) u` after naming the proof in `torsionQuotCongr` as a separate lemma. Then get a green CI run (or a local `lake build` of `Iut.Multiradial.LogLink.Local` plus `.orchestra/validation.sh`) on the new head, and fix any further errors this one hid.
2. Remove the dead fallback branches at Local.lean:127 and :161, and use `_ _` for the unused binders at :220–221, so the file builds without the linter warnings CI reported.
3. Update the PR description and the ROADMAP Appendix C entry. They should say that `logLink` is constant at `V^non` (the degenerate stand-in, until MR21), and that `prop12_vi_*` are MR11 statements specialised to `pv D v` that are not yet stated for `logLink P`. Alternatively, add a theorem that ties `logUnits` / the log-shell to the field underlying `(logLink P).non.comp v` (`logFrob D v`'s `LogField`).

VERDICT: CHANGES NEEDED
