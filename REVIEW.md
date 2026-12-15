Independent review of lana-agents/iut PR #18 at 97f8e4840c1ebf1e992aac529102a90c399efb50

Scope: `git diff origin/main...pr18` (main = edd6ab3). The diff adds `Iut/Multiradial/LogLink/Prop12.lean` (+467 lines), one import in `Iut.lean`, and one Appendix C note in `ROADMAP.md`.

## 1. Shells and trust escapes: none found
- No `sorry`, `admit`, `axiom`, `native_decide` or `set_option` in the new file. No new structures. The PR adds no shell-lint allowlist entries.
- The theorem hypotheses are ordinary side conditions: the deep-unit radius bounds `hc`, `hr` in (iii), and `μ(B(0,1)) ≠ 0, ⊤` in (ix), which is the standard Haar normalisation, also used by the existing `logVol_monoLogShell`. None of them stands in for something that should be proved.
- `taut_toFun_eq_logLink` is close to definitional, because `taut` is `RingEquiv.refl` and its `toFun` is `padicLog`. The PR presents it only as a bridge lemma, not as a main result, which is acceptable.

## 2. Are the statements faithful?
- **(iii)**: proved genuinely. `log` is an isometry on the deep units; `padicLog '' B(c,r) = B(log c, r)`; and μ is preserved for every add-left-invariant μ. The PR states the restriction to closed balls (rather than all Borel sets) in the description and in the TODO. Acceptable.
- **(iv)**: this is a proxy, but honestly described.
  - The first conjunct, "no monoid hom agrees with the log-link", is cheap: it follows from 1 ↦ 0.
  - In the second conjunct, the "under every ring endomorphism κ" clause is close to trivial, since κ fixes 2p.
  - The real content is that some unit of `O^×_{K_v}` is sent to 2p, so units do not go to units.
  - This is weaker than Mochizuki's incompatibility of the log-link with the Kummer poly-isomorphisms. That stronger form cannot be stated until MR21 provides Kummer data for `†F_v`. Non-blocking.
- **(viii)**: a repackaging of existing results. The first conjunct is `prop12_vi_mono` plus `fieldRange_val`. The second is the existing `image_logShellTilde_algHom`, and it nearly duplicates `logRingEquiv_image_logLinkShell` in `Local.lean`, read through `ι(K_v)` instead of `L_v`. It is correct, and it is useful to have it phrased through `logLinkShell P v`.
- **(ix)**: genuine assembly. It combines `preimage_logLinkShell`, `monoLogVol_congr` along `gvEquivKv` (built from `HemiGenuine.galConj`), `monoLogVol_gal` and `logVolume_logShell_completionAt`. `monoLogVol` is defined group-theoretically through `recLogShellConst` / `recPrime` / `recE`, so the statement is not true by definition.
- **`logIterSet_subset_logShell`**: a correct induction. At level n+1 the set only takes log-images of the elements of level n that are units. That is the right reading.
- **P-independence**: every statement quantifies over `P : FStrip D`, but `logLink` is constant at `V^non`. Both the PR description and the module docstring say this (debt to MR21). It was already accepted in PR #9.

## 3. Build
CI ("Lean Action CI", `timeout … 300m lake build --wfail`) passed on head `97f8e48` in two runs:
- run 49509692005 on branch `wave2-T8b-loglink-strips`;
- run 49526876277 on this PR's branch `wave2-T8b-loglink-strips-v2`.

Both logs show `✔ [12503/12505] Built Iut.Multiradial.LogLink.Prop12` and `Build completed successfully (12505 jobs).` The build did not time out. No new line is longer than 100 characters (counted in Unicode characters). I did not build locally.

## 4. PR description
The description is accurate: it lists what is proved, what remains (P-independence, (vii) and the archimedean case, Borel sets in (iii), shells #15 and #16 still standing), and the CI evidence. Since it supersedes #16, the manager should close #16.

## 5. Conventions and duplication (non-blocking)
- `norm_padicLog_one_add_eq` is a pure alias of the existing `Iut.LogLink.norm_padicLog_one_add`. It could be dropped in favour of the original.
- The second half of `logLink_prop12_viii` nearly duplicates `logRingEquiv_image_logLinkShell`, as noted in section 2.
- Naming, docstrings and the ROADMAP Appendix C note follow the repository's existing style.

Non-blocking suggestions for follow-ups:
- (a) Once MR21 exists, restate (iv) as non-commutation of the log-link with the Kummer isomorphisms.
- (b) Extend (iii) to all measurable subsets of the deep units, for example through `MeasurePreserving` of `padicLog` restricted to the deep units.

VERDICT: APPROVE 97f8e4840c1ebf1e992aac529102a90c399efb50
