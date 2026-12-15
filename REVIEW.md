Independent review of lana-agents/iut PR #15 at b0fe0498051aa6440ce3a5218f06e7f918b4cc93

Diff reviewed against upstream/main (6 files: Belyi.lean, BelyiSpec.lean, ROADMAP.md, shell_lint.sh, shell_lint_allowlist.txt, new scripts/debts.txt). A diff against a stale local origin/main looks much larger; that is not the PR.

1. No shells/escapes: no sorry/admit/axiom/native_decide added. CuspData.Iso changes from a structure with a Prop field to the subtype {φ : IsoData // Compat}. This is a relabelling: the defining condition is now a def predicate, not a proved result. The PR and ROADMAP say so honestly. Nothing is claimed as a theorem that isn't. Iso.map_inertia is just φ.2 c, and is described as a lemma, not as a proof of anything.
2. Statements: the interface (toMulEquiv, cusps, mk, map_inertia) is unchanged, so downstream use is unaffected. ofExtIso uses Iso.mk with the same `rfl` as before.
3. Build: CI "build" (lake build --wfail) succeeded at exactly b0fe049. The earlier head 25ef4c9 failed, and the second commit fixed it (abbrev). `scripts/shell_lint.sh --debts` passes on the branch (checked locally, rc=0).
4. Description: accurate. Its Validation section is stale only in saying "results below if updated": CI is green.
5. Conventions: the debts ratchet is grep-based (whole-word counts) and only tracks spreading; it can't prove a hypothesis is unused, but it is described that way. The allowlist line removal is consistent. ROADMAP edits are append-only.

Summary for PR description: Removes the Prop shell field CuspData.Iso.map_inertia (now the subtype over IsoData cut out by the defining predicate Compat; a definition, not a theorem). Adds the scripts/debts.txt grep-ratchet for the 21 named hypotheses of STATUS §2c (--debts, also run by --report/--ratchet). Refreshes ROADMAP §3.2/§5 (append-only). Remaining: [AbsTopI] Lemma 4.5 (v) is still open, and the named debts are tracked, not discharged. Validation: CI build green at b0fe049; --debts passes.

VERDICT: APPROVE b0fe0498051aa6440ce3a5218f06e7f918b4cc93
