Independent review of lana-agents/iut PR #44 at c8a6f940ccd1de582ae2b90362080d4e4a7c5651

(partial, in progress)

- CI on the head: build, import-order green (run 50938547773, headSha c8a6f94).
- No sorry/admit/axiom/native_decide in the diff.
- The branch is based on 8e4a2a0, not on current main: `scripts/debts.txt` conflicts with main (#38 raised hDGC to 348
  and added Phase1StripHyp). On a local merge resolved as hDGC 352, hEl 41, `shell_lint.sh --debts` and
  `check_root_imports.sh` pass.
- Under review: `phiEll_equivariant` can be satisfied by `act := fun _ => ∅` (a vacuous statement).
