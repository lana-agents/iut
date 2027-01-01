# PR #166 (wp-cycr): merge of origin/main (#165 WP-GAP4), merge commit 686dc761

Conflicting files (both sides kept):
- `Iut/Multiradial/Thm311.lean`: V^bad tuple of `Thm311iii` is now
  `… ∧ LimV ∧ XmuLimV ∧ CycV` (7 parts); `thm311_iii_pieces` supplies both; the `thm311_cyc`
  projection gained one `.2` (CycV is now the 7th part). Docstrings merged (GAP4 paragraph, then
  CYCR paragraph). No other Lean declaration changed.
- `Plans/Phase1Status.md`, `Plans/MR30Phase1.md`: table rows of both PRs kept; step paragraphs
  of both kept.
- `scripts/debts.txt`: comment lines of both kept; lines for Phase1Hyp, EtThCor219Cyc taken from
  this PR, counts recounted.

Debt counts (`scripts/shell_lint.sh --debts`): Phase1Hyp 48 -> 49 and EtThCor219Cyc 64 -> 68. All
extra occurrences are documentation (docstrings/plan text) of the existing named hypotheses, or
pass-throughs; none is a new hypothesis. Other touched debts (NikolovSegal, DeltaXTwoGenEtV,
TempSlimPiX) already matched.

Review docs items (no Lean statement changes): "weaker than [EtTh] Cor. 2.19 (i)" added to the
`Thm311iiicCycV`, `Thm311iii`, `thm311_cyc` docstrings and Phase1Status §2.2; "algorithmic relation
`IsCyc` (the paper's isomorphism of cyclotomes)" reworded in Thm311iiicCyc.lean, Phase1Status,
MR30Phase1 WP-CYCR row; "compatibility over `N` not stated"; "numbering unchecked" in the
`Phase1HypCyc` debts line. Lean lines are <= 100 characters.

No local lake build (OOM); verification by CI.
