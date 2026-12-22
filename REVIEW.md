Delta review of lana-agents/iut PR #43 at 028d668eebcdf53f0769ae5f3cdb940855bfd61b (previous review: `reviews/iut-pr43`, head fc390b1)

## Required changes from the previous review

1. **Conflict with main: done.** Head 028d668 is `c6d256d` (merge of `main` at cf8dc5c) plus one docstring-length commit. `git diff cf8dc5c 028d668` outside `LogShell/` touches only `Iut.lean` (+5 imports), `Plans/MR30Phase1.md` (+7 lines, the WP-A1 status) and nothing else. So `Main.lean`, `scripts/debts.txt` and `ROADMAP.md` are exactly main's versions at the merge base, and both sides of `Iut.lean` and the plan are kept.
   - Main has moved on since (now b01db78: #40, #45, #48). I trial-merged 028d668 with current `origin/main`: it merges cleanly, and `git diff origin/main HEAD` is exactly the 5 LogShell files, +5 imports in `Iut.lean` and +7 plan lines. On that merge `scripts/shell_lint.sh --debts` ("named debts checked") and `scripts/check_root_imports.sh` ("No update necessary") both pass. They also pass on 028d668 itself.
   - GitHub currently reports `mergeable: UNKNOWN` (not CONFLICTING); it is just recomputing after main moved.
2. **Stale module docstrings: done correctly.** `git diff fc390b1 028d668 -- Iut/Multiradial/LogShell` changes only docstring text in three files:
   - `Ism.lean`: "Not done here" now points to `mem_IsmG_iff_Ism`, `mem_Ism_iff_IsmR`, `image_monoShell'` and `range_kummerTaut'` as done, and lists as not done only the composite single theorem and `monoShell' G` vs `monoLogShell G`.
   - `Kummer.lean`: the comparison with `PrimeStrip.IsmV` is `mem_Ism_iff_IsmR` in `IsmCompare.lean`; only the composite theorem is declared missing.
   - `NonArch.lean`: states the identification with `IsmV` is in two steps (`Kummer.lean`, `IsmCompare.lean`) and that the composite is not stated.
   All the names cited exist in the files. The claims are accurate and do not overstate. No Lean statement or proof changed, so there is nothing that needs recompiling beyond CI. (Docstring layout is a little ragged: a few short wrapped lines. This is cosmetic.)
3. **PR body: NOT yet updated.** At the time of review the body still lists only Frame/NonArch and says the diff contains #38's commits "until #38 merges". It is metadata, not part of the branch. The manager should replace it with the summary below when finalising; this is the only open item.

## Nothing else changed

Apart from the merge and the three docstring edits, the only other change is the "Shorten docstring lines" commit (028d668), which is part of the docstring diff above. No other file in the PR differs from fc390b1 except via the merge (Main.lean, debts, ROADMAP, Plans/MR9Plan.md, `PrimeStrip/LocalAbsGCConst.lean` and `Thm19/ConstKummerConj.lean` all come from main #35/#38, identical to main at cf8dc5c).

## CI on 028d668

`build`, `import-order` and `changes` all SUCCESS; the three lake-cache jobs are SKIPPED, as expected for a PR. Since only docstrings changed relative to fc390b1 (which built all 5 modules), I did not recompile locally.

## Summary for the manager (usable as the final PR description)

> **MR30 WP-A1: mono-analytic log-shells of D⊢-strips at V^non**
>
> Work package WP-A1 of `Plans/MR30Phase1.md`. New files: `Iut/Multiradial/LogShell/{Frame,NonArch,Ism,Kummer,IsmCompare}.lean` (about 1.5k lines), plus the 5 imports in `Iut.lean` and a WP-A1 status entry in the plan. No sorry, axiom or native_decide. No new hypotheses or debts. Plan row #16 `AbsTopIIIProp58` is not needed. (#38 has merged; this branch is merged with main.)
>
> - `Frame.lean`: for a datum `S` with a functorial `Aut(G)`-action, the contracted product `Shell A X = {(e : X ≌ B(G)⁰, x ∈ S)}/Aut(G)`. It makes no choice and is functorial in classes of equivalences (IUT I §0). On the model it is a bijection (`OrbitEquivRecon`, `conj_of_isoFunctor_iso`, inner-trivial action). Frame-local permutation subgroups (`localSubgroup`) are natural.
> - `NonArch.lean`: `logShellFunctor D : DVdashStrip D ⥤ Type`, `P ↦ ∏_{v∈V^non} 𝓘(P_v)`, with `𝓘(G_v) = monoLogShell`. At the tautological strip it is in bijection with `𝓘(G_v)` (`tautEquiv`), and `kummerTaut` is injective with range `ι(𝓘_{K_v})`. `logVolV v` is the normalised Haar log-volume.
> - `Ism.lean`: built from `G` alone: `O^{×μ}(G)`, the lattices `latticeG`, `IsmG G` (continuity not imposed), `monoShell' G = (p*)⁻¹ ⊗ O^×(G)`, `logShellFunctor' D`, and `IsmOn X`, the natural Ism-indeterminacy of a constituent (equal to `IsmG G_v` through any identification); `IsmStrip P` acts on `(logShellFunctor' D).obj P`.
> - `Kummer.lean`: via local class field theory, `image_monoShell'`, `mem_IsmG_iff_Ism` (`IsmG G_k` ↔ `Reconstruction.Ism p Ω k`) and `kummerTaut'` (injective, range `ι(𝓘_{K_v})`).
> - `IsmCompare.lean`: `mem_Ism_iff_IsmR`: `PrimeStrip.Ism p K` (local factor of Main.lean's Ind2) equals `Reconstruction.Ism p Q̄_p K` under `LogLink.oxMuEquiv`.
>
> Design note: a fixed group `IsmV D v` cannot act naturally on the log-shells of all strips, because it does not commute with `Aut(G_v)`. The natural (Ind2) action is `IsmOn`, identified with `IsmV` at the tautological strip in two proved steps.
>
> Remaining: the composite `IsmG G_v ≅ IsmV D v` as one theorem (both steps proved), `LogShellV ≅ LogShellV'`, and the choice of a fixed (Ind2) group (WP-A3/RAW). `V^arc` is WP-A2.

## Verdict

Required changes 1 and 2 are done correctly and CI is green. Only the PR body (item 3) remains; replace it with the summary above. The code and docstrings are approvable.

VERDICT: APPROVE 028d668eebcdf53f0769ae5f3cdb940855bfd61b
