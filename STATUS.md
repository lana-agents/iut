# IUT III Thm 3.11 (MR30) — status refresh, 2026-12-11 (version 2, still partial)

Base: iut `upstream/main` = `a6f2bed` (2026-12-06). There are 358 commits since the roadmap (2026-10-16), and `Iut/` has ~232 k lines.
Sections for MR12–MR30, the shell list, the dependency repos and the next wave will follow in the next commit.

## 1. Milestones MR0–MR11

| MR | status | evidence | left | size left |
|---|---|---|---|---|
| MR0 spec, lint | **done** | `Multiradial/Spec.lean` (`Ind12Action` l.141, `MRRep` l.159); `scripts/shell_lint.sh --ratchet` in `.orchestra/validation.sh:61` | none (at MR30: allowlist without shell/statement entries) | 0 |
| MR1 Θ-data | **partial** | 95ca8e7 (`decomp := decompGroup`, `decomp_eq`; shells #6, #38 gone); 3d1f3f8 (`CoreOfJ.lean`, `thetaDataOfJ`: #39 reduced to a condition on j) | **#37** `Anabelian/Local.lean:52` `IsThetaRootModel := IsTypeOneZModPM` still present; `IsThetaRootModel_iff_EtTh` missing (needs `Δ^ell ≅ E[ℓ]` and `Π^tp ↠ ℤ`, i.e. MR13/MR14) | 2–3 k / 2–3 sessions |
| MR2 π₁ | partial (in pi1/oka) | iut uses pi1 ed24c6c (`Cusp/SurfacePi1.lean`) | see §dependency repos | — |
| MR3 weights | partial / mostly missing | b4f3e57 (Lemma 4.5 (v) consumer) | shell #35 `Cusp/Weights.lean` `IsQCyclotomic` hypotheses; Cor 1.10 (c) blocked | see repos |
| MR4 LCFT | partial | iut uses `artin_transfer`, `artin_naturality`, `h2ZHatOneEquiv` | #43 duality shells live only in LCFT; iut does not need them as built | — |
| MR5 Kummer | partial | CKT 1d5194f | Prop 1.6 (ii) (K4, `J^d`) | — |
| MR6 p-adic Hodge | **not started** (padic-hodge repo exists, last push 2026-10-19; not pinned) | — | everything | 150–400 k |
| MR7 [LocAn] | not started (existence half) | uniqueness `relIsomDGC_unique_padic` in curves-jacobian | `hDGC : RelIsomDGC.Exists` (belyi `Anabelian/LocAn.lean:305`) is passed as an argument ~326 times in `Reconstruction/Thm19/*`, `Cusp/*` | 60–150 k |
| MR8 Belyi cusp | **iut side done modulo MR7** | 3742d75 (shell #34 removed), 171522b, fbfa466 | local version `BelyiCuspSpecLoc` over K/ℚ_p (generalise cj `GaloisBelyiInput` `Cusp/Cor37b.lean:164` from `[NumberField]` to `[IsSlimGk]`) | 1–2 k / 2–3 sessions |
| MR9 AbsTopIII 1.9 / 1.10 | **partial, large progress** (120 commits; ~51 k lines in `Reconstruction/`) | `Thm19/RecFunctionField.lean:103,117` `recFunctionField`, `recFunctionFieldEquiv`; 2f72fc0 (`hEl`); 51cd1a5 (`CvLine`, κ-coric) | debts `hDGC` (MR7), `hEl` ([AbsTopI] Thm 1.7 (iii)), `PFixedLift`, Cor 1.10 (c) (MR3), K4; **R8b step 3**: local `RecTripleIso` along `Aut(Π_v)`; instance `IsTorallyKummerFaithful` for `completionAt` | 3–6 k / 5–10 sessions |
| MR10 Aut-holomorphic | partial (paused since 2026-10-25) | `Iut/AutHolomorphic/` ~9 k lines; be269cb, f357df2 | T7 (cores, `E → H` for general X; Cor 2.7 (a)), co-holomorphicisations, `A_p` via frames; shells #18, #22 | 6–12 k / 6–10 sessions |
| MR11 log-shells | **done** | `Reconstruction/Local/LogShellMono.lean`, `UnitBall.lean` (#36 gone) | naturality of `h1ZHatGAbEquiv` possibly open | ~0 |

Decisions the MR9 lead has to make (z4 hand-off, `Plans/MR9Plan.md` end):
1. widen `hDGC` to sub-p-adic fields (recommended), or add a separate debt `BelyiCuspSpecLoc`;
2. when to start the `completionAt` local-field instance.
