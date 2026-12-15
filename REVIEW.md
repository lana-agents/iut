Independent review of lana-agents/iut PR #17 at 41d755783a0e1430885a4c298955536cdfc0f390

Scope: `git diff origin/main...41d7557` (with origin/main = 15af01d): new `Iut/Multiradial/MonoTheta/Rigidity.lean` (384 lines),
one import in `Iut.lean`, one ROADMAP progress note.

## 1. Shells / trust escapes
- No `sorry`, `admit`, `axiom`, `native_decide`; no new structures (allowlist unchanged, correctly).
- Discrete rigidity: the new theorems add no hypotheses. They reuse `kummer`'s (`hact`, `hKumF`, `hKumF'`, `hKummer`,
  all from #13) levelwise and `Env.discreteRigidity_env`'s (tower data and `hlift`, already on main as a recorded
  MR15 Layer-B debt). `discreteRigidity_envF` = `discreteRigidity_env` ∘ `kummerN`. `frobSystem_isoModel` is its
  special case with `S.X n = envF (Θ n)`. This is honest, if thin, plumbing. OK.
- **Constant multiple rigidity: the content is assumed, and what remains is a coset lemma.**
  `isNormalizedAt_mul_kummer_iff` says: if `x^*η ~ κ₀ ∈ Kμ` (hypothesis `hn`), then `x^*(η·κ∘aug) = x^*η·κ` is
  `~` an element of `Kμ` iff `κ` is. `Kμ` is an arbitrary subgroup of `Gk → μ`, and the proof is three lines
  of group arithmetic. Nothing in this section mentions a `MonoThetaEnv`, an isomorphism of environments, or
  `envD`/`envF`. The mathematical content of [EtTh] Thm 1.10 / Cor 2.19(iii) is that the classes recovered
  from the environment are normalised at the (group-theoretic) evaluation points up to `μ_N`, so the
  environment fixes the constant multiple. That content sits entirely in the hypothesis `hn` (and in the
  unproved link `Kμ` = Kummer image of `μ_{2l}`).
  Note also that `Env.kummerIso` (Model.lean:585) gives `envD η ≅ envD (η·κ∘aug)` for every `κ ∈ Kum`. So
  `IsNormalizedAt`, as defined, is *not* an invariant of the isomorphism class of the environment, and the
  file does not show that the environment determines the constant multiple. `isNormalizedAt_etaF_iff` is
  `isNormalizedAt_iff_of_cohomologous` applied to `hKummer`, so it is immediate.
  These lemmas are correct and may be useful, but they are labelled "**Constant multiple rigidity** (IUT II,
  Prop. 1.4; [EtTh] Thm 1.10, Cor 2.19(iii))". That label presents a hypothesis-plus-coset lemma as the
  rigidity theorem. The module docstring and the PR do say "algebraic form", but that is not a strong
  enough disclaimer.

## 2. Statements / citations
- ROADMAP §6.4 (MR23) lists constant multiple rigidity as **IUT II Cor 1.12**, not Prop 1.4, and the PR
  itself says it could not check the IUT II numbering. The constant-multiple section should not cite
  "IUT II, Prop. 1.4". Discrete rigidity as Prop 1.5 fits the roadmap's "Prop 1.1–1.5 … projective
  systems" but is likewise unverified. Primary citations should be [EtTh] Cor 2.19(ii)/(iii).
- The discrete-rigidity statements are faithful to [EtTh] Cor 2.19(ii), modulo the existing `hlift` debt.

## 3. Build
CI run 49510500204 (Lean Action CI, headSha 41d7557…) concluded **success**. The log shows
`✔ Built Iut.Multiradial.MonoTheta.Rigidity` and `Build completed successfully (12505 jobs)` (`--wfail`).
I did not build locally.

## 4. PR description
The "Validation" section is stale ("Pending"). It should say that CI passed at 41d7557. The "What is proved"
section overstates constant multiple rigidity (see above). Debts are otherwise listed accurately.

## 5. Conventions / duplication
No duplicates found. `Cohomologous.refl/symm/trans/mul/inv` do not exist elsewhere. Optional: they belong in
`Iut/EtaleTheta/MonoTheta.lean` next to `Cohomologous`, not in the root namespace of a Frobenioid file.

## Suggested PR description summary (for the manager)
**Proved:** discrete rigidity for the Frobenius-like environments. Any projective system levelwise isomorphic to
`envF (Θ n)`, in particular `(envF (Θ n), γ n)` for any transitions `γ`, is isomorphic to MR15's model system
(`discreteRigidity_envF`, `frobSystem_isoModel`, via `kummerN`). Also an algebraic lemma about normalisation of
theta cocycles at an evaluation section: normalisation is invariant under coboundaries, and normalised constant
multiples form a `Kμ`-coset (`isNormalizedAt_mul_kummer_iff`, Frobenius-side versions via `hKummer`).
**Remaining debts:** constant multiple rigidity proper ([EtTh] Cor 2.19(iii) / IUT II Cor 1.12): the
normalisation of the genuine theta class at the `√-1` points (`hn`), `Kμ` = Kummer image of `μ_{2l}`, and the
invariance under isomorphisms of environments are all open. Existing debts are unchanged: `hlift`
(Cor 2.18(iv) surjectivity), `kummer`'s hypotheses, `T`/`Θ`/`η` as parameters, `envD` not built from `Π_v`,
Frobenioid transition maps not constructed, shell #25.
**Validation:** CI run 49510500204 green at 41d7557.

## Required changes
1. Stop presenting the constant-multiple section as constant multiple rigidity. Rename or re-docstring
   `isNormalizedAt_mul_kummer_iff`, `isNormalizedAt_etaF_iff` and `isNormalizedAt_etaF_mul_kummer_iff` as
   algebraic normalisation lemmas, e.g. "normalised constant multiples form a `Kμ`-coset". Do not label them
   "Constant multiple rigidity (IUT II, Prop. 1.4)". In the module docstring, the ROADMAP note and the PR
   text, state plainly that constant multiple rigidity ([EtTh] Cor 2.19(iii)) is **not** proved. The
   environment-level statement is open, and the normalisation of the genuine class enters as the hypothesis
   `hn`.
2. Fix the citations. Constant multiple rigidity is IUT II Cor 1.12 per ROADMAP §6.4, not Prop 1.4, and the
   IUT II numbers were unverified. Use [EtTh] Cor 2.19(ii)/(iii) as the primary references, and mark the IUT II
   numbers as tentative or align them with the ROADMAP.
3. Update the PR description: Validation = CI run 49510500204 green at the head commit, and the
   "What is proved" section in line with item 1 (the summary above can be used).

VERDICT: CHANGES NEEDED
