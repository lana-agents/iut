Independent review of lana-agents/iut PR #25 at 89cc0486c89e84812c92b270e4f14d69eb00c220

Title: MR10 T7 step 1 (wave 3): automorphisms of E_Λ, the involution [-1], and E → E/[-1]

Scope: there is one commit against current `main` (104e940). It changes 6 files (+423/−5):
`Iut.lean`, `Elliptic/CuspModel.lean`, the new `Elliptic/EllAut.lean`, the AutHolomorphic README,
the ROADMAP Appendix C and `Plans/MR10Plan.md` §9. Only the ROADMAP and plan notes are added text;
nothing existing in them is rewritten.

## 1. Shells and trust escapes
- The diff adds no `sorry`, `admit`, `axiom`, `native_decide` or `opaque`.
- It adds no new structures, structure fields or `debts.txt` entries.
- The only hypotheses are `Fact (IsEllModel A)`, which is the existing standing assumption for an
  abstract `(E, A) ≅ E_Λ` (used throughout `EllNat`/`CuspModel`), and `IsIso` arguments on maps.
  None of them stands in for a result that should be proved.
- `scripts/shell_lint.sh --debts` passes on the PR head.
- `ellNeg A` is defined through `chosenIso A`. Its independence from the model is proved, not
  assumed: `eq_ellNeg_of_recAdd` gives uniqueness of the inverse for the model-implicit law `recAdd A`.

## 2. Statements
- `isIso_ellStr_iff`: a homeomorphism of `T_Λ ∖ {0}` is an Aut-holomorphic automorphism iff it is
  induced by `z ↦ a z` or `z ↦ a z̄` (`a ≠ 0`). This is the correct classification:
  - holomorphic or antiholomorphic automorphisms of the once-punctured torus extend over the puncture
    and fix `0`, so they are ℝ-linear of this form;
  - translations do not preserve `E_Λ`.
  The proof is genuine in both directions. "Only if" uses the existing diagram classification via
  `isEllCusp_of_isIso`. "If" uses `isMorphism_of_lift`, which needs the lattice preservation proved
  in `rc_mem_lattice_of_eq`.
- `exists_hom_rc_of_isEllCusp` strengthens the existing classification by also exporting the
  coordinate form, which the proof already produced. `exists_hom_of_isEllCusp` keeps exactly its old
  statement as a corollary.
- `ellNeg` lemmas:
  - `ellPt_ellNeg`, `recAdd_ellNeg`, `eq_ellNeg_of_recAdd`, `ellNeg_ellNeg`,
    `ellNeg_eq_self_iff` and `finite_fixedPoints_ellNeg` are correct and non-vacuous.
  - `finite_fixedPoints_ellNeg` is proved via the finite fibre of `[2]`.
  - `ellNeg_natural` holds for every isomorphism. It goes through `ellMap`, which is model-independent.
- `EllH A` is the plain topological quotient by the orbit relation. `toEllH` is proved continuous
  and surjective with fibres `{x, ellNeg x}`, and two-to-one off the fixed points. `ellHMap` is
  proved continuous and functorial.
- Labelling: everything is labelled "towards [AbsTopIII] Cor 2.7 (a)". The file docstring, the PR
  body, the ROADMAP and the plan all say clearly that the orbispace structure on `H`, the torsion-free
  index-2 subgroup characterisation, and Cor 2.4 (cores of a general `X`) are **not** proved. No
  lemma claims a paper result it does not prove.

## 3. Build
- PR CI ("Lean Action CI", run 49716675596) ran on head sha 89cc0486 and succeeded with `--wfail`:
  - `✔ Built Iut.AutHolomorphic.Elliptic.CuspModel`
  - `✔ Built Iut.AutHolomorphic.Elliptic.EllAut`
  - `Build completed successfully (12514 jobs)`
- I did not build locally because CI already covers the head.

## 4. PR description
It is accurate for this diff. Proved: listed above. Remaining (TODO(MR10)): an orbispace structure
on `H` (the exact count of 3 fixed points, `T_Λ[2] ≅ (ℤ/2)²`); identification with the torsion-free
index-2 subgroup of the orbifold π₁; Cor 2.4 for general elliptically admissible `X` (e.g.
`E ∖ E[l]`). H5 and the shells are untouched, and `debts.txt` is unchanged.

## 5. Conventions and duplication (non-blocking nits)
- `rcHomeo` duplicates the inline homeomorphism `R` in `CuspModel.lean` (around line 194).
- `rc_add` duplicates the inline `cases δ <;> simp [rc, mul_add, map_add]` in `CuspModel.lean`.
- Both could be reused there in a follow-up.
- `ellNeg_comm` is `ellNeg_natural` specialised to `E' = E`. It is fine as a named "central" lemma.
- The `toEllH` docstring says "the double cover `E → H`". It is a branched double cover of the
  coarse space, not an `IsCoveringMap`. The file docstring makes this clear, but a word like
  "branched" would avoid misreading.
- `isCoveringMap_homeomorph` is a generic helper. I found no Mathlib lemma with that name; it could
  go upstream.

None of these blocks the merge.

VERDICT: APPROVE 89cc0486c89e84812c92b270e4f14d69eb00c220
