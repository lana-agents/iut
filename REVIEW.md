Independent review of lana-agents/iut PR #8 at b9304613ec0670c2a00bc33d80e553a50491c264

Scope: the full diff `origin/main...b930461` (5 files, +422): new `Iut/Anabelian/Genuine/GeomConn.lean` and
`Iut/Multiradial/PrimeStrip/PiToGGood.lean`, imports in `Iut.lean`, and TODO comments only in
`PrimeStrip/Local.lean` and `PrimeStrip/PivTemp.lean`. Checked against ROADMAP and the T6 row of
`STATUS.md` (branch `reviews/thm311-status`).

## 1. Shells and trust escapes: none found
- The diff adds no `sorry`, `admit`, `axiom` or `native_decide`.
- It adds no `structure` or `class`, so it adds no Prop fields and does not change the shell-lint result.
  `scripts/`, the allowlist and `ROADMAP.md` are untouched.
- No theorem takes a hypothesis that stands in for a result. The one conditional lemma,
  `piToGQuotient_of_bad (h : v ∈ D.VBad → PiToGQuotient D v)`, is an honest case split that reduces
  H3 to the bad places. It is not used to discharge anything.
- `PiToGQuotient` and `PivCountable` keep their definitions; only comments were added.

## 2. Statements
- `exists_mem_Hgp_restrict`: every `g ∈ Gal(k̄/k)`, with `k̄` the algebraic closure of `k` in `Ω`,
  is the restriction of an element of `Hgp E ℓ M pm = Aut(Ω/F_X)`. This is geometric connectedness of
  `X` over `k`, the surjectivity in the homotopy exact sequence `1 → Δ → Π → G_k → 1`
  (IUT I Def 3.1 (e)), so it is the right statement. `Hgp` is the genuine subgroup from `Genuine/Pi1.lean`
  (`σ Q_ℓ = ±Q_ℓ + T`, `T ∈ M̄`), not a degenerate one.
- The proof is mathematically sound:
  - `Q_ℓ` has transcendental `x`-coordinate because `ℓQ_ℓ` is the generic point.
  - `k(Q_ℓ) ≅ k(E)` through `ffEmb`, and `k(E) ⊗_k k̄` is a domain (elliptic-curves
    `isDomain_tensor_functionField`), hence a field.
  - `g` extends over `k(Q_ℓ)` by `exists_algHom_of_splits'`.
  - `x ∈ k(Q_ℓ)`, so the extension lies in `Gal E`; it fixes `Q_ℓ`, so it lies in `Hgp`.
  - The `Qpt = 0` case is excluded correctly.
- `piToGQuotient_of_not_mem_VBad`: the exact `PiToGQuotient D v` (surjective, and open subgroups have
  open images) for `v ∉ V^bad`. It is not weakened. It unfolds `piData` with `if_neg`, so it really
  concerns the profinite `π₁(X̲_v) → G_v`.
- `isOpen_map_of_compactSpace` (compact group onto a T2 group) is correct. It is not in Mathlib in this
  form, and I found no duplicate in iut or its dependencies. The `ffEmb` in `Reconstruction/Thm19` is a
  different declaration in another namespace, with no clash.

## 3. Build
- **Local build: incomplete.** I ran `lake exe cache get` and then
  `LEAN_NUM_THREADS=2 lake build Iut.Anabelian.Genuine.GeomConn Iut.Multiradial.PrimeStrip.PiToGGood …`.
  The sandbox has no cache for iut's non-Mathlib dependencies (pi1, tfg, elliptic-curves, …), and the
  2-hour background limit stopped the build while it was still compiling them. It had reached
  `Iut.Anabelian.Genuine.Inertia`. I did not get a local result for the changed modules.
- **CI, used instead:**
  - Run 48947171270 at the head SHA `b930461`: `✔ Built Iut.Anabelian.Genuine.GeomConn (23s)`, with no
    warnings and no `✖`. The job then timed out after 320 minutes, as it does on `main`, before it
    reached `PiToGGood`.
  - Run 48942670970 at `be5237d`: `✔ Built Iut.Multiradial.PrimeStrip.PiToGGood`, with no `✖` before
    the timeout. `GeomConn` built there with only linter warnings (line length, `open scoped
    Classical`, unused section variable).
  - `be5237d..b930461` changes only `GeomConn.lean`, and only in style: line wraps,
    `attribute [local instance low] Classical.propDecidable` in place of `open scoped Classical`
    (the same instance), and an `omit`. No statement changed, so the `PiToGGood` result carries over.
  - The second run at the head SHA (48947175438) was still running when I wrote this.
- The only other edits, to `Local.lean` and `PivTemp.lean`, are comments.

## 4. PR description
- What it says is proved and what remains is accurate. Neither T6 deliverable is fully discharged:
  - `PivCountable` remains open everywhere.
  - H3 remains open at `V^bad`.

  Both debts are stated plainly, with reasons, and recorded as `TODO(MR18)` and `TODO(MR20)` in the
  code. This is a partial but honest step on T6, and the manager should keep T6 open.
- Non-blocking: the "Validation" section still says the builds are "in progress". It should be updated
  with the CI results above.
- Non-blocking: `GeomConn.lean`'s module docstring cites `QField_fixing_le`, but the proof uses
  `act_eq_self_of_fix` directly.

## 5. Code quality
- The code follows the conventions of the surrounding files (namespaces, docstrings, `TODO(MRxx)`
  comments) and adds no duplicated declarations.
- The consumers that take H3 as an argument (`Cor53Bij.lean:90`, `MonoAn.lean:309`,
  `VdashRes.lean:600`) are not yet specialised to `V^good`. That is fine for this PR; it can be a
  follow-up.

VERDICT: APPROVE b9304613ec0670c2a00bc33d80e553a50491c264
