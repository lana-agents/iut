Independent review of lana-agents/iut PR #44 at c8a6f940ccd1de582ae2b90362080d4e4a7c5651

Scope: `git diff origin/main...c8a6f94`: `Theater/Pull.lean` (new), `Theater/DHT.lean` (new), `Iut.lean`, ROADMAP shell #9 row,
`debts.txt` (hEl 37→41, hDGC 343→347), shell-lint allowlist (+4 `def` entries). Checked against `Plans/MR30Phase1.md`
§4 WP-H1 (branch `mr30-phase1-plan`) and ROADMAP §1.3 (L1)–(L3).

## Checks run
- **CI on the head:** green. Run 50938547773 (headSha c8a6f94): `build` and `import-order` succeeded, the cache jobs were skipped.
- **Local build:** I merged the head into current main (`cf8dc5c`) and ran
  `LEAN_NUM_THREADS=2 lake build Iut.Multiradial.Theater.DHT`. It succeeded with no warnings or errors in `Pull`/`DHT`.
- **Trust escapes:** none in the diff (no `sorry`, `admit`, `axiom` or `native_decide`).
- **`scripts/shell_lint.sh --debts` and `scripts/check_root_imports.sh`:** both pass (rc 0) on the local merge with main.
  The PR branch itself is older than these scripts.
- **Mergeability:** the branch is based on `8e4a2a0`, and **`scripts/debts.txt` conflicts with main**. #38 raised hDGC to
  348 and added `Phase1StripHyp`. The correct resolution is `hDGC 352`, `hEl 41`, keeping both comment blocks. With
  that resolution the lint passes.

## Assessment
**No shells (L1–L3).** OK.
- `DHT D` holds genuine objects: `DStrip`s, `DCircCat`, `DCircPmCat`, and the bridges as `PolyMor`s of Galois categories.
- The `Prop` fields `isNF`/`isEll` are the defining conditions of a bridge (Def 4.6 (ii), 6.11 (ii): "isomorphisms with
  the model conjugating †φ to φ"). The same holds for `Iso.compat_NF`/`compat_Ell`. Allowlisting all four as `def` is
  legitimate.
- `ofThetaData` is computed from `D`: `T = labCuspPmCirc D` (the cusps of X̲_K), the tautological strips, `B(C̲_K)⁰` and
  `B(X̲_K)⁰`, and the model bridges. `nonempty_iso` is a real proof through the model.

**`Pull.lean`.** Correct and useful:
- the transport is well defined on the quotient;
- it has congruence, functoriality and an inverse;
- `PolyMor.pull_comp` is proved in both directions.

**Faithfulness of the definitions.**
- On `J`, an isomorphism of theaters is the identity. This is right: an iso of F_ℓ^±-groups acts by ±1, so it induces
  the identity on |F_ℓ|∖{0}.
- `isEll` uses one chart of `T`. Chart independence is not proved, but the module docstring says so.
- `V^arc`, the Θ^±-bridge and the gluing of `†D_J` with `†D_T` (Prop 6.7) are missing. The docstring, the ROADMAP row
  and the last commit message all list them as remaining. These are honest omissions.

**Defect: `DHT.phiEll_equivariant` is vacuous as stated.**
- It is `∃ act, (∀ b b', act b ∘ act b' ⊆ act (b+b')) ∧ ∀ t t' b, … ∃ g, ∀ v, phiEll t ∘ act b ⊆ …`, with only `⊆`
  and an existential `act`.
- `act := fun _ => ∅` satisfies it. I checked this in Lean: against the built `DHT` olean, the following compiles.
  ```lean
  refine ⟨fun _ => ∅, fun _ _ => ?_, fun t t' b _ => ?_⟩
  · rintro c ⟨a, ha, _⟩; exact ha.elim
  · obtain ⟨f, E, -⟩ := A.isEll
    exact ⟨fun v => (f t v).trans (f t' v).symm, fun v => by rintro c ⟨a, _, d, hd, _⟩; exact hd.elim⟩
  ```
- So the theorem the docstring advertises as "the translation-equivariance of the D-Θ^ell-bridge" carries no content.
  This is criterion 2: a statement must not be vacuous.
- `phiNF_equivariant` has the same shape but uses `=`, and the transported `phiNFStarEps` is nonempty, so `∅` does not
  satisfy it. It is weak (the action is existential, not tied to Aut(†D^⊚)) but not vacuous. Tying the action to the
  isomorphisms, as proposed below, would strengthen it too (optional).

**Minor (not blocking).**
- (a) The plan says that for WP-H1 `hS` "is derived from hDGC (row 4)". `phiNF_equivariant` still takes `hS` as an
  argument. This matches the existing `actStar_comp`/`exists_normCK_eq`, and no derivation lemma exists in iut yet, so it
  is fine as follow-up work.
- (b) `JStar D` is the model's |F_ℓ|∖{0}, not |T|∖{0}. The two are canonically equal (charts differ by ±1), but the
  docstrings say `J = |T| ∖ {0}`. One sentence would make this precise.
- (c) The paper numbering is marked "verify". That is honest; resolve it later.

**PR description.** It is accurate apart from the advertised `phiEll_equivariant`. It should say "the NF case uses hEl,
hS, hDGC, hj" (it does). The last commit message is the authoritative status and agrees with the diff.

**Conventions and duplication.** No duplicate declarations found. `Twist.precomp`/`Twist.of_iso` are new small lemmas.
`castIso` is generic; consider moving it to `DStrip` later (optional).

## Summary for the manager
WP-H1 (D-part) of `Plans/MR30Phase1.md`: object-level D-Θ^{±ell}NF-Hodge theaters `DHT D`. The bridges are genuine
poly-morphisms of Galois categories.

What the PR adds:
- `Theater/Pull.lean`: transport of `GalMor`/`PolyMor` along equivalences. It is well defined, functorial and invertible,
  and compatible with composition (`PolyMor.pull_comp`).
- `Theater/DHT.lean`:
  - the model `phiEllT` (`phiEllCsp` followed by the cusp translations `actEll`);
  - `DHT D`: the capsules `†D_T` and `†D_J`, `†D^⊚`, `†D^⊚±`, and the D-NF- and D-Θ^ell-bridges at `V^non`. Each bridge
    carries its defining condition (Def 4.6 (ii), 6.11 (ii)): it is conjugate to `phiNFStarEps`/`phiEllT`;
  - `DHT.Iso` (`refl`/`trans`/`symm`), compatible with both bridges;
  - `ofThetaData D`, with index group the cusps of X̲_K;
  - `nonempty_iso`, the cusp labels, and the F_ℓ^⋇-equivariance of the NF-bridge. The NF-equivariance uses the existing
    debts hEl and hDGC, plus hS and hj.

Not covered: `V^arc`, the D-Θ^±-bridge, the gluing `†D_J`/`†D_T` (Prop 6.7), chart independence and automorphism
groups (Prop 6.6 (iii)), and the F-part (WP-H2).

No new debt; hEl and hDGC are raised by 4 each. CI is green.

## Required changes
1. Make `DHT.phiEll_equivariant` non-vacuous. Right now `act := fun _ => ∅` satisfies it (checked in Lean). One way:
   state it for the explicit action, the transport of `actEll D b` along the equivalence `E` witnessing `isEll`, e.g.
   `∃ f E, (∀ t v, A.phiEll t v = (phiEllT D (A.T.chart t) v).pull (f t v) E) ∧ ∀ … , (A.phiEll t v).comp ((actEll D b).pull E E) ⊆ …`.
   Another way: add a non-degeneracy clause, such as `act 0` being the transported `Aut_csp`, or nonemptiness of the
   composite. Or prove equality. Adjust its docstring and the commit/PR status line to match.
2. Rebase onto (or merge) current `main` and resolve the `scripts/debts.txt` conflict (`hDGC 352`, `hEl 41`, keep both
   comment blocks). Re-run `scripts/shell_lint.sh --debts` and `scripts/check_root_imports.sh`, and get CI green on the
   new head.

VERDICT: CHANGES NEEDED
