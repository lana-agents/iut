# Delta review of lana-agents/iut PR #44 at 82ae94a

Independent delta review against the previous review (`REVIEW.md` on `reviews/iut-pr44`, at `c8a6f94`).

Commits since `c8a6f94`:
- `ce11ee5`: merge of `origin/main` at `cf8dc5c`.
- `82ae94a`: the review fixes.

Scope: `git diff c8a6f94 82ae94a`.

## Required change 1: `DHT.phiEll_equivariant` must not be vacuous. Done.

**New statement** (`Theater/DHT.lean`, `phiEll_equivariant`):
```lean
theorem phiEll_equivariant (A : DHT D) :
    ∃ (f : ∀ t v, ((A.DT t).non.comp v).C ≌ Dv D v) (E : A.DcircPm.C ≌ dCircPmModel D),
      (∀ t v, A.phiEll t v = (phiEllT D (A.T.chart t) v).pull (f t v) E) ∧
      (∀ b b', ((actEll D b).pull E E).comp ((actEll D b').pull E E) =
        (actEll D (b + b')).pull E E) ∧
      ∀ t t' b, A.T.chart t' = A.T.chart t + b → ∀ v,
        (A.phiEll t v).comp ((actEll D b).pull E E) =
          (A.phiEll t' v).pull ((f t v).trans (f t' v).symm) Equivalence.refl
```

**The action is no longer existential.**
- The action is the explicit transport `(actEll D b).pull E E` of the cusp translations.
- The equivalence `E` is tied to the bridge by the first conjunct, which is `isEll`.
- So the old witness `act := fun _ => ∅` cannot be plugged in.
- Both conclusions are equalities (`=`), not `⊆`.

**Non-degeneracy, checked in Lean** (file below):
- `test_act_nonempty`: `(actEll D b).pull E E` is nonempty for every `E` and `b`. It contains the transport of `autMorN γ`, with `γ` from `exists_psiN_eq_trans`.
- `test_lhs_nonempty`: the left-hand side `(A.phiEll t v).comp ((actEll D b).pull E E)` is nonempty whenever `A.phiEll t v` is. Composites exist by `exists_isComp` with `OrbitEquivRecon` for `Π(X̲_K)`. So the equation is not one between empty sets.
- `test_empty_fails`: with the old degenerate `act := ∅`, the third clause would force a nonempty bridge component to be empty. It is false.

**Local Lean run.**
- Setup: `scripts/fetch-lake-cache.sh`, then `lake build Iut.Multiradial.Theater.DHT`. The build passed (rc 0), with `Pull` and `DHT` rebuilt. The host was overloaded, so `Pull` took 64 minutes here; CI needed 25 seconds.
- `lake env lean Test.lean` passed (rc 0) with no errors or warnings.
- `#check` shows the statement above with the single argument `A : DHT D`.
- `#print axioms` for `phiEll_equivariant`, `actEll_comp` and `phiEllT_comp` gives only `[propext, Classical.choice, Quot.sound]`.

**No new hypotheses.**
- The only argument is `A : DHT D`.
- The file has no `include`, so no section hypotheses are pulled in.
- The proof uses only the new lemmas below plus `isEll`, `PolyMor.pull_comp`, `pull_pull` and `pull_congr`.
- No `sorry`, `admit`, `axiom` or `native_decide` in `DHT.lean` or `Pull.lean`.

**New lemmas.** All three are unconditional and look correct.
- `exists_psiN_eq_trans`: every translation `affPerm 1 b` is `psiN γ` for some `γ`. It follows from `psiXK_map_autPm` and `QuotientGroup.mk_surjective`.
- `actEll_comp`: the reverse inclusion of `actEll_comp_subset`. It factors `γ = (γ γ₀⁻¹) γ₀` and uses `isComp_autMorN`. This turns the old `⊆` into `=`.
- `phiEllT_comp`: `phiEllT t ∘ actEll t' = phiEllT (t + t')`. It follows from `PolyMor.comp_assoc` and `actEll_comp`.

**Docstrings and status.**
- The theorem docstring is accurate.
- So are the module docstring bullets.
- So is the new WP-H1 status line in `Plans/MR30Phase1.md`.
- The docstring's remark "`act 0` is the transport of `Aut_csp`" is not a conjunct of the statement. It follows from `actEll_zero`, which the docstring cites, so it is fine.

## Required change 2: merge `main`, resolve `debts.txt`, lints and CI. Done.

**The merge `ce11ee5` is faithful.** With `mb = merge-base(c8a6f94, cf8dc5c) = 8e4a2a0`, I compared both sides of the merge, ignoring `index` lines:
- `diff(cf8dc5c, ce11ee5)` (the PR side) equals `diff(mb, c8a6f94)`.
- `diff(c8a6f94, ce11ee5)` (the main side) equals `diff(mb, cf8dc5c)`.

The only differences are hunk line offsets and the `debts.txt` resolution:
- `hDGC 352` (main's 348 + 4) and `hEl 41`;
- both comment blocks kept: main's `Phase1StripHyp` block and the PR's WP-H1 block.

Nothing was dropped from either side:
- `Iut.lean` keeps main's new imports (`Main`, `LocalAbsGCConst`, `LocalNFDescent`, `ConstKummerConj`, `DecompIsoAutGen`) and the PR's `Theater.DHT`/`Theater.Pull`.
- `ROADMAP.md` keeps the PR's shell #9 row and main's wave 10 rows.
- `Plans/MR30Phase1.md` comes from main, plus one status line.

**Nothing else changed.** `82ae94a` touches only:
- `Theater/DHT.lean` (the fix);
- `Plans/MR30Phase1.md` (the status line);
- `scripts/debts.txt` (one comment line, the recount note).

**Lints.** On a checkout of `82ae94a`, both pass with rc 0:
- `scripts/shell_lint.sh --debts`;
- `scripts/check_root_imports.sh`.

**CI on `82ae94a`: all green.**
- `build` succeeded. Run 51057210770: `✔ Built Iut.Multiradial.Theater.Pull`, `✔ Built Iut.Multiradial.Theater.DHT`, "Build completed successfully (12575 jobs)".
- `import-order` and `changes` succeeded.
- The three `lake-cache-*` jobs were skipped, as they are on every PR.

**Merge with current main.** Main has since moved to `b01db78` (#40, #45, #48). `git merge-tree --write-tree upstream/main 82ae94a` reports no conflicts.

## Minor (not blocking)
- The new status line in `Plans/MR30Phase1.md` is one long line (about 170 characters), wrapped unlike its neighbours. Cosmetic only.
- The PR description on GitHub is unchanged since before the fixes. Its phrase "the equivariance of both bridges transported from the model" is still true, now in the stronger form. The summary below can replace it.
- The minor points (a)–(c) of the previous review still stand as follow-ups (`hS` not yet derived from `hDGC`, `JStar` docstring, "verify" paper numbers).

## Lean test file used
```lean
import Iut.Multiradial.Theater.DHT

namespace Iut.Multiradial.Theater

open CategoryTheory Topology NumberField Iut.HodgeTheater PmTorsor Iut.Anabelian
  Pi1.Profinite CurvesJacobian.Cusp Iut.Frobenioid Belyi.Anabelian PrimeStrip
  Iut.Reconstruction Iut.Reconstruction.Thm19

variable (D : InitialThetaData.{0})

-- (0) the statement and its axioms: no hypotheses beyond `A : DHT D`
#check @DHT.phiEll_equivariant
#print axioms DHT.phiEll_equivariant
#print axioms actEll_comp
#print axioms phiEllT_comp

-- (1) every transported translation is nonempty, so `act := ∅` is excluded
theorem test_act_nonempty (A : DHT D) (E : A.DcircPm.C ≌ dCircPmModel D) (b : ZMod D.ℓ) :
    ((actEll D b).pull E E).Nonempty := by
  obtain ⟨γ, h⟩ := exists_psiN_eq_trans D b
  exact ⟨_, PolyMor.mem_pull.2 ⟨γ, h, rfl⟩⟩

-- (2) the conclusion, for the `f`, `E` it returns, has a nonempty left-hand side whenever the
-- bridge component is nonempty: it is not an equation between empty sets.
theorem test_lhs_nonempty (A : DHT D) (t : A.T.carrier) (v : Vnon D)
    (hφ : (A.phiEll t v).Nonempty) (b : ZMod D.ℓ) :
    ∀ E : A.DcircPm.C ≌ dCircPmModel D,
      ((A.phiEll t v).comp ((actEll D b).pull E E)).Nonempty := by
  intro E
  obtain ⟨a, ha⟩ := hφ
  obtain ⟨m, hm⟩ := test_act_nonempty D A E b
  obtain ⟨E', hE'⟩ : ∃ E' : A.DcircPm.C ≌ OrbitObj (PiXK D), True := ⟨E.trans
    CategoryTheory.Equivalence.refl, trivial⟩
  have hr : OrbitEquivRecon (PiXK D) (PiXK D) :=
    orbitEquivRecon_profinite D.orb.XKu.genuinePi1 D.orb.XKu.genuinePi1
  obtain ⟨c, hc⟩ := exists_isComp hr a m
  exact ⟨c, a, ha, m, hm, hc⟩

-- (3) the old degenerate witness: with `act := ∅` the third clause would force the
-- (nonempty) transported bridge component to be empty.
theorem test_empty_fails (A : DHT D) (t : A.T.carrier) (v : Vnon D)
    (hφ : (A.phiEll t v).Nonempty)
    (g : ((A.DT t).non.comp v).C ≌ ((A.DT t).non.comp v).C) :
    ¬ ((A.phiEll t v).comp (∅ : PolyMor A.DcircPm.C A.DcircPm.C (PiXK D) (PiXK D)) =
        (A.phiEll t v).pull g CategoryTheory.Equivalence.refl) := by
  intro h
  obtain ⟨a, ha⟩ := hφ
  have : GalMor.pull g CategoryTheory.Equivalence.refl a ∈
      (A.phiEll t v).pull g CategoryTheory.Equivalence.refl := PolyMor.mem_pull.2 ha
  rw [← h] at this
  obtain ⟨_, _, _, hb, _⟩ := this
  exact hb.elim

end Iut.Multiradial.Theater
```

## Summary for the manager
WP-H1 (D-part) of `Plans/MR30Phase1.md`: object-level D-Θ^{±ell}NF-Hodge theaters `DHT D`. The bridges are genuine poly-morphisms of Galois categories.

**What the PR adds:**
- `Theater/Pull.lean`: transport of `GalMor`/`PolyMor` along equivalences. It is well defined, functorial and invertible, and compatible with composition (`PolyMor.pull_comp`).
- `Theater/DHT.lean`:
  - the model `phiEllT` (`phiEllCsp` followed by the cusp translations `actEll`). It now has exact composition laws: `actEll_comp` (`actEll b ∘ actEll b' = actEll (b+b')`, using that every translation comes from an automorphism of `X̲_K`, `exists_psiN_eq_trans`) and `phiEllT_comp`;
  - `DHT D`: the capsules `†D_T` and `†D_J`, `†D^⊚`, `†D^⊚±`, and the D-NF- and D-Θ^ell-bridges at `V^non`. Each bridge carries its defining condition (Def 4.6 (ii), 6.11 (ii));
  - `DHT.Iso` (`refl`/`trans`/`symm`), `ofThetaData D` (index group: the cusps of X̲_K), `nonempty_iso`, and the cusp labels;
  - **equivariance of the bridges:**
    - `phiNF_equivariant`: an equality for an action transported from `actStar`. It uses the existing debts hEl and hDGC, plus hS and hj.
    - `phiEll_equivariant`: unconditional. It is an equality for the *explicit* action `(actEll D b).pull E E`, with `E` the equivalence of `isEll`. This action composes exactly (`act b ∘ act b' = act (b+b')`). The review's vacuity defect (the empty action satisfied the old `⊆` statement) is fixed, and non-degeneracy was checked in Lean.

**Not covered:** `V^arc`, the D-Θ^±-bridge, the gluing `†D_J`/`†D_T` (Prop 6.7), chart independence and automorphism groups (Prop 6.6 (iii)), and the F-part (WP-H2).

**Debts:** no new debt. hEl and hDGC each rise by 4 for one new consumer (`hDGC 352`, `hEl 41` after merging main). `shell_lint.sh --debts` and `check_root_imports.sh` pass, CI is green, and the branch merges cleanly into current main.

VERDICT: APPROVE 82ae94a90afd25e07d90c4e0126287aba093c33d
