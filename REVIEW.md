Independent review of lana-agents/iut PR #49 at 86186ae1fbd04749f4aa13f985c21fb065fd6ccc

Diff (vs main 0aea707): `.github/workflows/lean_action_ci.yml` (+ a "Shell lint" step running `scripts/shell_lint.sh --ratchet` after the build) and `scripts/shell_lint_allowlist.txt` (+`BelyiData.finDim`, +`GeomModel.charZero`, −`GeomModel.numberField`). No Lean code changed; no sorry/axiom/native_decide.

## 1. Shells
Checked the new allowlist entries against the pinned curves-jacobian (fead165):
- `GeomModel.charZero` is the instance field `[charZero : CharZero M]` of the field of definition; `GeomModel.finDim` is `[finDim : FiniteDimensional K M]`. Both are defining conditions of "finite extension of char 0", not theorem-carrying fields. OK as `def`.
- `BelyiData.finDim : FiniteDimensional K M` ("M is a finite extension of K") is a defining condition. OK as `def`.
- Removing `GeomModel.numberField` is right: the field no longer exists.
No hidden shell found.

## 2. Does it pass? — NO
The PR's CI `build` job fails, in the new step itself. Log of "Shell lint":
```
shell_lint: 2 Prop field(s) NOT in the allowlist:
  + Iut.Multiradial.PrimeStrip.OneParam.continuous
  + Iut.Multiradial.PrimeStrip.OneParam.map_add
```
These come from `structure OneParam` (`Iut/Multiradial/PrimeStrip/ArcLogShell.lean:168`, from #45, merged on main). They are not in the allowlist on main either (`git grep OneParam origin/main -- scripts` is empty), so main's `.orchestra/validation.sh` ratchet is also failing, and this PR would additionally turn main's CI red. The fields are `Continuous toFun` and `toFun (s+t) = toFun s * toFun t`; that is, they define "continuous homomorphism ℝ → Mˣ" (the docstring says so), so `def` is the right tag. They are not shells, but they must be allowlisted for the lint to pass. (The PR branch is also based on 8e1ce40, before #45/#48/#43, so the author could not see this locally; it should be rebased on current main and the lint re-run.)

## 3. Build
CI `build` fails only at Shell lint (the Lean build and `--wfail` before it passed). `import-order`, `lake-cache-dry-run`, `lake-cache-verify`, `changes` pass. I did not run the lint locally (needs the full build).

## 4. Description / conventions
The workflow step is placed sensibly (after build, `LC_ALL: C`, same call as validation.sh). Adding the lint to CI is fine once the allowlist is complete.

## Required changes
1. Rebase on current main (0aea707) and add `Iut.Multiradial.PrimeStrip.OneParam.continuous` and `Iut.Multiradial.PrimeStrip.OneParam.map_add` to `scripts/shell_lint_allowlist.txt` as `def` (defining fields of a continuous one-parameter subgroup), keeping the three other changes.
2. Re-run `scripts/shell_lint.sh --ratchet` (CI) and have it pass before merge; if other new Prop fields appear after the rebase, classify each (def vs shell) rather than bulk-allowlisting.

VERDICT: CHANGES NEEDED
