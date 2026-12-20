Independent review of lana-agents/iut PR #28 at 4c46aaefa422f1eb3f058ed9f9e7eaa4feefb315

Reviewed the whole diff `origin/main...4c46aae` (main at a004d13; 7 files, +601/−13):
`PrimeStrip/LocalOpenBridge.lean` (new), `Thm19/LocalBcExt.lean` (new), `PrimeStrip/LocalArithBridge.lean`
(refactor), `Iut.lean`, `ROADMAP.md`, `Plans/MR9Plan.md`, `scripts/debts.txt`.

## 1. Shells and trust escapes
- No `sorry`, `admit`, `axiom` or `native_decide` in the changed files. No structure fields added.
- The three new inputs (`DeltaCharacteristicEt`, `PivAutExtends`, `LocalNFConj`) are `def ... : Prop`. They appear
  only as hypotheses of the conditional theorems `fieldLiftAlgOf_of_autExtendsOnce`,
  `fieldLiftEtAlg_of_localNFConj` and `fieldLiftEtAlg_of_localNFConj_good`. None of these theorems is consumed
  downstream, so `FieldLiftEtAlg` is still the open debt where it was used before. Nothing is smuggled in.
- All three are **added to `scripts/debts.txt` as named debts**, each with a one-line explanation, and there is a
  comment block explaining the new counts. `scripts/shell_lint.sh --debts` passes on the PR head (checked
  locally).
- `debts.txt` changes:
  - `DeltaCharacteristic 27 → 35`: 8 new `grep -w` lines in LocalOpenBridge. These are the real consumer
    `deltaCharacteristicEt_of_deltaCharacteristic` / `fieldLiftEtAlg_of_localNFConj_good` plus docstrings. `-w` does not
    match `DeltaCharacteristicEt`. This is an honest increase: the existing debt gets one more consumer.
  - `FieldLiftEtAlg 5 → 9`: the 4 new lines are conclusions or docstrings, not consumers.
  - New lines: `DeltaCharacteristicEt 9`, `PivAutExtends 7`, `LocalNFConj 10`.
- No theorem is true merely by definition and presented as more. `Xv_E` is `rfl` and is labelled that way.
  `PivAutExtends := AutExtendsOnce (Xv D v)` is openly a definition and debt.

## 2. Are the statements right? Are the inputs plausible and weaker than the goal?
- `piToOnce` is `Genuine.pi1MapC` for `X = (E, ℓ, M, false) → E ∖ {O}`. `isOpenEmbedding_piToOnce`,
  `piConstX_piToOnce` and `piToGX_piToOnce` are proved under `0 < ℓ`, `M ≤ E[ℓ]` and `pm = false`. These hypotheses
  are discharged for `X̲_v` from `XKu_type` (`piToOnce_cond_Xv`). The statements are the right ones.
- **`localize`/`bcExt` identification: done.** `LocalBcExt.lean` proves the following without hypotheses:
  - `kIsoBc`, a genuine `KIso (hypCurveE (E.map (algebraMap K₀ K))) (hypCurveXK K E)`, built from
    `sectionsXEAlgEquiv`, elliptic-curves' `baseChangeAlgEquiv` and cj `bcExtSpecIso`;
  - `exists_piEquiv_of_kIso`: a K-isomorphism gives `Π_{U₁} ≃ₜ* Π_{U₂}`, `IsConjInduced`, lying over conjugation by
    some `c ∈ G_K`;
  - `exists_piEquiv_bc`.

  Combined with `piXArith`, `exists_openEmbedding_piv_bcExt` puts `Π_v` as an open subgroup of `Π_U` of
  `hypCurveXK (Kv D v) E_K`, with `Δ_v` the preimage of `ker pr`. The statement records only the Δ-compatibility,
  not the compatibility over `G_v`. That is enough for its stated purpose: it sets up step (b) on the same `Π_U`.
- `DeltaCharacteristicEt D v`: every topological automorphism of the profinite `π₁(X̲_v)` preserves
  `Δ = ker piConstX`. This is [AbsAnab] Lemma 1.3.8 for a p-adic hyperbolic orbicurve, so it is true. It is not
  vacuous, and it is strictly weaker than the goal because it is purely group-theoretic. At `v ∉ V^bad` it is
  *derived* from the existing debt `DeltaCharacteristic` (proved transport through `piData_of_not_mem`). At
  `V^bad`, `DeltaCharacteristic` concerns the tempered `Π_v`, so a separate profinite input is honest.
- `PivAutExtends D v`: every Δ-preserving automorphism of `π₁(X̲_v)` extends along `piToOnce` to a Δ-preserving
  automorphism of `π₁(E_v ∖ {O})`. It is group-theoretic, not stronger than the goal, and plausibly true. The core
  `C_v` of the elliptically admissible `X̲_v` and `Π_{C_v} ⊇ Π_{X̲_v}` can be reconstructed functorially from
  `Π_{X̲_v}` ([AbsTopII] Cor 3.3; used in IUT I §3). The step from `Π_{C_v}` down to `Π_{X_v}` is correct:
  `Δ_{X_v}` is the unique torsion-free index-2 subgroup of `Δ_{C_v} ≅ (ℤ/2 * ℤ/2 * ℤ/2)^∧`, and
  `Π_{X_v} = Π_{X̲_v}·Δ_{X_v}`.

  *Non-blocking remark:* the debt's explanation cites "rel-isom-DGC over K_v / `hemi_selfComm` with `hDGCp`". A
  relative (over-`G_K`) Grothendieck conjecture does not directly cover an `α` that acts non-trivially on `G_v`. The
  absolute reconstruction of the core ([AbsTopII] Cor 3.3 / [AbsTopI]) is the right reference. Whoever attacks this
  debt should start from the absolute statement.
- `LocalNFConj E`: every Δ-preserving automorphism of the Galois model of `E ∖ {O}` over `K_v` has the conjugation
  property on `\bar{ℚ} ⊆ k̄` (`NFConj`). As a `def` it is quantified over arbitrary `E` and would be false for `E`
  not defined over a number field. It is **only used at `E_v = (E_K)_{K_v}`**, which is defined over a number field
  (strictly Belyi type). There it is the field part of the local [AbsTopIII] Thm 1.9 (d)/(e) for `E_v ∖ {O}`, i.e.
  step (c) of the plan. It is not vacuous. It is the same kind of statement as `FieldLiftEtAlg`, but for
  `π₁(E_v ∖ {O})`, not for `π₁(X̲_v)`, so it does not imply the goal on its own. It does carry essentially the
  remaining mathematical content (step (c)), and the PR and Plan say so.
- `exists_qbar_compat_of_nfConj` is a faithful per-automorphism refactor of the old proof. The old
  `fieldLiftAlgOf_oncePunctured_of_nfConj` is kept with an unchanged statement.

## 3. Build
- PR CI "Lean Action CI" run 50608370680 on head `4c46aae`: **success**, `lake build --wfail`.
  Log: `✔ Built Iut.Multiradial.PrimeStrip.LocalArithBridge`, `✔ ... Thm19.LocalBcExt`,
  `✔ ... PrimeStrip.LocalOpenBridge`, `Build completed successfully (12538 jobs)`. Nothing was built locally.

## 4. PR description
- The current description still says "Work in progress" and does not mention `LocalBcExt.lean` (the
  `localize`/`bcExt` identification). The facts it states are correct: no debt discharged, `piToOnce` proved,
  conditional on three inputs. The manager should replace it with the text below before merging. This is not a
  code change.
- Nit: the ROADMAP headline says "step (a) completed up to one named input", but the entry lists three inputs.
  `PivAutExtends` is the one belonging to step (a); `DeltaCharacteristicEt` and `LocalNFConj` are outside it, and the
  body explains this. It is acceptable as is.

## 5. Conventions and duplication
- Naming, docstrings and module docstrings match the repo style. `Iut.lean` imports were added.
- Nit (non-blocking): `specIsoOfRingEquiv` could be Mathlib's `Scheme.Spec.mapIso a.toCommRingCatIso.op`.
  No other duplicates were found. `piToOnce` is a thin wrapper of `Genuine.pi1MapC`, which is fine.

## Summary for the manager (usable as the final PR description)

> **Wave 5: `FieldLiftEtAlg`, step (a): from π₁(E_v ∖ {O}) to Π_v (open-subgroup bridge)**
>
> Continues step (a) of the `FieldLiftEtAlg` plan (`Plans/MR9Plan.md`, "Wave 3"/"Wave 5").
>
> **Proved (no new hypotheses):**
> - `Thm19/LocalBcExt.lean`: iut's `localize` is cj's `bcExt`. `kIsoBc : E_K ∖ {O} ≅ (E ∖ {O})_K` as K-isomorphic
>   hyperbolic curves (`K₀` a number field). `exists_piEquiv_of_kIso`: a K-isomorphism induces `Π_{U₁} ≃ₜ* Π_{U₂}`
>   lying over conjugation in `G_K`. Hence `exists_piEquiv_bc`.
> - `PrimeStrip/LocalOpenBridge.lean`: the open embedding `piToOnce : π₁(X̲_v) ↪ π₁(E_v ∖ {O})`
>   (`isOpenEmbedding_piToOnce`), compatible with `piConstX` and `piToGX`. Its hypotheses for `X̲_v` come from
>   `XKu_type` (`piToOnce_cond_Xv`). `exists_openEmbedding_piv_bcExt`: `Π_v` is an open subgroup of `Π_U` of
>   `hypCurveXK K_v E_K`, with `Δ_v` the preimage of `ker pr`. `deltaCharacteristicEt_of_deltaCharacteristic`
>   holds at `v ∉ V^bad`.
> - `LocalArithBridge.lean`: `exists_qbar_compat_of_nfConj` (the per-automorphism form; refactor).
>
> **Conditional:** `fieldLiftEtAlg_of_localNFConj`: `FieldLiftEtAlg D v` follows from three named inputs:
> - `DeltaCharacteristicEt` ([AbsAnab] Lemma 1.3.8 for the profinite `π₁(X̲_v)`; follows from `DeltaCharacteristic`
>   at `v ∉ V^bad`, see `fieldLiftEtAlg_of_localNFConj_good`);
> - `PivAutExtends` (Δ-preserving automorphisms of `π₁(X̲_v)` extend to `π₁(E_v ∖ {O})`: the K_v-core `C_v`,
>   [AbsTopII] Cor 3.3, [CanLift] Prop 2.7);
> - `LocalNFConj` (step (c): local [AbsTopIII] Thm 1.9 (e) for `E_v ∖ {O}`, `\bar{ℚ}`-form).
>
> **Debts (`scripts/debts.txt`):** new `DeltaCharacteristicEt`, `PivAutExtends`, `LocalNFConj`. `DeltaCharacteristic`
> count 27 → 35 (new consumer `fieldLiftEtAlg_of_localNFConj_good` plus docstrings). `FieldLiftEtAlg` count 5 → 9
> (conclusions and docstrings only). **No debt is discharged**: `FieldLiftEtAlg`, `FieldLift`, `PFixedLift` and
> `TauLift` remain. Step (b) (NF-points to NF-points, now on the same `Π_U` as `Π_v`) and step (c) are not attempted.
> `TempAutExtends` is still open at `V^bad`.

VERDICT: APPROVE 4c46aaefa422f1eb3f058ed9f9e7eaa4feefb315
