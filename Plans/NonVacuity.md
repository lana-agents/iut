# Non-vacuity of `thm311` (WP-NV)

Status: **first version** (study). Later commits of the branch `wp-nv` update §5 and §6.

`thm311 (h : Phase1Hyp D)` (PR #89, `Iut/Multiradial/Thm311.lean`) quantifies over
`D : InitialThetaData.{0}`. It says something only if (1) some `D` exists and (2) `Phase1Hyp D`
can hold for it. This document goes through every field of `InitialThetaData` and every conjunct
of `Phase1Hyp`, says what a concrete instance needs, and looks for fields that cannot be satisfied
as formalised.

References: IUT I, Definition 3.1 (`references/iut1.txt` l.3606–3790); IUT IV, proof of
Corollary 2.2 ((P1)–(P7)); [GenEll] Lemma 3.1, 3.5; [CanLift] Prop. 2.7.

## 1. Summary

* **`InitialThetaData` is not vacuous, and the library already contains almost all of a proof.**
  The existence part of the tripod ABC route (`Iut/Concrete/Existence.lean`,
  `Iut/Anabelian/Existence.lean`, `Iut/Tripod/*`) builds `EllipticCurveData.thetaData : InitialThetaData`
  from a Legendre curve `E_λ : y² = x(x−1)(x−λ)` over its tower field `F_λ`, a prime `ℓ ≥ 7` and
  five side conditions: (P2) `ℓ ∤ ord_w(q_w)` at every multiplicative place, (P5) a multiplicative
  place of residue characteristic `≠ 2, ℓ`, (P6) `SL₂(𝔽_ℓ) ⊆ im ρ`, and `j(E_λ) ∉ excJ`. All curve-level
  inputs (`tripodProviders`: stable reduction, rational `6`-torsion, `√−1`, `F/F_mod` Galois of
  degree prime to `ℓ`, torsion bases, Tate parameters) are closed terms. (P6) follows from (P2), (P5)
  and (P4) "no `ℓ`-cyclic subgroup" (`Tripod.sl2Image`), and (P4) holds for large `ℓ` by the
  proved cyclic-subgroup bound `Tripod.cyclicBoundOdd` ([GenEll] Lemma 3.5). What was never written
  down is the choice of one `λ` and one `ℓ` that meets these conditions. WP-NV does this
  (`Iut/NonVacuity/`, §5).
* **No field of `InitialThetaData` is contradictory.** This is a consequence of the construction
  above, not just a plausibility argument: once §5 compiles, `Nonempty InitialThetaData.{0}` is a
  theorem (with the standard three axioms only).
* **`Phase1Hyp D` is not known to be satisfiable.** Its four conjuncts are unproved inputs (§3).
  Three of them do not mention `D` at all (`hEl` mentions only `F_mod` and `F̄`), so non-vacuity of
  `thm311` is equivalent to: some constructed `D` satisfies `Phase1StripHyp D`, and the three global
  statements hold. §3 records, for each, what is known about its truth *as formalised*.

## 2. `InitialThetaData`, field by field

`InitialThetaData` (`Iut/Cor312/ThetaData/Basic.lean:81`) has the fields
`F, Fbar, E, VBad, global, prime, orb, localData`. The table lists every condition.
"Instance" says how the tripod construction (`EllipticCurveData.thetaData`,
`Iut/Concrete/Existence.lean`) meets it.

### 2.1 Global field and curve (IUT I Def. 3.1 (a), (b); `IsInitialThetaGlobalData`, `GlobalField.lean`)

| field | mathematics | Lean | instance / difficulty |
|---|---|---|---|
| `F`, `Fbar` | number field, algebraic closure | `NumberField F`, `IsAlgClosure F Fbar` | `F_λ` is an `IntermediateField ℚ Qbar` (`Tripod.curveOf`); easy |
| `E` | elliptic curve, `X_F = E ∖ {O}` | `WeierstrassCurve F`, `IsElliptic` | Legendre model `legendre λ`; easy |
| `sqrt_neg_one` | `√−1 ∈ F` | `IsSquare (-1 : F)` | `Tripod.sqrt_neg_one` (adjoined in `F_λ`); done |
| `stable_reduction` | stable reduction at all `v ∈ V(F)^non` | `∀ w, HasGoodReductionAt ∨ HasMultiplicativeReductionAt` (Mathlib minimal models, up to change of variables) | `Tripod.stable_reduction` (`StableOdd`, `StableTwo`, `TameTwo`); a big project, already done |
| `six_torsion_rational` | `E[6] ⊆ E(F)` | every `6`-torsion point of `E(F̄)` is in the image of `E(F)` | `Tripod.six_torsion_rational`; done (the `2`- and `3`-torsion coordinates are adjoined) |
| `bad_nonempty`, `bad_odd`, `bad_multiplicative` | `V_mod^bad ≠ ∅`, odd residue characteristic, multiplicative reduction above | as stated | `VBad := VBadOf ℓ` (places `≠ 2, ℓ` with multiplicative reduction above); nonemptiness is (P5) |
| `F_mod` (derived) | field of moduli of `X_F` | `ℚ⟮j⟯` | definition; for `X_F` once-punctured, the field of moduli is `ℚ(j)` |

### 2.2 Admissible prime (Def. 3.1 (b), (c); `AdmissiblePrimeData`, `AdmissiblePrime.lean`)

| field | mathematics | Lean | instance / difficulty |
|---|---|---|---|
| `ℓ`, `ℓ_prime`, `five_le` | prime `ℓ ≥ 5` | as stated | chosen `ℓ ≥ 7` (needed by `CurveArithmetic.galois_deg_prime`) |
| `torsionBasis` | `E(F̄)[ℓ] ≅ 𝔽_ℓ²` | `AddEquiv` | from division polynomials (`Iut/Torsion/`, `Tripod.TorsionBasis`); done |
| `rep`, `rep_spec`, `ker_isOpen` | mod-`ℓ` representation, continuous | matrix of the Galois action in the basis; open kernel | `EllipticCurveData.modEllRepData`; done |
| `sl_le_range` | `SL₂(𝔽_ℓ) ⊆ im ρ` | `∀ A : SL₂, A.toGL ∈ rep.range` | (P6). From (P2), (P4), (P5) by `sl_le_range_of` ([GenEll] Lemma 3.1 (iii)); (P4) for large `ℓ` from `cyclicBoundOdd`. The only non-trivial choice in §5 |
| `galois_deg_prime` | `F/F_mod` Galois of degree prime to `ℓ` | `IsGaloisOfDegreePrimeTo` | `CurveArithmetic.galois_deg_prime` (for all `ℓ ≥ 7`; `Tripod/Galois.lean`); done |
| `residueChar_coprime` | `ℓ` prime to the residue characteristics of `V_mod^bad` | as stated | by the definition of `VBadOf ℓ` |
| `q_order_coprime` | `ℓ ∤ ord(q_w)` at `V(F)^bad` | for every Tate parameter with `j`-invariant `j(E)` and every uniformizer | (P2). Cheap: take `ℓ` larger than all `ord_w(q_w)` (finitely many bad places, `badAll_finite`) |
| `K` (derived) | `F(E[ℓ])` | fixed field of `ker ρ` | definition |

### 2.3 Orbicurves (Def. 3.1 (d), (f) global part; `OrbicurveData`, `Orbicurve.lean`)

The orbicurves are the **model** orbicurves `Anabelian.Orbicurve` = `(E, ℓ, M, ±)`
(`Iut/Anabelian/Model.lean`), not stacks. Covers, cartesian squares, types and cusps are
combinatorial conditions on this data.

| field | mathematics | Lean | instance |
|---|---|---|---|
| `CKu`, `CKu_type` | `C̲_K` of type `(1, ℓ-tors)^±` | `ℓ` prime, level `ℓ`, `pm`, `M ≤ E(K)[ℓ]`, `#M = ℓ`, `#E(K)[ℓ] = ℓ²` | `(E_K, ℓ, ⟨e₁⟩, +)`; needs `E[ℓ] ⊆ E(K)` (true by definition of `K`) |
| `CKu_core` | `K`-core of `C̲_K` is `C_K` | `genuineHasCore` (genuine cores, [CanLift] §2) | from `j ∉ excJ` by `hasCoreUniversally_of_j` ([CanLift] Prop. 2.7, forward direction, proved in `orbicurve-cores`) |
| `XKu`, covers, `diagram_cartesian` | cartesian diagram of covers | `Orbicurve.Cover`, `IsCartesianSquare` (the `±`-quotient squares) | `rfl`-level |
| `QIso`, `q`, `q_ne_zero`, `epsilon`, `epsilon_spec` | cusp from a nonzero element of `Q` | `Q = E(K)[ℓ]/M ≃ ℤ/ℓ`, `q ≠ 0` | `q = e₂ mod M` |

Built by `AdmissiblePrimeData.orbicurveData hj` (`Iut/Anabelian/Existence.lean:384`). The only
input beyond `prime` is `hj : j(E) ∉ excJ`. In IUT I the core condition (d) already implies this;
the formalisation takes it as an argument. For `λ ∈ ℚ` it is a computation in `ℚ`.

### 2.4 Local data (Def. 3.1 (e), (f); `LocalThetaData`, `LocalConditions.lean`)

| field | mathematics | instance |
|---|---|---|
| `sect` | section `V ⊆ V(K)` of `V(K) ↠ V_mod` | `AdmissiblePrimeData.sect` (Galois action on places, `PlacesOver.lean`) |
| `local_diagram_cartesian` | local cartesian diagrams | `rfl`-level |
| `tateX`, `tateC` | Tate uniformisations at `V^bad` | `TateFamily` from Tate's theorem (`tateFamilyOfTorsion`) |
| `bad_type` | `C_v` of type `(1, ℤ/ℓ)^±` | `localType`: graph line `= M` at the chosen place (uses `SL₂ ⊆ im ρ`, IUT IV proof of Cor. 2.2) |
| `bad_theta_model` | theta-root model | `localThetaRoot` |
| `epsilon_graph` | `ε_v` = canonical generator `±1` | proved in `localThetaData` |

Built by `AdmissiblePrimeData.localThetaData` (`Iut/Anabelian/Existence.lean:606`).

### 2.5 Assessment

* Easy: the number field / curve layer, `hj`, (P2), (P5) for a chosen rational `λ`.
* Big projects, **already done in the library**: stable reduction of `E_λ/F_λ`, the torsion bases,
  the Galois degree of `F_λ/ℚ(j)`, Tate's theorem, [GenEll] Lemma 3.1 (iii) and 3.5, the anabelian
  construction of (d)–(f).
* Contradictory fields: **none** (§5 gives an instance). Points that look dangerous but are not:
  * `q_order_coprime` quantifies over *every* Tate parameter with the right `j`-invariant and every
    uniformizer; by uniqueness of `q_w` (`eq_tateParameterAt`) and independence of the uniformizer
    (`orderNat_eq_qOrderAt`) this is the single condition `ℓ ∤ ord_w(q_w)`.
  * `stable_reduction` uses Mathlib's minimal models, but up to a global change of variables, so
    non-integral models are allowed; it is proved for `E_λ`.
  * `CKu_type` asks `#E(K)[ℓ] = ℓ²` for the *`K`-rational* torsion: true since `K` is the fixed
    field of `ker ρ` (`AdmissiblePrimeData.card_TK`).
  * `CKu_core` uses genuine cores; the forward direction of [CanLift] Prop. 2.7 is a theorem, so it
    holds whenever `j ∉ excJ`.

## 3. `Phase1Hyp`, conjunct by conjunct

`Phase1Hyp D := Phase1StripHyp D ∧ IsVeryElastic (GalG (Fmod D) D.Fbar) ∧ (∀ k, RelIsomDGC.Exists k)
∧ CanLift27ArithNonCM.{0}` (PR #89).

*(This section is being filled in; see the final commit for the audit results.)*

## 4. What remains for non-vacuity of `thm311`

`thm311` is non-vacuous iff `∃ D, Phase1Hyp D`. After §5, the remaining gap is exactly the four
conjuncts of `Phase1Hyp` for the constructed `D` (or any `D`).

## 5. Lean (`Iut/NonVacuity/`)

Plan: `Iut/NonVacuity/ThetaData.lean` with `Iut.NonVacuity.nonempty_initialThetaData :
Nonempty InitialThetaData.{0}`, from `λ = 3` (`j = 2⁸·7³/3² = 21952/9`, multiplicative at `3`):

1. `x : Pt` with `x.1 = 3`;
2. (P5): a place of `F_λ` over `3` with multiplicative reduction;
3. (P2): `ℓ` larger than all `ord_w(q_w)`;
4. (P4) for large `ℓ` from `cyclicBoundOdd` (needs `h(λ) − h₂(λ) > 0`, from the place over `3`);
5. (P6) from `sl2Image`; `hj` by computation in `ℚ`;
6. `D := (tripodProviders.curve x).thetaData …`.

## 6. Status

First push: this document only.
