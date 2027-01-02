# Non-vacuity of `thm311` (WP-NV)

Status: **done** for this WP (2026-12-26, PR #96). `Nonempty InitialThetaData.{0}` is proved
(`Iut/NonVacuity/ThetaData.lean`). `Phase1Hyp` is audited (§3) but not proved.
**Update (WP-NV, 2027-01-01, PR #171):** `∃ D, Phase1Hyp D` is proved **conditionally on twelve
`D`-independent statements**, none proved (`Iut/NonVacuity/Phase1Hyp.lean`, §7). In fact `Phase1Hyp D`
follows for every `D`.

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
  four side conditions: (P2) `ℓ ∤ ord_w(q_w)` at every multiplicative place, (P5) a multiplicative
  place of residue characteristic `≠ 2, ℓ`, (P6) `SL₂(𝔽_ℓ) ⊆ im ρ`, and `j(E_λ) ∉ excJ`. All curve-level
  inputs (`tripodProviders`: stable reduction, rational `6`-torsion, `√−1`, `F/F_mod` Galois of
  degree prime to `ℓ`, torsion bases, Tate parameters) are closed terms. (P6) follows from (P2), (P5)
  and (P4) "no `ℓ`-cyclic subgroup" (`Tripod.sl2Image`), and (P4) holds for large `ℓ` by the
  proved cyclic-subgroup bound `Tripod.cyclicBoundOdd` ([GenEll] Lemma 3.5). What was never written
  down is the choice of one `λ` and one `ℓ` that meets these conditions. WP-NV does this
  (`Iut/NonVacuity/ThetaData.lean`, §5): `λ = 3` and a large prime `ℓ`.
* **Scope.** Definition 3.1 (a)–(c) are literal in the formalisation. (d)–(f) are in the
  *record model*: a genuine `K`-core and record-model type and theta-root conditions (debt
  `IsThetaRootModel`, MR13/MR14; its tempered form `ThetaRootTempV` is proved (WP-TRF),
  WP-ITR). So this shows non-vacuity of the formal structure
  `InitialThetaData` as formalised, not of a stack/tempered formalisation of Definition 3.1.
* **No field of `InitialThetaData` is contradictory.** This is proved, not just argued:
  `Iut.NonVacuity.nonempty_initialThetaData : Nonempty InitialThetaData.{0}`, with only the
  standard three axioms (`propext`, `Classical.choice`, `Quot.sound`).
* **Update (WP-GFSOI, PR #139):** the conjunct `PivGalSurj` of `Phase1StripHyp` is replaced by `PivModelFibreTrans`
  (a statement about models and special fibres only, expected true, not proved, not a
  verbatim published statement, possibly false as formalised: the paper argument is not checked against tfg's models), from which `PivGalSurj` is proved
  (`pivGalSurj_of_pivModelFibreTrans`). So the non-vacuity of `thm311` now depends on `ModelFibreTransOI` instead of
  `GalFibreSurjOI`; no refutation of either is known.
* **Update (WP-MFT, PR #142):** `PivModelFibreTrans D v` is **proved** from two named classical statements for
  schemes, `SteinGaloisFibreTrans` (Stein factorisation + Zariski's connectedness theorem + transitivity on primes over
  invariants, for proper maps onto normal schemes) and `SemistableNormal` (semistable models are normal), both not
  verbatim published (`pivModelFibreTrans_of_classical`); they replace it as conjuncts of `Phase1StripHyp`. So the
  non-vacuity of `thm311` now depends on these two statements (expected true; see `Plans/MR30Phase1.md` §3.2 row WP-MFT)
  instead of `ModelFibreTransOI`.
* **Update (WP-SSN):** `SemistableNormal` is **proved** (`semistableNormal`, `PrimeStrip/SemistableNormalProof.lean`,
  standard axioms) and is no longer a conjunct of `Phase1StripHyp`; of the two WP-MFT statements only
  `SteinGaloisFibreTrans` remains (`pivModelFibreTrans_of_stein`; `Plans/MR30Phase1.md` §3.2 row WP-SSN).
* **Update (WP-SGF, PR #148):** `SteinGaloisFibreTrans` is **proved** from the named **published** statement
  `SteinFactorisationAffine` ([Stacks, Tag 03H0], the Stein factorisation over an affine noetherian base;
  `steinGaloisFibreTrans_of_stein`), which replaces it in `Phase1StripHyp`. So at `V^bad` the non-vacuity of `thm311`
  depends, besides the four WP-PLC statements, only on this published theorem (no longer on a statement that was
  "possibly false as formalised"); `Plans/MR30Phase1.md` §3.2 row WP-SGF.
* **Update (WP-GALOI, PR #130): `Phase1Hyp D` is no longer known to be false.** `PivGalSurj` is now
  stated for tfg's open-immersion class `galOI` (`GalFibreSurjOI`, not proved, no refutation known), and
  WP-GFS2's counterexample is not in `galOI` (`not_galOI_coverTateObj`, proved). The refutation below
  applies only to the former form `PivGalSurjO` (`not_pivGalSurjO`); `not_phase1StripHyp` was removed.
  The rest of this bullet describes the state before WP-GALOI.
* **(Before WP-GALOI.) `Phase1Hyp D` was false for every `D` as formalised, modulo `TateLevelGalV` and
  `FourGonCoverV` (both expected true, not proved).** Its four conjuncts are unproved inputs (§3), and the
  `PivGalSurj` clause of `Phase1StripHyp D` was refuted (§3.4, WP-GFS2). Two of them do not mention
  `D` at all (`hDGC`, `CanLift27ArithNonCM`), and `hEl` mentions only `F_mod` and `F̄`. So
  `thm311` would be non-vacuous iff some `D` satisfies `Phase1StripHyp D` and `hEl`, and the two
  global statements hold. For each conjunct the definitions were traced down to the packages. One
  formal pathology was found: `PivGalSurj` is refuted for `DGv D v` (`not_pivGalSurj`), so
  `Phase1StripHyp D` is false for every `D` (`V^bad ≠ ∅` by `bad_nonempty`) unless one of the two
  inputs fails, and `thm311` is vacuous as currently formalised (§3.4). The other conjuncts are
  each a published theorem, or a form of one, when read as intended (§3).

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
| `bad_type` | `C_v` of type `(1, ℤ/ℓ)^±` | `localType`: graph line `= M` at the chosen place (uses `SL₂ ⊆ im ρ`, IUT IV proof of Cor. 2.2); record-model condition, not the stack/tempered one (MR13/MR14) |
| `bad_theta_model` | theta-root model | `localThetaRoot`; record-model `IsThetaRootModel` (debt, MR13/MR14), not the stack/tempered one (tempered first clause: `ThetaRootTempV`, proved, WP-TRF) |
| `epsilon_graph` | `ε_v` = canonical generator `±1` | proved in `localThetaData` |

Built by `AdmissiblePrimeData.localThetaData` (`Iut/Anabelian/Existence.lean:606`).

### 2.5 Assessment

* Easy: the number field / curve layer, `hj`, (P2), (P5) for a chosen rational `λ`.
* Big projects, **already done in the library**: stable reduction of `E_λ/F_λ`, the torsion bases,
  the Galois degree of `F_λ/ℚ(j)`, Tate's theorem, [GenEll] Lemma 3.1 (iii) and 3.5, the existence
  construction of (d)–(f) in the record model (not a stack/tempered construction).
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

Verdicts: "likely true" means the definitions were traced and match the published statement. No
proof of the conjunct and no proof of its negation is known. (Before WP-GALOI, PR #130, the exception
was `PivGalSurj` (§3.4), whose former `galO` form, now `PivGalSurjO`, is refuted modulo
`TateLevelGalV`, `FourGonCoverV`.)

### 3.1 `Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar)` (`hEl`): likely true

* Definitions (`Iut/HodgeTheater/VeryElastic.lean:50–64`): `IsTopFG N` is
  `∃ s, s.Finite ∧ (closure s).topologicalClosure = N`. `IsElastic G` says that every closed,
  topologically finitely generated `N` that is normal in an open `H` is `⊥` or of finite index.
  `IsVeryElastic` is elastic and not topologically finitely generated. This is [AbsTopI]
  Def. 1.1 (ii) (`references/abstop1.txt` l.476–479): "We shall say that G is elastic if it holds
  that every topologically finitely generated closed normal subgroup N ⊆ H of an open subgroup
  H ⊆ G of G is either trivial or of finite index in G. If G is elastic, but not topologically
  finitely generated, then we shall say that G is very elastic."
* `GalG F E := E ≃ₐ[F] E` (`Iut/Frobenioid/GlobalGalois.lean:386`) carries Mathlib's Krull
  topology. No other instance is declared on it, so the topology is not discrete or indiscrete by
  accident.
* Published: [AbsTopI] Thm. 1.7 (iii) (l.714): "If k is an NF, then Gk is very elastic and slim."
  For the `D` of §5, `F_mod = ℚ(21952/9) = ℚ`, so the conjunct says that `G_ℚ` is very elastic.
* Lean status: big project (needs the Neukirch–Uchida-type input of [AbsTopI] §1). Not attempted.

### 3.2 `∀ k [NumberField k], RelIsomDGC.Exists k` (`hDGC`): likely true

* Definitions (`.lake/packages/belyi/Belyi/Anabelian/LocAn.lean:190–320`):
  * curves: hyperbolic curves `U ⊆ X̄`, with `X̄` smooth, proper and geometrically integral,
    `U` the complement of a finite set, and `2 < 2g + r` where `r` counts cusps with degree;
  * `π₁ᵉᵗ`: `Aut` of a fibre functor, with the Galois-category topology (profinite);
  * isomorphisms: continuous isomorphisms over `G_k` (`IsOverGk`), up to `Δ`-conjugation through
    paths. These are the outer `G_k`-isomorphisms of [LocAn] Thm. A;
  * the conclusion asks for a `k`-isomorphism of curves, which is the correct direction.
* Published: the existence half of [LocAn] Thm. A (number fields are sub-`p`-adic). No pathology
  found: discontinuous isomorphisms are excluded, the compatibility with `G_k` is imposed, and the
  `π₁` model is not degenerate.
* Lean status: very big project (Mochizuki's `p`-adic Hodge-theoretic proof).

### 3.3 `AffOrbicurve.CanLift27ArithNonCM.{0}`: likely true

* Statement (`.lake/packages/pi1/Pi1/Orbicurve/EllipticArith.lean:57`): for every field `k` of
  characteristic `0` and every elliptic `E/k` with `j(E) ∈ {2¹⁴·31³/5³, 2²·73³/3⁴}`, `E ∖ {O}`
  has no `k`-core in the model `AffOrbicurve` (coarse Dedekind ring plus stabiliser orders; `Hom`
  = injective integral maps with `e(w|v)·m_Y(w) = m_C(v)`; `IsCoreOf` = terminal in
  `\overline{Loc}_k(X)`; `Pi1/Orbicurve/Core.lean`).
* No formal pathology found. In characteristic `0`, `Hom` matches finite étale morphisms of root
  stacks. The forward direction (non-exceptional `j` ⇒ core) is *proved* in the same model
  (`Iut.Anabelian.canLift27`, via `orbicurve-cores` and a Lefschetz transfer). So the model does
  produce cores, and there is no trivial core that would refute the converse.
* Published: [CanLift] Prop. 2.7 (`references/canlift.txt` l.572–577): "Let k be an algebraically
  closed field of characteristic 0; let X be a punctured hemi-elliptic orbicurve over k. Then if X
  is non-k-arithmetic, then X is a k-core. In particular, if X admits nontrivial automorphisms
  (over k), then X is k-arithmetic. Finally, there exist precisely 4 isomorphism classes of
  k-arithmetic X, which are described explicitly in [Take2], Theorem 4.1, (i)." Non-closed `k`:
  [CanLift] Prop. 2.3 (i) (l.312–318): "X is a k-core (respectively, k-arithmetic) if and only if
  X_{k^sep} = X ×_k k^sep is a k^sep-core (respectively, k^sep-arithmetic)."
* The `j`-values: recomputed from the Weierstrass models quoted in the `pi1` docstrings
  (`y² = x³ − 44x² − 16x`: `c₄ = 2¹⁰·31`, `Δ = 2¹⁶·5³`; `y² = x³ − 4x² − 384x − 2304`:
  `c₄ = 2⁸·73`, `Δ = 2²²·3⁴`). The matching of Takeuchi's four arithmetic groups of signature
  `(1; ∞)` with these models (Sijsling) was **not** checked against the table itself:
  **(verify)**. This is the only residual risk. Since `Phase1Hyp` uses this conjunct only to
  derive `j ∉ excJ`, it is not needed for the `D` of §5 (`j_C₃_notMem_excJ` is proved directly).
  A `Phase1Hyp'` with this conjunct replaced by `D.E.j ∉ excJ` would be strictly weaker.

### 3.4 `Phase1StripHyp D`: was false as formalised (modulo `TateLevelGalV`, `FourGonCoverV`); repaired by WP-GALOI

**WP-GALOI (PR #130).** `PivGalSurj` is now `GalFibreSurjOI` for tfg's open-immersion class `galOI`
(`PrimeStrip/GalOI.lean`); WP-GFS2's counterexample is not in `galOI` (`not_galOI_coverTateObj`,
`PrimeStrip/GalOICounter.lean`, proved). So `Phase1StripHyp D` is **not known to be false** any more;
`GalFibreSurjOI` is not proved (expected true, [André] Ch. III). The text below describes the state
before WP-GALOI (the refuted statement is now `PivGalSurjO`, `not_pivGalSurjO`).

`Phase1StripHyp D` (`Iut/Multiradial/Input.lean:101`) is
`(∀ v, DeltaCharacteristic D v) ∧ ∀ v ∈ V^bad, (PivEtaleCountable D v ∧ PivRegularModel D v ∧
PivResolveIndet D v ∧ PivModelsCountable D v) ∧ PivGalSurj D v` (since WP-PLC, PR #129; before:
`PivLevelCofinal D v ∧ PivGalSurj D v`, and `PivLevelCofinal` is now proved from the four). *(Current form, WP-PMC: `PivEtaleCountable D v` is replaced by `PivAbsGaloisTFG D v` and
`SmoothCurvePi1TFG.{0}`, and the last conjunct is `SteinFactorisationAffine.{0}` (WP-SGF); WP-PMC2:
`PivModelsCountable D v` is removed and `BlowUp.ElimIndetBlowUp.{0}` ([Stacks, Tag 0C5H]),
`BlowUp.PointBlowUpModel.{0}` are added; `Input.lean`.)*
`Π_v` (`Iut/Multiradial/PrimeStrip/Local.lean:248`) is the tempered `π₁` of `X̲_v` at `V^bad`
and the genuine étale `π₁` otherwise, with `Π_v → G_v` restriction to the constants.

* `DeltaCharacteristic` (`PrimeStrip/MonoAn.lean:317`): every topological automorphism of `Π_v`
  preserves `Δ_v = ker(Π_v → G_v)`.
  * The genuine `π₁` is `Hgp ⧸ ⟨⟨inertia⟩⟩` (`Iut/Anabelian/Genuine/Pi1.lean:177, 261`;
    `pi1/Pi1/Orbicurve/GaloisPi1.lean:96–147`). The inertia groups are those of the valuation
    rings centred on the affine curve, so the cusps are correctly left out. `Δ_v` is the geometric
    `π₁`, a proper nontrivial subgroup. There is no product decomposition and no discreteness that
    would give an automorphism moving it.
  * Published: [AbsAnab] Lemma 1.3.8 (`p`-adic, hyperbolic orbicurves). At `V^bad` it also needs
    the extension of automorphisms of the tempered group to the profinite completion.
  * Partly reduced in the library: `deltaCharacteristic_of_deltaCharacteristicEt`
    (`PrimeStrip/Phase1Switch.lean:150`), `deltaCharacteristicEt_of_homRank`
    (`PrimeStrip/DeltaCharEt.lean:325`; the remaining inputs are the local class field theory
    ranks `GkHomRankAt`, `DeltaHomRankEt`).
* `PivLevelCofinal` (`PrimeStrip/PivLevelCofinal.lean`): cofinal levels with models (trivial `H`)
  of the Galois presentation of `X̲_v`. **No published source in this form**; expected true, not
  shown false (WP-CTBL, PR #118). Sketch: there are countably many connected Galois finite étale
  covers (finitely many of each degree, by topological finite generation); models are taken up to
  domination via regular proper models plus finite sequences of blow-ups at closed points
  (countably many, as the residue field is finite), and indeterminacy is resolved by such
  blow-ups (Liu, Algebraic Geometry and Arithmetic Curves §9.2). Since WP-PLC (PR #129) it is
  **proved** from four named statements following this sketch (`PivEtaleCountable`,
  `PivRegularModel`, `PivResolveIndet`, `PivModelsCountable`; `PrimeStrip/PivLevelCofinalModels.lean`),
  which replace it in `Phase1StripHyp`. Since WP-PMC2 `PivModelsCountable` (not published in this
  form) is no longer used: the countable dominating family of good models is built from the tree of
  point blow-ups of one good model, with [Stacks, Tag 0C5H] (`ElimIndetBlowUp`) and
  `PointBlowUpModel` as named inputs (`exists_countable_dominating`).
  * `PivCountable` (`PrimeStrip/PivTemp.lean:176`) is now **proved** from it
    (`pivCountable_of_levelCofinal`, via `Phase1StripHyp.pivCountable`); it is no longer a
    conjunct. It is cofinality, not countability of all subgroups.
* `PivGalSurj` (`PrimeStrip/BasePoint.lean:186`): morphisms between Galois objects are surjective
  on fibres, at every valuation ring `V` over `O`.
  * Empty fibres cannot refute it: `nonempty_fibre_galClassO` (`BasePoint.lean`) proves the fibres
    nonempty at every `V`.
  * The delicate case is a covering map of special-fibre graphs whose image has infinite index
    (a tree mapping to a graph with a loop, with the universal cover upstairs). For genuine
    `galO` objects (universal topological coverings of `B^an`) it is excluded by the geometry:
    the image is open and closed.
  * This is the most fragile clause. The form "at every `V`" is not verbatim in the literature
    (already flagged in `Plans/MR30Phase1.md` §3.1 row 7).
  * **WP-GFS2 (PR #128): refuted as formalised, modulo `TateLevelGalV`, `FourGonCoverV`.** The bullet above assumed that every `galO`
    object is a universal topological covering over `B^an`. tfg's `galClassO` does not force this:
    it only asks the model map `j : Spec B → 𝒯` to be scheme-theoretically dominant, not
    birational. Obstruction (scheme case `A = 1`):
    * Setting: `E = 𝔾_m/q^ℤ`, `R = 𝒪(E ∖ 0)`, `B = R`.
    * `H`: `j_H = [2] ∘ (U ⊆ E)` into the `m/2`-gon model. It presents the pullback of the
      universal graph covering of `E` along `[2]`, which has **two** components. tfg's (gal)
      still holds for it.
    * `G`: the `m`-gon model with `j_G` the inclusion.
    * The morphism `G ⟶ H` induced by `[2]` has image of **finite** index 2 in `Φ H ≅ ℤ`.

    This is now **formalised for `DGv D v`**: `not_galFibreSurj_of_cover`, `not_pivGalSurj`,
    `not_phase1StripHyp` (standard axioms only). Hence `Phase1StripHyp D` is false for every `D` with
    `V^bad ≠ ∅`, unless `TateLevelGalV` or `FourGonCoverV` fails (both expected true, not proved).
    So `thm311` is vacuous as currently formalised. This is a defect of the formalised class `galO`,
    not of IUT. Repair: restrict `galO` to open-immersion `j`; this first needs tfg's W10 strengthened
    to output `IsOpenImmersion j₁`. The repair is a prerequisite for any non-vacuity claim.
    **Done in WP-GALOI (PR #130)** with tfg PR #4 (`galClassOI`, `StrongComponentASOI`): `PivGalSurj` is
    now `GalFibreSurjOI` (open-immersion class `galOI`), whose truth is open (expected true, not proved);
    the counterexample `H` is not in `galOI` (`not_galOI_coverTateObj`). The refutation is kept for the
    former form `PivGalSurjO` (`not_pivGalSurjO`); `not_phase1StripHyp` was removed.
    `PrimeStrip/GalFibreSurjEquiv.lean` proves that
    `GalFibreSurj` is equivalent to lifting of automorphisms, and (given `hctbl`) to transitivity of
    `temperedPi1` on the fibres of all of `galO`.

### 3.5 Unsatisfiability: conclusion

(Before WP-GALOI.) No field of `InitialThetaData` is unsatisfiable (a theorem, §5). `Phase1Hyp` is unsatisfiable as
formalised, modulo `TateLevelGalV`, `FourGonCoverV`: the `PivGalSurj` clause is refuted. For the
other conjuncts nothing was found, by tracing the definitions, with the residual risk named above
(the Takeuchi/Sijsling matching in 3.3). In detail (WP-GFS2, PR #128): `PivGalSurj` is refuted,
modulo `TateLevelGalV`, `FourGonCoverV`, for
`DGv D v` (§3.4): `Phase1StripHyp D` is false for every `D` with `V^bad ≠ ∅` unless `TateLevelGalV` or
`FourGonCoverV` fails (both expected true, not proved). So `thm311` is vacuous as currently formalised. (before WP-GALOI).

Current status: since WP-GALOI `PivGalSurj` is `GalFibreSurjOI` (galOI repair), whose galO form alone is refuted; non-vacuity of `thm311` now depends on `GalFibreSurjOI` (not proved, no refutation known) and the other open debts.

## 4. What remains for non-vacuity of `thm311`

`thm311` is non-vacuous iff `∃ D, Phase1Hyp D`. With §5 the remaining gap is exactly:

1. `hDGC` and `CanLift27ArithNonCM` (global, independent of `D`): published theorems, very big
   Lean projects;
2. `hEl` for `F_mod` (for the `D` of §5: `G_ℚ` very elastic): published, big project;
3. `Phase1StripHyp D` for one `D` (e.g. the `D` of §5): `DeltaCharacteristic` (reduced to two
   local class field theory statements), the four WP-PLC statements, `PivGalSurj` at the places of `V^bad`
   (for the `D` of §5, the places of `F_mod = ℚ` where `E₃` is multiplicative, of residue
   characteristic `≠ 2, ℓ`). Its former `galO` form (`PivGalSurjO`) is **false as formalised** (§3.4,
   WP-GFS2) unless `TateLevelGalV` or `FourGonCoverV` fails; WP-GALOI (PR #130) restated `PivGalSurj` for
   the open-immersion class `galOI` (`GalFibreSurjOI`, open: not proved, not refuted).

Easiest next steps: `PivLevelCofinal` and `PivGalSurj` are statements about one explicit tempered
`π₁` over a `p`-adic field; `GkHomRankAt` is local class field theory, partly in
`local-class-field-theory`.

## 5. Lean (`Iut/NonVacuity/ThetaData.lean`) — done

* `not_isUnit_natCast`, `exists_finitePlace_residueChar_eq`: every number field has a place of
  residue characteristic `p`.
* `pt3`, `C₃`: `λ = 3`, `E₃ : y² = x(x − 1)(x − 3)` over `F₃` (from `tripodProviders`).
* `mem_badAll_of_residueChar_eq_three`: `E₃` is multiplicative at every place over `3` (from
  `Tripod.Cyclic.apply_genC_eq_one`: at odd good places `λ` is a unit).
* `j_C₃`, `j_C₃_notMem_excJ`: `j(E₃) = 21952/9 ∉ excJ`.
* `heightOdd_pos`: `log q_∀(E₃) − log q₂(E₃) > 0`.
* `exists_compactlyBounded`: every tripod point lies in a compactly bounded set (support `{2}`).
* `eventually_lt`: `2 log n + T < (n − 2)δ/24` for large `n`.
* `exists_initialThetaData : ∃ D : InitialThetaData.{0}, 7 ≤ D.ℓ ∧ D.E.j = 21952/9`, and
  `nonempty_initialThetaData`. `ℓ` is any prime `≥ 7` with `ℓ > ∑_w ord_w(q_w)` and
  `(ℓ − 2)/24 · (log q_∀ − log q₂) > 2 log ℓ + T_K`. (P4) follows from `cyclicBoundOdd`, (P6) from
  `sl2Image`.

The construction does not give an explicit `ℓ`: the bound `T_K` of `cyclicBoundOdd`
(`cyclicConst K`) involves the constant `torsionConst`. It is not needed for non-vacuity.

## 6. Status

* Done: `Nonempty InitialThetaData.{0}` (`Iut/NonVacuity/ThetaData.lean`; axioms `propext`,
  `Classical.choice`, `Quot.sound`; no new debt, no `debts.txt` line).
* Done: the audit of every field of `InitialThetaData` (§2) and every conjunct of `Phase1Hyp`
  (§3). The former form of `PivGalSurj` (`PivGalSurjO`, class `galO`) is refuted as formalised,
  modulo `TateLevelGalV`, `FourGonCoverV` (§3.4); the current `PivGalSurj` (class `galOI`, WP-GALOI)
  is not known to be false. Nothing else was found to be unsatisfiable.
* Done (WP-GALOI, PR #130): the `galO` repair (§3.4). Not done: any conjunct of `Phase1Hyp`.
  `thm311` is not known to be vacuous through this route any more (it was, through `PivGalSurjO`, before
  WP-GALOI). The docstrings of `Thm311.lean` and
  `Plans/Phase1Status.md` (PR #89) still say "the library does not construct any
  `InitialThetaData`". They are not edited here (other packages' files). After both PRs merge,
  they should point to `Iut.NonVacuity.nonempty_initialThetaData`.

## 7. `∃ D, Phase1Hyp D` modulo `D`-independent statements (WP-NV, PR #171)

`Iut/NonVacuity/Phase1Hyp.lean`:
`phase1Hyp_of_published : (twelve hypotheses) → ∀ D, Phase1Hyp D` and
`exists_phase1Hyp : (twelve hypotheses) → ∃ D, Phase1Hyp D`. The `D` comes from
`exists_initialThetaData` (§5). No hypothesis mentions `D`.

### 7.1 Which conjuncts depend on `D`, and how

The table shows the current form of `Phase1Hyp D` (`Thm311.lean`, `Input.lean`).

| conjunct | depends on `D` through | replaced by (`D`-independent) | how obtained | status of the replacement |
|---|---|---|---|---|
| `hDGC` | nothing | itself | — | published ([LocAn] Thm A) |
| `CanLift27ArithNonCMAlgClosed` | nothing | itself | — | published; `j`-identification **(verify)** |
| `SmoothCurvePi1TFG.{0}`, `SteinFactorisationAffine.{0}`, `ElimIndetBlowUp.{0}` (at `V^bad`) | nothing | themselves | — | as in debts.txt (the first is not verbatim) |
| `PointBlowUpModel.{0}` (at `V^bad`) | nothing | `PointBlowUpHProj.{0}` (WP-RMV: the same statement for H-projective `O`-schemes, no `ModelCode`) | `pointBlowUpModel_of_hProj` (**proved equivalent**, both directions, §7.3) | published, assembled from five verbatim Stacks statements, **not verbatim** (§7.3) |
| `hEl : IsVeryElastic (GalG (Fmod D) D.Fbar)` | the number field `F_mod` and `F̄` | `NFGaloisVeryElastic` (all number fields `k`, all algebraic closures) | instantiation, by definition (`isVeryElastic_Fmod`) | published, [AbsTopI] Thm 1.7 (iii) |
| `PivAbsGaloisTFG D v` (`v ∈ V^bad`) | the field `K_v = completionAt K (sectFin v)` | `CompletionAbsGaloisTFG` (all completions of number fields at finite places) | instantiation, by definition | published (Jannsen–Wingberg 1982, Diekert 1984) |
| `PivRegularModel D v`, `PivResolveIndet D v` (`v ∈ V^bad`) | `K_v` and `X̲_v = (E_v, ℓ, M, false)` | `ModelRegularModel`, `ModelResolveIndet` (all model curves `X` over all such `K_w` with `0 < ℓ`, `M ⊆ E[ℓ]`, `± = false`; since WP-RMV stated for H-projective `O`-schemes, no `ModelCode`) | instantiation with the proved `piToOnce_cond_Xv`, then the proved equivalences `regularModelExists_iff`, `resolveIndeterminacy_iff` (WP-RMV) | as before: assembled, **not verbatim**; now for a larger class of `X` (including good reduction); sources and the dimension clause in §7.3 |
| `DeltaCharacteristic D v` (all `v ∈ V^non`) | `Π_v → G_v` (tempered at `V^bad`) | `ModelAbsAnab138` (Lemma 1.3.8 for the profinite `π₁` of all such `X`) and `ModelTempAutExtends` (since WP-NVW replaced in `exists_phase1Hyp'` by `ModelTempProfCompletion`, from which WP-TAE derives it; `TempAutExtends` for all such `X` with split multiplicative reduction, i.e. `Nonempty (TateStructure X.E)`, which `X̲_v` satisfies by `D.localData.tateX`; used at `V^bad` only) | instantiation plus the existing `deltaCharacteristic_of_deltaCharacteristicEt` (MR13/MR2) | the first is published ([AbsAnab] Lemma 1.3.8) modulo the `π₁` identification. The second (`ModelTempProfCompletion`, [AbsTopI] §4; WP-NVW) is a verbatim published statement for André's `π₁^{tp}`, believed true; as formalised it is false iff tfg's `tempToEtale` is not the profinite-completion map (the model caveat; since it implies `ModelTempAutExtends`, it is not less likely to be false as formalised): tfg's tempered `π₁` is identified with André's (`Orbicurve.temperedEquivAndre`, `Anabelian/TemperedAndre.lean`), but it is not formalised that `tempToEtale` is the profinite-completion map, i.e. that `genuinePi1` is the profinite completion of the tempered group compatibly with `tempToEtale` |

What the proof uses about `D`: only `piToOnce_cond_Xv` (proved, IUT I Def. 3.1 (d)) and the unfoldings
`K_v = completionAt D.Kt (D.V.sectFin v)` and `DGv D v = galoisData (Xv D v).E …`. No `D`-dependent conjunct
is proved for the concrete `D` of §5 by an argument specific to it. Each one is an instance of a statement
about all `D` (indeed all local data), so nothing here depends on the choice `λ = 3`.

### 7.2 Remaining vacuity risk

`thm311` is non-vacuous if the twelve statements hold. None is proved. Those not published verbatim, or carrying
a (verify), are the risk:
* `ModelTempAutExtends` (possibly false as formalised only via the model caveat; since WP-NVW the input
  of `exists_phase1Hyp'` is `ModelTempProfCompletion`, published, [AbsTopI] §4, which implies it, so
  it is not less likely to be false as formalised).
  Since WP-TAE (#172) it is proved from `ModelTempProfCompletion` ([AbsTopI] §4 for tfg's group), and since
  WP-TFI (#175) `ModelTempProfCompletion` is proved from `ModelAndreProfCompletion`
  (`NonVacuity/ModelAndreProfCompletion.lean`; `exists_phase1Hyp_andre` is `exists_phase1Hyp'` with this input). That is the same published statement for André's group
  `X.andrePi1` and André's natural map `X.andreToEtale`, and this map is **proved** to be restriction to finite
  étale coverings (the unique such map: `Orbicurve.isAndreComparison_andreToEtale`,
  `Orbicurve.eq_andreToEtale_of_isAndreComparison`). The compatibility of `temperedEquivAndre` with
  `tempToEtale`, which the caveat above says is missing, is therefore proved. What remains is the published
  statement itself, which is not proved: finite-degree tempered coverings are finite étale, an algebraisation
  theorem that tfg does not have. `ModelAndreProfCompletion ↔ ModelTempProfCompletion` is **proved**
  (`modelAndreProfCompletion_iff`, transport along the homeomorphic isomorphism `temperedEquivAndre`, since
  `andreToEtale := tempToEtale ∘ temperedEquivAndre⁻¹`), likewise `AndreFinIndexOpen ↔ TempFinIndexOpen`. The
  swap changes no logical strength; it only rephrases the input for André's group. Any reduction of the
  "false as formalised" risk comes from the proved compatibility and applies equally to `TempFinIndexOpen`
  and `ModelTempProfCompletion`. That `andreToEtale` is restriction to finite étale coverings holds by
  construction (tfg's `temperedToEtale` is `FibreAut.restrict` along `etaleToTemp`; `andreEquiv'` is
  restriction, `rfl`) plus naturality; the only non-definitional content is uniqueness
  (`eq_of_isAndreComparison`, via tfg's `andreInput`). The remaining model caveat is that tfg's `andreGroup` (semistable-model
  presentation) is André's group (cited in tfg's Blueprint, not formalised);
* `ModelRegularModel`, `ModelResolveIndet` (assembled; tfg's `ModelCode` is no longer involved (WP-RMV); what
  is not formalised is the identification of a good model with a regular proper model of the smooth
  compactification of `Spec B`, §7.3);
* `SmoothCurvePi1TFG`, `PointBlowUpHProj` (assembled; §7.3 for the latter);
* `CanLift27ArithNonCMAlgClosed` (the Takeuchi/Sijsling identification);
* `ModelAbsAnab138` (the identification of the genuine `π₁` with `π₁ᵉᵗ`, as for `DeltaCharacteristic`).

Not attempted: proving any of them, or a `D`-specific proof (e.g. at `F_mod = ℚ` for the `D` of §5).

### 7.3 The three regular-model inputs (WP-RMV, PR #173)

Three of the twelve hypotheses concern models of curves over `O = O_{K_w}`: `PointBlowUpModel`, `ModelRegularModel`,
`ModelResolveIndet`. Their risk was formal. They were stated for tfg's `ModelCode O` (an integer `m` and an ideal
sheaf on `projSpace O m = Proj O[x₀, …, x_m]`), not for the objects of the sources. The dimension clause of
`RegularModelExists` carried a (verify). And tfg's good models had not been identified with the models of the
sources.

**Proved (Lean).**
* `PrimeStrip/BlowUpHProj.lean`: `IsHProjOver O s` is [Stacks, Tag 01W8] (Definition 29.44.1 (2), "H-projective":
  a closed immersion `X → 𝐏ⁿ_S` over `S`) for `S = Spec O`, with `𝐏ⁿ_O` read as `Proj O[T₀, …, Tₙ]`.
  [Stacks, Tag 01NF] defines `𝐏ⁿ_O` as the base change of `Proj 𝐙[T₀, …, Tₙ]`. Mathlib has no base change of
  `Proj`, so that identification is not formalised; tfg makes the same choice.
  * The bridge (`isHProjOver_toSpec`, `exists_modelCode_of_isHProjOver`): the `ModelCode` schemes are exactly the
    H-projective `O`-schemes, up to isomorphism over `Spec O`. The code of a closed immersion `i` is `(n, ker i)`,
    and the isomorphism is Mathlib's `i.toImage`.
  * Transport (`IsBlowUpAt.iso_comp_source`): a blow-up composed with an isomorphism of its source is a blow-up.
  * `PointBlowUpHProj` is `PointBlowUpModel` for H-projective `O`-schemes, with no `ModelCode`. The two are
    **equivalent** (`pointBlowUpModel_of_hProj`, `pointBlowUpHProj_of_model`).
* `PrimeStrip/GoodModelHProj.lean`: `IsGoodModelH` is `IsGoodModel` with `c.toSpec` replaced by any
  `s : X ⟶ Spec O`; `IsGoodModel c j ↔ IsGoodModelH c.toSpec j` holds **by definition**. Good models transport along
  isomorphisms over `Spec O` (`IsGoodModelH.comp_iso`, proved). `RegularModelExistsH`, `ResolveIndeterminacyH` are
  the statements for H-projective `O`-schemes. They are **proved equivalent** to `RegularModelExists`,
  `ResolveIndeterminacy` (`regularModelExists_iff`, `resolveIndeterminacy_iff`).
* `exists_phase1Hyp`, `phase1Hyp_of_published`: the input `PointBlowUpModel` is replaced by the equivalent
  `PointBlowUpHProj`. `ModelRegularModel`, `ModelResolveIndet` now state the H-forms, equivalent to the old ones.
  No input became stronger or weaker. `Phase1Hyp` and `Phase1StripHyp` are unchanged: `PointBlowUpModel`,
  `PivRegularModel`, `PivResolveIndet` are derived through the equivalences.

**Not proved: why.** None of the three can be proved from the present Mathlib:
* the blow-up construction ([Stacks, Tag 01OG], relative `Proj` of the Rees algebra) is missing;
* so are projective bundles `𝐏(ℰ)`, ample invertible sheaves and the Segre embedding;
* so are smooth compactifications of curves and resolution of singularities.

In particular the "check Mathlib's `Proj`" route for `PointBlowUpModel` fails. Mathlib's `Proj` is only the `Proj`
of a graded ring. The blow-up of a non-affine scheme (here a `ModelCode` scheme) needs the relative `Proj` and
gluing, and the statement then needs an embedding of the blow-up into some `𝐏ᴺ_O`.

**`PointBlowUpHProj`: sources.** It is an assembly of five statements, each quoted verbatim in the module docstring
of `BlowUpHProj.lean` (fetched from the Stacks project 2027-01-01):
1. existence of the blowing up [Stacks, Tag 01OG] and its universal property [Stacks, Tag 0806];
2. "If `𝓘` is of finite type, then `b : X' → X` is a projective morphism" ([Stacks, Tag 02NS], Lemma 31.33.13);
3. "An H-projective morphism is projective" ([Stacks, Tag 01W9], Lemma 29.44.3);
4. composition of projective morphisms over a quasi-compact quasi-separated base ([Stacks, Tag 0C4P],
   Lemma 29.44.14);
5. "projective ⇒ H-projective" over a scheme with an ample invertible sheaf ([Stacks, Tag 087S], Lemma 29.44.16).
   `𝒪_{Spec O}` is ample by [Stacks, Tag 01PS] (Definition 28.27.1).

The earlier untagged citation of Lemma 31.33.13 is now tagged (02NS). Steps 2–5 use "projective" in the EGA sense
(a closed subscheme of some `𝐏(ℰ)`), which cannot be stated in Mathlib. So the assembly stays a named
hypothesis: **published, not verbatim**.

**`ModelRegularModel`: sources, and the dimension clause.** Let `B` be a nontrivial connected finite étale algebra
over the ring `R` of the model curve. Let `C_B` be the smooth projective curve compactifying `Spec B`, over its field
of constants `K'` (a finite extension of `K_w`), and let `O' = O_{K'}`.
* [Stacks, Tag 0C2W] (Proposition 55.8.6): "Let `C` be a smooth projective curve over `K` with
  `H⁰(C, 𝒪_C) = K`. A minimal model exists." A minimal model is a regular proper model ([Stacks, Tag 0C2V],
  Definition 55.8.4). The proof goes through Lipman's theorem ([Stacks, Tag 0BGP], Theorem 54.14.5) via
  [Stacks, Tag 0C2U].
* [Stacks, Tag 0C5P] (Lemma 54.16.11): "Let `S` be a Noetherian scheme. Let `f : X → S` be a proper morphism with
  `X` regular of dimension `2`. Then `X` is projective over `S`." Steps 3–5 above then make `X` H-projective over
  `O`.
* The special fibre is connected by Zariski's connectedness theorem ([EGA III₁] Cor. 4.3.2, numbering not checked).

**The dimension clause is implied by the others (paper argument; this discharges the WP-PMC2 (verify)).** Let
`(X, s, j)` be a good model of `B` (`B` nontrivial, connected).
* `X` is connected: each connected component is closed, so it contains a closed point, which lies over the closed
  point of `Spec O` (`toSpec_eq_closedPoint_of_isClosed`, proved). So every component meets the special fibre,
  which is connected.
* Regular local rings are domains, so `X` (Noetherian, connected) is integral.
* `j` is open and dense, so `X` dominates `Spec O`, and the function field of `X` is `Frac B`, of transcendence
  degree `1` over `K_w`.
* `O` is universally catenary (a DVR, Cohen–Macaulay). The dimension formula [Stacks, Tag 02JU] (Lemma 29.53.1,
  equality case) gives, at a closed point `x` of `X` (over the closed point, `κ(x)` finite over `κ(s)`),
  `dim 𝒪_{X,x} = 1 + 1 − 0 = 2`.

So `dim X = 2`, and adding this clause to `RegularModelExists` (WP-PMC2) does not strengthen it. This is not
formalised: Mathlib has no dimension formula.

**What is not formalised in `ModelRegularModel`, `ModelResolveIndet`.** That a good model of `B` (our
`IsGoodModelH`) is the same as a regular proper model of `C_B` in the sense of [Stacks, Section 0C2R]
("a flat finite type morphism `X → Spec(R)` endowed with an isomorphism `V → X_K`"), taken over `O` instead of
`O'`. Both directions are standard:
* `X` integral and dominating `Spec O` is flat;
* `X_{K_w}` is regular, proper, and contains `Spec B` as a dense open, so it is `C_B`;
* conversely, a minimal model of `C_B` over `O'` is proper over `O`.

The identification needs the smooth compactification, which the library does not have.
`ModelResolveIndet` ([Liu] Thm. 9.2.7, numbering not checked) has a route through verbatim Stacks statements.
From a good model of dimension `2` (above), [Stacks, Tag 0C5H] (the input `ElimIndetBlowUp`) gives a sequence of
point blow-ups dominating any model. Each blow-up is H-projective (`PointBlowUpHProj`). It is regular and
irreducible locally over the centre ([Stacks, Tag 0AGR], Lemma 54.3.2, with the flat base change
[Stacks, Tag 0805]), and an isomorphism off the centre ([Stacks, Tag 02OS]). Its exceptional fibre is `𝐏¹_κ`
([Stacks, Tag 0AGQ]), so the special fibre stays connected of dimension `1`. This would replace
`ModelResolveIndet` by `ModelRegularModel`, `ElimIndetBlowUp`, `PointBlowUpHProj` and about three new named
Stacks statements, at the cost of formalising regularity under flat base change, integrality and fibre
dimensions. **Not attempted** in WP-RMV: it would not reduce the number of non-verbatim inputs (the blow-up
regularity statement is local in Stacks and would need its own assembly).

**Status after WP-RMV.**

| input | status |
|---|---|
| `PointBlowUpHProj` | replaces `PointBlowUpModel`; proved equivalent; **published, not verbatim** (assembled from five verbatim Stacks statements, all tagged) |
| `ModelRegularModel` | proved equivalent to its `ModelCode` form; **assembled, not verbatim**; dimension clause verified on paper |
| `ModelResolveIndet` | proved equivalent to its `ModelCode` form; **assembled, not verbatim** |

No statement without a published source was added. `exists_phase1Hyp` still has twelve hypotheses. One
debts.txt line was added (`PointBlowUpHProj`); `PointBlowUpModel` keeps its line as a conjunct of `Phase1StripHyp`.
