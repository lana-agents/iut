# MR30 Phase I: status of the formalised IUT III, Theorem 3.11

*2026-12-26, WP-30 (PR #89, branch `wp-30`). Lean: `Iut/Multiradial/Thm311.lean`. This is the state of
`main` after WP-K (#83), WP-RAW2 (#84), WP-Λ2 (#85), WP-iii (#86, partial), WP-ii (#87) and WP-ARC
(#91, archimedean places), all merged.*

*WP-30b (PR #113, 2026-12-28) adds §6: the comparator challenge (§6.1), the closure report
`Plans/Phase1Closure.md` with its script `scripts/phase1_closure.sh` (§6.2), and the comparison with
`thetaPilotOn` (§6.3).*

*WP-YDD (PR #127, 2026-12-29): the flagged compatibility `ThetaYddCompatV` is **proved**
(`MonoTheta.thetaYddCompatV`, `Multiradial/MonoTheta/ThetaYddV.lean`; see plan §3.2). Every statement
below that is "conditional on `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`)" (in particular the (iii)(c) conjunct of
`Thm311iii`, whose hypothesis `hY` sits inside the conjunct) is therefore no longer vacuous: `hY` can be
supplied by `thetaYddCompatV hv`. The statements themselves were not rewritten in this PR.*

**Summary.** `thm311 (h : Phase1Hyp D)` is a theorem about objects computed from
`D : InitialThetaData.{0}`. Its only hypothesis is the conjunction `Phase1Hyp D` of four named, published
pre-IUT inputs (§3). It is the conjunction of everything the library currently states about IUT III,
Theorem 3.11 (i), (ii), (iii). **It is not IUT III, Theorem 3.11.** It is much weaker:

- (i) is stated for a raw output whose splitting monoids at `V^bad` (component (b')) are, since WP-PSI
  (#109), the étale-like `Ψ^⊥_LGP = PsiLGP.psiLGP` (Kummer classes in `∏_j H¹(G_v, Ẑ(1))`), read in the
  packets through the inverse Kummer isomorphism. It is the **Kummer image** of the field-side `Ψ⊥` of
  `D`: its Gaussian element is defined from `q_v^{j²}`, not computed from the theta class of `Π_v`. As a
  set (b') is the same as WP-RAW3's (`Raw.splitPosRun_eq_perpAt`). Since WP-RAW3 `Ism` acts
  on the non-archimedean packets, and since WP-RAW4 (#114) the `ℤ/2`-copies act on the genuine archimedean
  packets (computed from the procession; only the `ℤ/2`, i.e. complex conjugation, not the radial-sign and `−1` copies of the poly-automorphism of IUT III Prop 1.2 (vii)). (Since WP-ARC2, #98, it has archimedean log-volumes, normalised by the mono-analytic
  integral structures; §2.) Its functoriality part is formal given `run`, as in the paper.
  Its last clause covers the `V^non`-parts and (WP-ARC, WP-ARC3) the whole `D⊢`-prime-strips, with the
  vertical and horizontal arrows at `V^arc`; the fullness of the archimedean portion of the horizontal
  arrows holds by construction.
- (ii) and (iii) are conjunctions of partial results. There is no single theorem `thm311_ii` or
  `thm311_iii` in the library. (ii) is the conjunction of the separate WP-K lemmas
  `thm311_ii_a_upperSemi`, `thm311_ii_a_kummer`, `thm311_ii_b_equivariant`, `thm311_ii_c_MOD` and WP-ii
  lemmas `thm311_ii_a_packet`, `thm311_ii_a_vol`, `thm311_ii_b_log`, WP-P39's `thm311_ii_a_packetLogLink`, WP-P39b's
  `thm311_ii_a_packetLogLinkMulti`, `lgpVol_eq_of_iso`, `lgpVol_ofIdeals`, `thm311_ii_c_nonInterference`,
  `thm311_ii_c_logKummer`, and WP-PSI's `thm311_ii_b_psiLGP`, `thm311_ii_b_psiLGP_units`,
  `thm311_ii_b_psiLGP_log` ((ii)(b) for the Kummer image `Ψ^⊥_LGP`). (iii) is WP-iii's partial result: (iii)(a) (`Kummer.thm311_iii_a`) and the
  `F_mod`-insulation of (iii)(d) (`Kummer.fmod_unit_insulated`), at `V^non` only, and (WP-IIID) the
  κ-coric part of (iii)(d) at `V^non` (`Kappa.Genuine.thm311iiidKappa`, §1.3), and (WP-IIIC) a part of
  (iii)(c) at `V^bad` (`Kummer.thm311iiicV`, §1.3), conditional on `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`), which is
  a hypothesis inside that conjunct (not part of `Phase1Hyp`). (iii)(b) now exists
  at the `F⊢×μ` level as `Kummer.envConj_image` (both sides full; (a) conjugated by `natEnv`), but is
  not included in `Thm311iii`/`thm311`; see `Kummer.thm311_iii_partial`. Several conjuncts hold
  by construction or by definition, the Frobenius-like sides are taken from a model, and large parts
  ((ii)(b) beyond the Kummer image, the Frobenioids of (ii)(c), (iii)(b) in `thm311`, most of (iii)(c), much of (iii)(d), `V^arc` in (ii) and (iii))
  are not stated at all.
- **`thm311` is non-vacuous modulo twelve `D`-independent statements (WP-NV), none of them proved.**
  `InitialThetaData` is nonempty (`Iut.NonVacuity.exists_initialThetaData`, `Plans/NonVacuity.md`;
  non-vacuity of `InitialThetaData` as formalised: Def 3.1 (a)–(c) literal, (d)–(f) record model).
  `Iut.NonVacuity.phase1Hyp_of_published` proves `Phase1Hyp D` for **every** `D`, and
  `Iut.NonVacuity.exists_phase1Hyp` proves `∃ D, Phase1Hyp D`, from hypotheses that do not mention `D`
  (`Iut/NonVacuity/Phase1Hyp.lean`). Six of them are the `D`-independent conjuncts of `Phase1Hyp`
  (`hDGC`, `CanLift27ArithNonCMAlgClosed`, `SmoothCurvePi1TFG`, `SteinFactorisationAffine`,
  `ElimIndetBlowUp`, and since WP-RMV (#173) `PointBlowUpHProj`, proved equivalent to the conjunct
  `PointBlowUpModel` but stated without tfg's `ModelCode`). The other six replace the `D`-dependent conjuncts. Each
  `D`-dependent conjunct is obtained **by instantiation**, not by a proof of the paper statement:
  * `NFGaloisVeryElastic` for `hEl` ([AbsTopI] Thm 1.7 (iii), all number fields; published);
  * `CompletionAbsGaloisTFG` for `PivAbsGaloisTFG` (Jannsen–Wingberg, Diekert; published);
  * `ModelRegularModel` and `ModelResolveIndet` for `PivRegularModel` and `PivResolveIndet` (the same
    statements for all model curves over completions of number fields, since WP-RMV for H-projective
    `O`-schemes instead of `ModelCode`, proved equivalent; not verbatim; `Plans/NonVacuity.md` §7.3);
  * `ModelAbsAnab138` and `ModelTempAutExtends` (since WP-NVW, in `exists_phase1Hyp'`, replaced by
    `ModelTempProfCompletion`) for `DeltaCharacteristic`, through the existing
    `deltaCharacteristic_of_deltaCharacteristicEt`. The first is [AbsAnab] Lemma 1.3.8, published
    modulo the `π₁` identification. The second (`ModelTempProfCompletion`, [AbsTopI] §4,
    [SemiAnbd] §6: `π₁(X)` is the profinite completion of `π₁^{tp}(X)`, with `TempFinIndexOpen`;
    stated for model curves with split multiplicative reduction, as `X̲_v` at `v ∈ V^bad` has;
    used only at `V^bad`) is a verbatim published statement for André's `π₁^{tp}`, believed true;
    as formalised it is false iff tfg's `tempToEtale` is not the profinite-completion map (the
    model caveat: the compatibility of `temperedEquivAndre` with `tempToEtale` is proved, by
    construction plus uniqueness, in #175; what remains is that "finite tempered coverings are
    finite étale" is not in tfg). This is the same risk as
    before, now isolated in a published statement; since it implies `ModelTempAutExtends`
    (WP-TAE), it is not less likely to be false as formalised.

  So the remaining vacuity risk lies in these twelve statements, chiefly in the five that are not
  verbatim or carry a (verify) mark: `SmoothCurvePi1TFG`, `PointBlowUpHProj`, `ModelRegularModel`,
  `ModelResolveIndet`, `ModelTempAutExtends`, and in two identifications: the one in
  `CanLift27ArithNonCMAlgClosed`, and the `π₁` identification in `ModelAbsAnab138` (the genuine
  `π₁` of the model as `π₁ᵉᵗ`, not formalised). (The former conjunct `CanLift27ArithNonCM`,
  flagged possibly false as formalised because it is stated over every field of characteristic 0,
  is replaced since WP-HJ by `CanLift27ArithNonCMAlgClosed`, stated over algebraically closed
  fields as in [CanLift] Prop 2.7, §3.1; no other conjunct of `Phase1Hyp` is flagged possibly
  false here.)
  Since WP-TAE (#172) and WP-TFI (#175), `ModelTempAutExtends` is **proved** from
  `ModelTempProfCompletion`, and that in turn from `ModelAndreProfCompletion`: the verbatim [AbsTopI] §4 statement
  (the profinite completion of `π₁^{tp}` is `π₁`) for tfg's André group and André's natural map
  `Orbicurve.andreToEtale`. That this map is restriction to finite étale coverings, i.e. the compatibility of
  `temperedEquivAndre` with `tempToEtale`, is proved (`Iut/Anabelian/AndreProfCompletion.lean`).
  `ModelAndreProfCompletion ↔ ModelTempProfCompletion` is proved (`modelAndreProfCompletion_iff`,
  transport along the homeomorphic isomorphism `temperedEquivAndre`, since
  `andreToEtale := tempToEtale ∘ temperedEquivAndre⁻¹`), so the swap changes no logical strength:
  it only rephrases the input for André's group, and the new input is **not safer** than the old
  one. Any reduction of the "false as formalised" risk comes from the proved compatibility and
  applies equally to `ModelTempProfCompletion` and `TempFinIndexOpen`. That `andreToEtale` is
  restriction to finite étale coverings holds by construction (tfg's `temperedToEtale` is
  `FibreAut.restrict` along `etaleToTemp`; `andreEquiv'` is restriction, `rfl`) plus naturality;
  the only non-definitional content is uniqueness (`eq_of_isAndreComparison`, via tfg's
  `andreInput`). Remaining risk, unchanged: the published statement itself is not proved (finite
  tempered coverings are finite étale, an algebraisation theorem that tfg does not have), and
  tfg's `andreGroup` is André's group only by the citation in tfg's Blueprint.

Nothing in this document, in `thm311` or in its docstrings claims that a result of the paper "carries
over" beyond what is stated and proved in Lean for the objects named below.

---

## 1. What `thm311` says

```lean
def Phase1Hyp (D) : Prop :=
  Phase1StripHyp D ∧ Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar) ∧
    (∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k) ∧
    Iut.Anabelian.CanLift27ArithNonCMAlgClosed

theorem thm311 (h : Phase1Hyp D) : Thm311i D h ∧ Thm311ii D h ∧ Thm311iii D h

-- WP-CYCR: three further inputs, NOT part of Phase1Hyp (see §3.1a)
def Phase1HypCyc (D) : Prop :=
  NikolovSegalLCSClosed.{0} ∧ ∀ v : Vnon D, v ∈ D.VBad →
    TateObject.TempSlimPiX … (Vv D v) (Vv_comap D v) ∧ DeltaXTwoGenEtV D v

theorem thm311_cyc (h : Phase1Hyp D) (hc : Phase1HypCyc D) (v) (hv : v ∈ D.VBad)
    (hY : ThetaYddCompatV hv) (N : ℕ) [NeZero N] :
    EtThCor219Cyc hv N (thetaClassV hv N hY)
```

`thm311`'s hypothesis is unchanged by WP-CYCR. Its (iii) contains the conjunct
`Kummer.Thm311iiicCycV hv hY`, an **implication** from the three inputs of `Phase1HypCyc` at `v` to
the cyclotomic rigidity at the theta class ([EtTh] Cor. 2.19 (i), the named statement `EtThCor219Cyc`);
`thm311_cyc` discharges the antecedents by `Phase1HypCyc` (a pass-through of the conjunct).

`Thm311i`, `Thm311ii`, `Thm311iii` are `def … : Prop` in `Thm311.lean`. Each is the conjunction of the
statements of existing theorems, written out (no new mathematics). The proofs are the existing theorems
(`thm311_i_of_phase1Hyp`, `thm311_ii_pieces`, `thm311_iii_pieces` just conjoin them).
The paper statement is `references/iut3.txt` l.8925–9322. Its proof (l.9323) is: "The various assertions
of Theorem 3.11 follow immediately from the definitions and the references quoted in the statements of
these assertions."

### 1.1 `Thm311i D h`: Theorem 3.11 (i), from `thm311_i` (`Main.lean`)

1. `Thm311iShape (raw D) (alg D) (coricProc D) (etalePicture D)`: the algorithm `alg` is functorial in
   isomorphisms of processions, and the étale-picture poly-isomorphisms `Prc(n,∘D⊢_T) ⥲ Prc(n',∘D⊢_T)`
   carry `alg (Prc(n,∘D⊢_T))` to `alg (Prc(n',∘D⊢_T))`. **Formal given `run`**: this is
   `thm311iShape_of_isFunctorial` applied to the naturality of `run D`. The content is the construction
   of `run` and its naturality proof (§2.1).
2. The last clause: for all `n, n'`, the isomorphisms `n,∘D⊢_0 ⥲ n',∘D⊢_0` induced by the étale picture
   (`restrict0`) are **exactly** `biCoric h.1 (n, 0) (n', 0)`. Every member of the latter is induced by
   an étale-picture isomorphism that carries `n,∘R^LGP` to `n',∘R^LGP`. **Only the `V^non`-parts of the
   `D⊢`-prime-strips** (WP-T's strips record nothing at `V^arc`). **Both sides are full
   poly-isomorphisms.** The content is `biCoric_eq_univ`, i.e. the horizontal arrows induce the full
   poly-isomorphism of `D⊢_△` (`horizVdash_surjective`, from the proved lift `liftFmu` of `Aut(G_v)` to
   `O^{×μ}`, IUT II Cor 4.10 (iv)). The vertical arrows enter only through the existence of paths in the
   lattice. Uses `Phase1StripHyp` (mono-analyticisation of the vertical arrows, existence of vertical
   arrows).
3. (WP-ARC, #91; WP-ARC3, #105) The last clause for the **whole** strips: for all `n, n'`, the pairs
   (`V^non`-part, `V^arc`-part) induced by the étale picture (`restrictAll f = (restrict0 f,
   restrict0Arc f)`) are **exactly** `biCoricAll h.1 (n, 0) (n', 0)`, and every such pair is induced by
   an étale-picture isomorphism that carries `n,∘R^LGP` to `n',∘R^LGP` (`restrictAll_etalePicture`,
   `Lattice/BiCoricArcVert.lean`). `biCoricAll` is the set of composites along paths of the lattice of
   the pairs induced by the **vertical and horizontal** arrows: a vertical step uses one log-link `L`
   for both parts (`vertVdash h L` at `V^non`; at `V^arc`, `vertArcVdash L`, the mono-analyticisation
   `id`/`conj` of the `V^arc`-component of the `D`-isomorphism `L` lies over); a horizontal step pairs
   an element of WP-T's `horiz` with an element of WP-ARC's `horizArc` (independent). **Both sides are
   full** (`biCoricAll_eq_univ`; `biCoricAll_eq_prod` identifies it with WP-ARC's
   `biCoric ×ˢ biCoricArc`). The archimedean portion `horizArc` of a horizontal arrow is the full
   poly-isomorphism of the constituents carrying `D⊢_w` (IUT II Def 4.9 (v)); this is a modelling
   choice, not derived from WP-T's `horiz`, and its fullness holds **by construction**
   (`horizArcVdash_surjective`); the vertical arrows enter only through the existence of paths. Uses
   only `Phase1StripHyp`; `LatticeUniformization` and `WeierstrassAnalyticIso` are **not** used.
4. (WP-GAP, #158) Datum (b): for every `v ∈ V^bad`, label `j` and level `m`,
   `MonoTheta.PsiGaussFromPiV hv j m` (`MonoTheta/PsiGaussPiV.lean`; proved by
   `MonoTheta.psiGaussFromPiV` from `Phase1StripHyp.pivCountable`, `Phase1StripHyp.pivGalSurj`; WP-PSI5's
   `exists_thetaGaussRecoveredExt_of_tempDenseV` with `tempDenseV_of_piv`, `thetaYddCompatV`, and WP-PSI4's
   `gaussKummer_eval`). There are points over the evaluation points labelled `j+1`, `0` over a finite
   `K'/K_v`, places over them and a finite `T ⊆ k̄` such that every `σ ∈ G_{K_v}` fixing `T` is
   `augTemp` of moved evaluation elements `γ, γ₀ ∈ Π^tp_Ÿ̲ ⊆ Π_v`, and if `σ` fixes `μ_{m+1}`, then for
   every `K_v`-embedding `ψ : \bar{ℚ}_p → k̄`, `θ(γ) = ψ(y(σ|_{\bar{ℚ}_p}))·θ(γ₀)`, with
   `θ = thetaClassV hv (m+1)` and `y` the mod-`(m+1)` reduction of `(κ(svSign)^{j+1}·gaussEt_j^ℓ)^{−1}`.
   **Proved**; a comparison of the theta class of the genuine `Π_v` with the Gaussian element
   `gaussEt` of WP-PSI's `Ψ⊥_LGP`, linked by the proved `s_v² = q_v^{2ℓ}` (`qv_eq_qroot_pow`;
   `svSign = s_v·q_v^{-ℓ}` is theta-side data, `kum_sv_zpow_neg_sq`), so not fully independent. **Not** a computation of `Ψ⊥_LGP` from
   `Π_v`: `gaussEt` is still defined from `D.qroot`; only `gaussEt^ℓ`, the sign `svSign = ±1`
   undetermined; only on an open subgroup and modulo `m+1`, which does not determine `gaussEt`;
   `gaussValPiV` (the right-hand side) is a definition.
5. (WP-GAP7, #170) Datum (b), "equipped with a(n) [multiplicative] action on `∏_j I^ℚ(S±_{j+1,j}; n,◦D⊢_v)`"
   (l.8984–8988; Prop. 3.4, l.5809–5817): for every prime `p`, index `j` (label `j+1`) and places
   `c : Fin (j+2) → V_p` of the capsule `S±_{j+2}`, `Kummer.PsiLGPActV j c` (`Kummer/PsiLGPAction.lean`; proved by
   `Kummer.psiLGPActV`, **no input from `Phase1Hyp`**). The action `Kummer.psiLGPAct j c` of `Ψ⊥_LGP(v)`,
   `v = c (j+1)`, on the summand `⊗_t K_{c t}` is **by construction** (the `j`-th component read back in `K_v^×`
   through the inverse Kummer isomorphism, placed in the factor labelled `j+1`). **Proved** at `v ∈ V^bad`:
   the action is faithful; `y = κ(ζ)·γ^N` changes the normalised log-volume of every region of positive finite
   measure by `−N·(j+1)²·ord_p(q_v)·log p` (Haar modulus; IUT IV Prop. 1.4); `ord_p(q_v) > 0`; `y` is a unit
   iff its action preserves `(R_I)^∼`. **Not:** the mono-analytic packets of `D⊢`-strips (the summand is the
   model, in whose coordinates `packetVol` measures), the log-shell integral structure of Prop. 3.2 (ii),
   (Ind2)-equivariance; `γ` is still defined from `D.qroot`, so the volume formula is about that `q_v`.

### 1.2 `Thm311ii D h`: pieces of Theorem 3.11 (ii) (`Kummer/Lattice.lean`, `Kummer/Thm311ii.lean`)

All conjuncts are for the `n`-th column `m ↦ ht D (n, m)` of WP-Λ's log-theta-lattice and the raw output
at `Prc(n,∘D⊢_T) = coricProc D n`.

| Conjunct (Lean source) | Paper | How it holds |
|---|---|---|
| `UpperSemiCompatible (kumRegion D (n, ·)) (possibleRegion …)` (`thm311_ii_a_upperSemi`) | (Ind3), shape | **By construction**: datum (a) is the whole log-shell, so the possible region is `Set.univ` (`possibleRegion_alg`) |
| `kummerTaut' v '' kumRegionV … = frobRegion …` (`thm311_ii_a_kummer`) | Prop 3.5 (ii)(a), one factor `K_v`, `V^non` | **Proved** (WP-L's `logIterSet_subset_logShell`, `range_kummerTaut'`). `frobRegion` does not depend on the column (**by construction**, WP-K's `frobRegion_eq`) |
| `kumPacket n j p '' frobLattice … ⊆ Raw.integralRun …` (`thm311_ii_a_packet`) | Prop 3.5 (ii)(a) on tensor packets: (Ind3) `⊆` at `V^non_ℚ` | **Proved**. `kumPacket` is the identity on each factor `K_v` **by construction** (WP-A3's `modelEquiv` at the identity identifications) |
| `packetVol … (kumPacket '' S) = componentVol … (packetProj '' S)` (`thm311_ii_a_vol`) | Prop 3.9 (ii) for the Kummer isomorphism of packets | **Proved** (WP-A3's `packetVol_eq`, injectivity of `modelEquiv`) |
| log-link of the strip with label `t` of `ht D (n, m)` maps deep units `A ⊆ K_v` to `ι(log A)`, and `packetVol (kumPacket '' S) = packetVol (kumPacket '' S')` for regions with summand projections `E(log A)`, `E(A)` (`thm311_ii_a_packetLogLink`, WP-P39) | Prop 3.9 (iv)(b) as used in the last sentence of (ii)(a), **one-label packets only** (capsule `j` with `(j : ℕ) = 0`) | **Proved** (WP-L's Prop 1.2 (iii) via `logVol_padicLog_image`; `componentVol = logVol_v / [K_v : ℚ_p]`, `LogShell/PacketHaar.lean`). Holds for every `F`-strip alike, so it does not distinguish the vertices. `E` depends only on `v ∣ p` (concrete packets), not on the vertex |
| log-link of the strip with label `t` of `ht D (n, m)` maps deep units `A_i ⊆ K_v` (`v = c α`) to `ι(log A_i)`, and `packetVol (kumPacket '' S) = packetVol (kumPacket '' S')` for regions with summand projections `Φ(∏ log A_i)`, `Φ(∏ A_i)`, any `ℚ_p`-linear `Φ : K_v^σ ≅ ⊗_t K_{c t}` (`thm311_ii_a_packetLogLinkMulti`, WP-P39b) | Prop 3.9 (iv)(b) for packets of **every** capsule `j`, on product regions, as in Rem 3.9.4 (v) ("`d_α`-th tensor power" of Prop 1.2 (iii)) | **Proved** (WP-L's Prop 1.2 (iii) in each coordinate; `μ_T(Φ(∏ A_i)) = κ_Φ ∏ μ_v(A_i)`, `LogShell/PacketProduct.lean`). `K_v`-linear `Φ` exist (`exists_kvCoords`) but `Φ` is quantified, not canonical. Holds for every `F`-strip alike; does not distinguish the vertices. `R^ss` and non-product regions not covered |
| log-link of the strip with label `t` of `ht D (n, m)` maps every coordinate `x_i` of every `x ∈ B` to `ι(log x_i)`, and `packetVol (kumPacket '' S) = packetVol (kumPacket '' S')` for regions with summand projections `Φ(Log B)`, `Φ(B)`, any `ℚ_p`-linear `Φ : K_v^σ ≅ ⊗_t K_{c t}` and **any Borel set `B` of `σ`-tuples of deep units** (`thm311_ii_a_packetLogLinkBorel`, WP-GAP5, last conjunct) | Prop 3.9 (iv)(b) for packets of every capsule `j`, **every Borel region** of the product measure space of Rem 3.9.4 (v) inside `Φ(U^σ)` (`U` the deep units) | **Proved**, no input from `Phase1Hyp` (`Kummer/PacketLogLinkBorel.lean`: a coordinatewise isometry of balls preserves the product measure of every Borel subset, from WP-L's `map_restrict_eq_of_isometryOn`, Mathlib's `Measure.pi_map_pi`, Lusin–Souslin; then `μ_T(Φ(−)) = κ_Φ · μ_v^σ(−)`, WP-P39b's `piMeasure_eq`). Not a formal consequence of the product-region row (non-rectangular `B`). Holds for every `F`-strip alike (the `V^non` log-link does not depend on the strip, **by definition**); `Φ` quantified, not canonical; the log-link acts through the coordinates of `Φ`. Not covered: regions meeting the non-deep units (e.g. the whole log-shell), `R^ss`, `V^arc` |
| `Kummer.ArcUpperSemiArc D n` (`Kummer.arcUpperSemiArc`, WP-GAP6, last conjunct (ii).18): for `m′ ≥ 1`, `exp^[m′]` maps the points `z` of the closed ball of radius `π` with `LogLink.ArcChain m′ z` **onto** `LogLink.arcIterDom m′`; `arcIterDom 1` = unit circle, `arcIterDom 2 = {exp(±i)}`, `arcIterDom m′ = ∅` for `m′ ≥ 3`; the same for the Kummer readings of the units of the arc constituents of the column's strips; elementary tensors `⊗_t x_t/π` (one place per factor, `|x_t| ≤ π`) lie in `Raw.arcIntegralRun D (coricProc D n) j` | (Ind3) at `V^arc_ℚ`, the surjections "↠": Prop 3.5 (ii)(b) (l.5926–5945), in `ℂ`-coordinates | **Proved**, no input from `Phase1Hyp` (`Kummer/ArcUpperSemi.lean`: the last logarithm of a chain can be taken principal, `‖log u‖ ≤ π`; `cos 1 ≠ 0` for the emptiness; `norm_arcTprod` for the packets). The archimedean log-link and its iterates are **read in `ℂ`** through `LogLink.kummerRead` (`exp^[m′]`, a correspondence that only concerns units); they are not built from elements of the vertical arrows (the universal covering of the units of `A_{†D_v}` is not constructed), so the vertices `(n, m)`, `(n, m − m′)` are not compared. The Kummer isomorphism from the `F`-strips to the packets at `V^arc` is not constructed: (1), (2) are stated for complex numbers of absolute value `≤ π`. Holds for every `F`-strip alike; stable under the change of reading (conjugation). The clause is vacuous for `m′ ≥ 3` |
| `lgpVol X = lgpVol Y` for `X ≅ Y` in `∏_j F^{⊛ℝ}_mod,j`; `lgpVol (ofIdeals J) = (1/l^⋇) Σ_j (Σ_{V^non} weight_v logVol_v(J_{j,v}) + Σ_{V^arc} weight_v log r_v(J_j))` (`ModFrob.lgpVol_eq_of_iso`, `ModFrob.lgpVol_ofIdeals`, WP-P39b) | Prop 3.9 (iv)(a), only on the ambient realified product of Prop 3.7 (v) (`C^⊩_LGP`, `C^⊩_lgp` not constructed) | **Proved** (product formula; Prop 3.9 (iii) `deg_eq_logVol_weight`). `LgpAmb`, `lgpVol` (average over `j`) are **definitions**; LGP and lgp ambients coincide **by definition** (WP-MOD). Independent of the input and vertex (**by construction**, `MD_eq`); the log-link does not enter |
| `kumSplit D (n, m) v (σ • x) = …` (`thm311_ii_b_equivariant`) | (b), unit portions modulo `μ` only | **Proved** (`G_v`-equivariance, local class field theory). `kumSplit` does not depend on the vertex |
| log-link of the strip kills `u` iff `u` is torsion (`thm311_ii_b_log`) | (b), "roots of unity" clause on unit portions (Prop 3.5 (ii)(c)) | **Proved** (kernel of the `p`-adic logarithm on units) |
| `Set.BijOn (PsiLGP.kumVec v) (perpUnits v) (psiLGP v)` (`thm311_ii_b_psiLGP`, WP-PSI) | (b), the isomorphisms `Ψ⊥_FLGP ⥲ Ψ⊥_LGP` | Onto **by construction** (`psiLGP` is defined as the Kummer image of `perpUnits`); injective: **proved** (`K_v` is Kummer-faithful, `kummerZHat_injective_iff`). The Frobenius-like `Ψ⊥_FLGP` is the model's at every vertex (**by construction**). Not the paper's comparison of two constructions: the Gaussian element is not computed from the theta class of `Π_v` (`PsiLGP.lean` lists the gaps: base points, evaluation sections, `l`-th root, coefficients `Ẑ(1)` of `\bar{ℚ}_p`, classes on `G_v` rather than `Π_v`) |
| units of `Ψ⊥_LGP` are the Kummer classes of `μ_{2l}(K_v)` (`thm311_ii_b_psiLGP_units`, WP-PSI) | Prop 3.5 (ii)(c), "the subgroup of units of `Ψ⊥` consists of the `2l`-torsion subgroup" | **Proved** at `V^bad` (`‖q_v‖ < 1`, injectivity of the Kummer map) |
| an element of `Ψ⊥_FLGP` with a component in `O^×_{K_v}` is the diagonal of `ζ ∈ μ_{2l}`, killed by the log-links of every vertex (`thm311_ii_b_psiLGP_log`, WP-PSI) | (b), the roots-of-unity clause "as one varies `m`" | **Proved** at `V^bad` (from `‖q_v‖ < 1` and `thm311_ii_b_log`). Holds for every strip alike; does not distinguish the vertices |
| `range (locMod ∘ kumModEt ∘ kumMOD …) = Raw.modRun …` (`thm311_ii_c_MOD`) | (c), the number field `M^⊛_MOD` | **By construction**: `kumMOD_MOD`, from `frobMOD_eq_modRun` and `kumMOD_loc` (`kumModEt_kumMOD`). Datum (c) is the same for every input (**by construction**, `Raw.modF_map_run` is `rfl`). Uses `hEl`, `hS`, `hDGC`, `hj` through `kumMOD` (pass-through only) |
| `integralAll ∩ Raw.modRun = locMod '' μ(F_mod)` (`thm311_ii_c_nonInterference`) | Prop 3.10 (ii), first display | **Proved** (WP-C2's `MMODk_eq`, Kronecker via `LogLink.nonInterference`) |
| log-links kill the units of integral elements of datum (c) (`thm311_ii_c_logKummer`) | (c), log-Kummer clause | **Proved** (non-interference + `thm311_ii_b_log`) |

Left out of `Thm311ii` on purpose: `thm311_ii_b_gen` (by construction, and about `Ψ^ss_gau`, not
`Ψ^⊥`), `thm311_ii_a_logVol` (a restatement of WP-L's Prop 1.2 (iii), valid for every strip alike), and
the unconditional single-place lemma `thm311_ii_a_upperSemi_non` of `Main.lean`.

### 1.3 `Thm311iii D h`: pieces of Theorem 3.11 (iii) (`Kummer/ThetaLink.lean`, `Kappa/Thm311iiid.lean`, `Kummer/Thm311iiic.lean`)

| Conjunct (Lean source) | Paper | How it holds |
|---|---|---|
| `kumConj '' horiz D a = Set.univ` (`kumConj_image`) | (iii)(a), `V^non`, `F^{⊢×μ}`-level | **Proved**, but **both sides are full**: `horiz D a = thetaLink D 1 = Set.univ` **by definition**, so the content is WP-T's `unitIso_surjective` (IUT II Cor 4.10 (iv)) and the equivariance of `kumTri` |
| `fmuInduced c ⊆ {kumConj L : L ∈ horiz D a, horizVdash L = c}` (`fmuInduced_subset_kumConj`) | Thm 1.5 (iii): Kummer isos compatible with the poly-isos of (ii) | **Proved** (surjectivity of the horizontal arrows on unit portions; again from the fullness of `horiz`, which holds by definition) |
| some `φ` is induced by no isomorphism of `D⊢_△` (`fmuInduced_not_full`) | Thm 1.5 (iii): "not full" (IUT II Rem 1.8.1) | **Proved** (`1 + p` is a non-torsion unit) |
| integral Kummer classes of `M^⊛_mod(†D^⊚)` have trivial image in `O^{×μ}` (`fmod_unit_insulated`) | (iii)(d), insulation of Rem 2.3.2 | **Proved** from Prop 3.10 (ii) (WP-C2's `nonInterference`). For an arbitrary homomorphism `F_mod^× → O^×`, not the embedding at `v` |
| `Kappa.Genuine.Thm311iiidKappa D (Kappa.Genuine.prRat D)` (WP-IIID, `thm311iiidKappa`; `prRat D` constructed and proved by WP-SGA) | (iii)(d), the poly-isomorphisms of the κ-coric data `{π₁^{κ-sol}(n,◦D^⊛) ↷ M^⊛_{∞κ}(n,◦D^⊚)}_j → M_{∞κv}(n,◦D_{v_j}) ⊆ M_{∞κ×v}(n,◦D_{v_j})` induced by isomorphisms of `D^⊚`s, at `v ∈ V^non` | Seven conjuncts. **Proved:** (1) for every isomorphism `a : A ⟶ B` of `D^⊚`s and identifications `eA`, `eB` with `B(π₁(C̲_K))⁰`, the induced poly-isomorphism `kapPoly (prRat D) a eA eB ⊆ π₁^{rat}` is nonempty (from `Mmod.allRelated`, i.e. `hEl`, `hDGC`, `hS`, `hj`, and the surjectivity of `prRat D`: the conjugating element of `N(π₁(C̲_K))` is lifted); (2) functoriality `kapPoly b · kapPoly a ⊆ kapPoly (a ≫ b)`; (3) stability under `ker(prRat)` (the indeterminacy of IUT I Ex 5.1 (i)); (4) every `γ ∈ π₁^{rat}` is bijective on `M^{∞κ}` and `M^{∞κ×}` (content: WP-KAPPA2's `apply_mem_MInfKappa`; `F_mod^×` fixed), and `γ(πf) = (γπγ⁻¹)(γf)` (formal); (5) `π₁^{rat/κ-sol}` acts trivially on `M^{∞κ}`; (6) the localization poly-morphism `M^{∞κ} → M^{∞κ}_v` (all `ι : F̄ ↪ \bar{(F_mod)_v}`, all `Φ` over `ι`) is stabilized by every `γ` (`Φ ∘ γ` lies over `ι ∘ γ|_{F̄}`); (7) every localization maps `M^{∞κ}` into `M^{∞κ}_v`. **Definition / by construction:** `kapPoly` (uses `A`, `B` only through `eA`, `eB`, the class `a` and `prRat`); the pair is the genuine `GalMod D ↷ MInfKappa D`, the same for every `D^⊚` (**not** reconstructed from an abstract `π₁(†D^⊚)`); the compatibility with the horizontal arrows ("stabilized with respect to arbitrary automorphisms of the domain and codomain") holds **by construction**, since nothing depends on an `F^{⊢×μ}`-prime-strip (no Lean statement). **Not formalised:** the labels `j` and their symmetrizing isomorphisms (IUT II Cor 4.7 (ii)); `V^arc`; the Kummer classes in `lim→_H H¹(H, μ_Ẑ)` and the compatibility of `γ` with them; the evaluation maps of (ii)(c) up to (Ind1)–(Ind3); the Kummer isomorphisms of the first display of (ii) beyond (a). Uses the new debt `AbsTopIIIThm19Rat` (§3.1) |
| `∀ v (hv : v ∈ V^bad) (hY : ThetaYddCompatV hv), Kummer.Thm311iiicV hv hY` (WP-IIIC, `Kummer.thm311iiicV`; uses `PivCountable` (derived from `PivLevelCofinal`) and `PivGalSurj` from `Phase1StripHyp`) | (iii)(c) at `v ∈ V^bad`, for `R^bad` = (av)–(dv) of Thm 2.2 (ii), represented by WP-iii3's `lim_N` theta monoids `∞Ψ_env = M^×_TM · ∞θ^ℕ` at the level `J = Π_v` | **Conditional on `ThetaYddCompatV hv`** (**proved**, `thetaYddCompatV hv`; a hypothesis **inside** the conjunct, so `hY` can be discharged and the conjunct is not vacuous). Five conjuncts. (1) (av): `∞θ ∈ ∞Ψ⊥ ⊆ ∞Ψ`, `∞Ψ^μ ⊆ ∞Ψ⊥` (WP-iii3; partly **by definition** of `∞Ψ⊥`). (2) **Proved:** `∞θ` is not a unit, `∞Ψ^× = M^×_TM` (WP-F2), `∞Ψ⊥ ∩ ∞Ψ^× = ∞Ψ^μ` (new; the algebraic shape of the splitting, not the splitting by evaluation (dv)). (3) **Proved:** the `×μ`-Kummer map `kumXmuV : O^×_{K_v} → ∞Ψ^{×μ}` is surjective and kills torsion; not shown injective modulo torsion in `Thm311iiicV` (since WP-GAP2, `Thm311iiicTorsV` below: the kernel is `μ(K_v)`); the Kummer poly-isomorphism `∞Ψ^{×μ} ⥲ Ψ^ss_cns(F⊢_△)^{×μ}_v` is still not constructed. (4) (cv): transition isomorphisms of the projective system of environments (WP-iii3's `envTrans`; proved content: compatibility of the classes in `N`). (5) For every `φ : ∞Ψ^{×μ} → O^{×μ}(G_v)` and **every** automorphism `α` of `fmuTri D v`: `α ∘ φ ∘ (∞Ψ^μ → ∞Ψ^{×μ}) = φ ∘ (∞Ψ^μ → ∞Ψ^{×μ})` (**formal**, by definition of `×μ`). Not stated: the Frobenius-like theta data and their Kummer isomorphism, cyclotomic rigidity (`EtThCor219Cyc`), the lifting of `Aut(Π_v)` to the environments, (bv), (dv), the poly-isomorphisms `n,◦R ⥲ n+1,◦R` (identity **by construction**) |
| `… ∧ Kummer.FrobRowV hv hY` (WP-FROB, `Kummer.frobRowV`; same inputs, conjoined with `Thm311iiicV` in the same conjunct) | (iii)(c) at `v ∈ V^bad`, the Frobenius-like row: IUT III Prop 2.1 (ii), (iii); IUT II Ex 3.2 (i), Prop 3.3 (i), 3.4 (i) | **Conditional on `ThetaYddCompatV hv`** (**proved**, `thetaYddCompatV hv`; inside the conjunct). Frobenius-like side: `Ψ_F = O^×_{K_v} · Θ_F^ℕ` in `∏_N` units of the coordinate rings of the levels of **MR14's chosen theta system** (`Θ_F = (η_{N-1})_N`); **not** the theta function of the Hodge theater's tempered Frobenioid (`tempFrobVF` has none). Six conjuncts: (1) `κ(Θ_F) = ∞θ_env` **by definition**; (2) **proved:** `κ` on constants `a ∈ K_v^×` is `kumV a` (Kummer classes of constants through the levels and `ι` = Galois Kummer classes through the augmentation); (3) **proved:** `κ(Ψ_F) = ∞Ψ_env`; (4) **proved:** `Θ_F` is not a unit (WP-F2); (5) **proved:** `κ` maps `⊥`, units, torsion of `Ψ_F` into those of `∞Ψ_env`; (6) **proved:** `kumV` is injective on `K_v^×` and hence `Ψ_F → ∞Ψ_env` is injective (WP-KUMINJ, from `PivCountable`/`PivGalSurj`, plus `ThetaYddCompatV` (proved, `thetaYddCompatV`) for `Ψ_F`); with (3) this gives `Kummer.kumPsiVEquiv : Ψ_F ≃* ∞Ψ_env` for this `Ψ_F`. Not stated: `ℚ≥0`-exponents, `Π_v`-conjugates and equivariance, `O^▷`/`Ψ_cns`, Prop 3.4's automorphism compatibility |
| `… ∧ Kummer.Thm311iiicTorsV hv hY` (WP-GAP2, `Kummer.thm311iiicTorsV`, `Kummer/Thm311iiicTors.lean`; same inputs) | (iii)(c) at `v ∈ V^bad`: (bv) of Thm 2.2 (ii) (`Πμ ⊗ Q/Z ⥲ ∞Ψ^μ_env`, IUT II Rem 1.5.2) and the `×μ`-Kummer isomorphisms of the diagram of Thm 2.2 (ii), **at the level `J = Π_v` only** | **Conditional on `ThetaYddCompatV hv`** (proved; inside the conjunct). Four conjuncts. (1) **Proved:** `∞Ψ^μ_env = kumV(μ(K_v))`, `μ(K_v)` the torsion of `K_v^×` (from WP-F2's `infPsiTors_eq'` and WP-KUMINJ's `kumV_injective`; before, only `⊆` was known). (2) An isomorphism `μ(K_v) ≃* ∞Ψ^μ_env` equal to `kumV` on elements (**formal** given (1) and the injectivity of `kumV`). (3) **Proved:** `kumXmuV a = 1 ↔ a ∈ μ(K_v)` (`a ∈ O^×_{K_v}`). (4) An isomorphism `O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env` equal to `kumXmuV` on classes (**formal** given (3) and the surjectivity in `Thm311iiicV`). **Not** (bv) itself: the paper's torsion `Πμ ⊗ Q/Z` (all roots of unity, with `G_{K_v}`-action) lives on the direct limit over the open `J ⊆ Π_v`, which is not formed; at `J = Π_v` the torsion is `μ(K_v)` (its identification with the `G_{K_v}`-invariants of `μ_∞` is not formalised), and `Πμ` of the environments is not used. **Not** the vertical Kummer isomorphisms of Thm 2.2 (ii) either: the source `O^×_{K_v}/μ(K_v)` is field-theoretic (from `D`), not a Frobenius-like monoid of a Hodge theater, and there is no comparison with `Ψ^ss_cns(†F⊢_△)^{×μ}_v = O^{×μ}(G_v)` (built from the abstract `G_v`) |
| `… ∧ Kummer.Thm311iiicCnsV hv hY` (WP-GAP3, `Kummer.thm311iiicCnsV`, `Kummer/Thm311iiicCns.lean`; same inputs, with WP-A1's local class field theory) | (iii)(c) at `v ∈ V^bad`: the final upper horizontal arrow `∞Ψ_env(†D>)^{×μ}_v ⥲ Ψ^ss_cns(†D⊢_△)^{×μ}_v` of the diagram of Thm 2.2 (ii), **at the level `J = Π_v` only** | **Conditional on `ThetaYddCompatV hv`** (proved; inside the conjunct). There is `κ : ∞Ψ^{×μ}_env →* O^{×μ}(G_v)` with: (1) `κ (kumXmuV a) = kumUnits v (unitOfKv v a)` for `a ∈ O^×_{K_v}` (**by definition** of `cnsKumV`; it determines `κ` since `kumXmuV` is surjective; its existence needs WP-GAP2's kernel); (2) **proved:** `κ` injective; (3) **proved:** `range κ = latticeG G_v ⊤`, the image of `O^×(G_v)` in `O^{×μ}(G_v)`, constructed from `G_v` alone (WP-A1's `mem_latticeG_iff_fixed`, Galois descent); (4) the image is fixed by the inner automorphisms of `G_v` (**formal** from (3)). **Not** the paper's arrow: built through the field `K_v` and the chosen `ι : K_v → \bar{ℚ}_p`, not by the group-theoretic algorithm of Prop 2.1 (vi) (`G_{K_v}` of the Galois presentation of `Π_v` is not compared with `G_v`); onto the lattice of `G_v` only, not onto `O^{×μ}(G_v)` (no direct limit over `J`); one map, not the poly-isomorphism; no Frobenius-like lower row |
| `… ∧ Kummer.Thm311iiicLimV hv hY` (WP-GAPJ, `Kummer.thm311iiicLimV`, `Kummer/Thm311iiicLim.lean`, generic part `MonoTheta/KummerLevel.lean`; same inputs) | (iii)(c) at `v ∈ V^bad`: (bv) of Thm 2.2 (ii), `Πμ ⊗ Q/Z ⥲ ∞Ψ^μ_env` (IUT II Rem 1.5.2), **over the direct limit over `J`**, for the levels `J_L = aug⁻¹(G_L) ⊆ Π_v`, `L/K_v` finite in `Ω` | **Conditional on `ThetaYddCompatV hv`** (proved; inside the conjunct). WP-iii3's construction is repeated **generically at every level** `J_L` (`G_L ⊆ G_{K_v}` ≅ `Gal(k̄/L)`, `Π_Ÿ̲ ∩ J_L`, augmentation `J_L → G_L`, Kummer map `kum_L` of `L`, `M^×_TM(J_L) = kum_L(O^×_L)`, `∞θ` restricted to `J_L`, `∞Ψ_env(J_L) = M^×_TM(J_L)·∞θ(J_L)^ℕ`), with restriction maps. Six conjuncts. (1) **Proved:** `∞Ψ^μ_env(J_L) = kum_L(μ(L))` for every `L` (WP-F2's geometric nontriviality restricts to `J_L`, since geometric elements lie in every `J_L`; WP-KUMINJ's `kumHom_injective` applies to `L`, since `aug(Π_Ÿ̲ ∩ J_L) = aug(Π_Ÿ̲) ∩ G_L` has finite index in `G_L`). (2) **Proved:** `kum_L` injective. (3) **Proved:** restriction `Π_v ⊇ J_L` sends `kumV a` to `kum_L a` and WP-GAP2's `∞Ψ^μ_env` into `∞Ψ^μ_env(J_L)`. (4) **Proved:** restriction `J_L ⊇ J_{L'}` sends `kum_L a` to `kum_{L'} a`. (5) **Proved:** an isomorphism `lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)` (Mathlib `DirectLimit`; **all** roots of unity) sending the class of `kum_L ζ` to `ζ` (level-wise torsion, compatibility of the Kummer isomorphisms with the transitions, every root of unity lies in `K_v(ζ)`). That `∞θ(J_L)` is the restriction of `∞θ_env` holds **by construction**. **Not:** all open `J` (only the `J_L`, those containing `ker aug`; the comparison of a general `J` with `J_{K_J}` is not formalised); the source is `μ(Ω)` (field side), not `Πμ ⊗ Q/Z` (no cyclotomic rigidity, debt `EtThCor219Cyc`); only the torsion is passed to the limit — not the whole `∞Ψ_env`, not the `×μ`-part, and WP-GAP3's `κ` is **not** extended to an isomorphism onto `O^{×μ}(G_v)` |
| `… ∧ Kummer.Thm311iiicCycV hv hY` (WP-CYCR, `Kummer.thm311iiicCycV`, `Kummer/Thm311iiicCyc.lean`; same inputs, via WP-DOV's `MonoTheta.etThCor219Cyc_thetaClassV_of_pi`) | (iii)(c) at `v ∈ V^bad`: the cyclotomic rigidity of the mono-theta environments (cv), [EtTh] Cor. 2.19 (i) (`references/etth.txt` l.3384–3410), which by IUT III Rem. 2.2.1 (i) (`references/iut3.txt` l.3771–3785) the projective system of environments allows to reconstruct | **Conditional on `ThetaYddCompatV hv`** (proved; inside the conjunct) **and an implication**: `NikolovSegalLCSClosed.{0} → TempSlimPiX (at X̲_v) → DeltaXTwoGenEtV D v → ∀ N ≥ 1, EtThCor219Cyc hv N (thetaClassV hv N hY)`. **Proved** (pass-through of WP-DOV's `etThCor219Cyc_thetaClassV_of_pi`: WP-CYC's reduction, WP-TCT/WP-DLO's `thetaCommTempV_of_decomp`, WP-DOV's `decompOrdV`). The conclusion is substantive (all environments `M ≅ envD`, the algorithmic relation `IsCyc` (the paper's isomorphism of cyclotomes) pinned to `s^alg(l) ↦ x(l)⁻¹`), not true by definition. **Vacuous if an antecedent fails.** `TempSlimPiX` ([SemiAnbd] Ex 3.10) and `NikolovSegalLCSClosed` (Nikolov–Segal 2007, abstract only) are published; `DeltaXTwoGenEtV` ([SGA1] XIII 2.12) is published **only modulo an unformalised identification** (étale `π₁` of `Spec R_{K̄_v}` vs. `E_v ⊗ K̄_v ∖ O`), which is why the three are not added to `Phase1Hyp` (§3.1a). **Model caveat** (`EtThCor219Cyc` docstring): the inserted class is `η̈^Θ`, not its `ℓ`-th root (IUT I Def 3.1 (e)), so the pairing `l·Δ_Θ ⊗ ℤ/N → μ_N` is `ℓ` times an isomorphism, degenerate for `ℓ ∣ N`. **Not:** the reconstruction of `Π_μ` and `(l·Δ_Θ) ⥲ Π_μ` from an abstract projective system; compatibility over `N` (Cor 2.19 (ii), discrete rigidity); WP-GAPJ's `μ(Ω)` is **not** upgraded to `Πμ ⊗ Q/Z` (model caveat; surjectivity of the pairing and compatibility over `N` not formalised). The conclusion is **weaker** than [EtTh] Cor. 2.19 (i): `EtThCor219Cyc` identifies the algorithm's relation `IsCyc` with `s^alg(l) ↦ x(l)⁻¹`, but does not assert that it is an isomorphism of cyclotomes. At `x = η̈^Θ` this map is `ℓ` times an isomorphism, so for `ℓ ∣ N` it is not one, and for `ℓ ∤ N` bijectivity is not stated either. |
| `… ∧ Kummer.Thm311iiicXmuLimV hv hY` (WP-GAP4, `Kummer.thm311iiicXmuLimV`, `Kummer/Thm311iiicXmuLim.lean`; same inputs, with WP-A1's local class field theory) | (iii)(c) at `v ∈ V^bad`: the final upper horizontal arrow `∞Ψ_env(†D>)^{×μ}_v ⥲ Ψ^ss_cns(†D⊢_△)^{×μ}_v` of the diagram of Thm 2.2 (ii), **over the direct limit over the levels `J_L = aug⁻¹(G_L)`** | **Conditional on `ThetaYddCompatV hv`** (proved; inside the conjunct). Three conjuncts. (1) **Proved:** for every finite `L/K_v` in `Ω`, the `×μ`-Kummer map `O^×_L → ∞Ψ^{×μ}_env(J_L)` is surjective (`θ|_{J_L}` adds no units). (2) **Proved:** its kernel is `μ(L)`. (3) There are `τ : k̄ ≅ \bar{ℚ}_p` extending `ι = iotaV v` (a **choice**, `IsAlgClosure.equiv`) and an isomorphism `Λ : lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}(G_v)` (Mathlib `DirectLimit`; **proved** bijective) such that (a) under WP-A1's `oxMuGalEquiv`, `Λ` sends the class of `kumXmuL a` (`a ∈ O^×_L`) to the class of `τ a` (**by definition**; it determines `Λ` by (1)); (b) **proved:** `Λ` sends the restriction to any `J_L` of `kumXmuV a` (`a ∈ O^×_{K_v}`, level `J = Π_v`) to `cnsKv a = κ(kumXmuV a)`, i.e. `Λ` extends WP-GAP3's `κ`. Content of the bijectivity: level-wise kernel `μ(L)`, and "every unit of `\bar{ℚ}_p` of norm `1` is `τ a` for some `a` integral, with its inverse, over `O_{K_v}` in a finite `L`" (spectral norm `≤ 1` iff integral over `ℤ_p`). **Not:** all open `J` (only the `J_L`); the group-theoretic arrow of Prop 2.1 (vi) (`Λ` is built through the fields `L`, the chosen `τ` and local class field theory; `G_{K_v}` of `Π_v` is not compared with `G_v`, nor the levels `J_L` with the open subgroups of `G_v`); one isomorphism depending on `τ`, not the poly-isomorphism; only the `×μ`-parts (not the theta part of `∞Ψ_env(J_L)`); no Frobenius-like lower row; no cyclotomic rigidity |
| `… ∧ Kummer.Thm311iiicDvV hv hY` (WP-DV, `Kummer.thm311iiicDvV`, `Kummer/Thm311iiicDv.lean`, generic parts `EtaleTheta/TempPlaceSection.lean`, `MonoTheta/EvalSectionPl.lean`; same inputs) | (iii)(c) at `v ∈ V^bad`: (dv) of Thm 2.2 (ii), "the splittings `∞Ψ⊥_env(†D>)_v ↠ ∞Ψ_env(†D>)^μ_v` […] by means of restriction to zero-labeled evaluation points" (`references/iut3.txt` l.3756–3758; IUT II Cor 2.8 (iii)), **at each finite level** | **Conditional on `ThetaYddCompatV hv`** (proved; inside the conjunct). For every level `j` there are `i ∈ K_v` (`i² = −1`) and a **homomorphic section** `s : Fix(T) →* Π_Ÿ̲ ⊆ Π_v` of `augV` over an open subgroup of `G_{K_v}` (**proved**), all of whose values are moved evaluation elements over one place `A₀` over a point `u₀`, `u₀^{2(j+1)} = i`, of a finite `K'/K_v` (the evaluation point labelled `0`; **proved**), such that at level `j + 1`: (3) the normalised theta `θ° = ∞θ_env·kumV(Θ̈(i))^{−1}` (**by definition**) restricts to `1` along `s` (**proved**: MR14's evaluation at the place, moved to `Vv D v`); (4) `kumV a` restricts to the Kummer cocycle of `a` (**formal**); (5) every `x ∈ ⟨θ°⟩·∞Ψ^μ_env` is `kumV(a)·θ°^k`, `a ∈ μ(K_v)`, with the restriction of `kumV(a)` (decomposition formal given WP-GAP2; restriction formal given (3)); (6) `(a, k)` is unique (**proved**, WP-F2's `thetaGeomNontriv`, WP-KUMINJ). **Not:** one section for all levels (no limit over `N`); conjugacy-independence of the choices; all of `G_{K_v}`; `θ° ∈ ∞Ψ_env` (`Θ̈(i)` a unit not proved; WP-iii3's `∞Ψ⊥_env` is for the unnormalised `∞θ_env`, whose zero-labelled restriction is `κ(Θ̈(i))`) |
| `… ∧ Kummer.Thm311iiicDv2V hv hY` (WP-DV2, `Kummer.thm311iiicDv2V`, `Kummer/Thm311iiicDv2.lean`, `EtaleTheta/ThetaUnitValue.lean`; same inputs) | (iii)(c) at `v ∈ V^bad`: (dv) of Thm 2.2 (ii) beyond one finite level; [EtTh] Def. 1.9 (ii) (`Θ̈(√−1) ∈ O^×_K`, `references/etth.txt` l.1527–1531); IUT II Cor. 2.8 (ii) (`Δ^±_v`-conjugates, only the `Δ_Ÿ̲` part) | **Conditional on `ThetaYddCompatV hv`** (proved; inside the conjunct). (D) for every `i` with `i² = −1`: `‖Θ̈(i)‖ = 1` (**proved**: `Θ̈(i) = i·θ(1)`, `θ(1) = 2 + R`, `‖R‖ ≤ ‖q‖ < 1`, `‖2‖ = 1` at `V^bad`), hence `θ° ∈ ∞Ψ_env` and `⟨θ°⟩·∞Ψ^μ_env ⊆ ∞Ψ_env` (**proved**), and `θ°` is a compatible family in `N` (**proved** from WP-iii2's compatibility of `∞θ_env` and `kumHom_mem_limSub`). (A, finite sets of levels) `DvLevelsV`: for every finite set `F` of levels, **one** homomorphic section `s : Fix(T) →* Π_Ÿ̲` of `augV` along which `θ°` restricts to `1` at every level in `F` (**proved**: WP-DV's section at level `∏ F`; evaluation commutes with `μ_n ↠ μ_m`, **by construction**). (B, geometric conjugates) `DvConjV`: for any section `s` along which `θ°` restricts to `1` at level `N` and `δ ∈ Π_Ÿ̲` with `augV δ = 1`, `δ·s·δ⁻¹` is a section along which `θ°` restricts to `1` (**proved**: cocycle identity for MR14's theta cocycles; the Kummer part is formal). **Not:** the limit over `N` (the section depends on `F`); conjugacy by `Δ^±_v` beyond `ker(augV) ∩ Π_Ÿ̲`; independence of the choices (place, base point, change of base point); all of `G_{K_v}` |

Inputs actually used: `F⊢×μ_△(−)` is applied to the **group** `G_v` (`fmuAlg`), not to the category
`B(G_v)⁰`. The category enters through [Mzk2] Prop 3.2. `fmuTri D v` and the Frobenius-like side
`fmuModel D v` (WP-T, built from `D`) are the same at every vertex (**by construction**), so the
`F⋊±_l`-symmetry of the paper is not used. `kumConj L` depends on an element `L` of a horizontal arrow
only through its unit portion.

---

## 2. How `thm311` differs from the paper

### 2.1 The objects

| Object in the statement | Lean | What it depends on / how it deviates |
|---|---|---|
| input procession `Prc(n,∘D⊢_T)` | `coricProc D n` | constant procession of the tautological `∘D⊢`; does not depend on `n`. **Caveat H5:** the input sees only `TM^⊢`-objects at `V^arc`; since WP-ARC (#91) the archimedean `D_v` is `E_{Λ_v}` (`PrimeStrip.lamV`, the lattice of `E_v` under the named debt `LatticeUniformization`, which `thm311` does not use), not the fixed `E_{Λ₀}`; its comparison with the Aut-holomorphic orbispace of `E_v` is not formalised |
| étale-picture symmetries | `etalePicture D n n' := Set.univ` | the full poly-isomorphism (**by definition**) |
| raw output `n,∘R^LGP`, (a) | `Raw.shellsF`, `volF`, `integralF`, `nvolF` | log-shells at all places with the genuine (Ind2)-action; packet log-volumes, integral structures `I ⊆ I^ℚ` and procession-normalised volumes at `V^non`; since WP-ARC the regions of the archimedean tensor packets (`Raw.arcIntegralF`, the unit ball of the tensor Hermitian metric; since WP-RAW4 (#114) on the genuine packets `LogShell.ArcPacket P j`, naturality **proved**). Since WP-ARC2 (#98) the procession-normalised log-volumes of the archimedean packets (`Raw.arcNvolF`, `LogShell.arcProcVol`; packet-normalisation and invariance under the readings proved; `μ^log(I) = 0` and naturality **by construction**; normalised by the mono-analytic `I`, not the holomorphic `O`). Since WP-RAW3 (#93) the copies of `Ism` act on the packets at `V^non` (`LogShell.ismPacket`, through the comparison `unitsQToTilde`, `LogShell/IsmField.lean`; depends on the (Ind2)-element only through its copies at `P_{j,t,v}`, `v ∣ p`, read through chosen identifications) and fix `I(P_j)_p`, the packet log-volumes and the procession-normalised log-volumes (`raw_ind2_fixed`, **proved**; the paper does not state this separately, it is implicit in Thm 3.11 (i)(a) and Prop 3.9 (ii)). Since WP-RAW4 (#114) the `ℤ/2`-copies act on the genuine archimedean packets (complex conjugation on the summands; equivariance and the compatibility with the action on the log-shells proved) and fix `I(S_j; P_∞)` and the archimedean log-volumes (`raw_ind2_fixed`, **proved**). The datum (a) is the whole log-shell, so the possible region is everything (**by construction**) |
| (b) | `Raw.gaussF` | WP-B2b's semi-simplified Gaussian monoids `Ψ^ss_gau` with formal values `j² log p_v` at all `v ∈ V^non`. **This is not** the splitting monoid `Ψ^⊥_LGP` of Prop 3.5 (ii)(c): no theta values, no log-link, not inside the packets. Since WP-RAW3 (#93) also (b') `Raw.splitPosF` (`RawSplit.lean`): positions in the packets of the splitting monoids at `V^bad`, at every label `t ≤ j`; naturality proved, independence of the identifications **by construction**; `Ism` acts by images; no multiplicative action. Since WP-PSI (#109) the datum is the étale-like `Ψ^⊥_LGP = PsiLGP.psiLGP` (Kummer classes in `∏_j H¹(G_w, Ẑ(1))`) read through the inverse Kummer isomorphism; equal as a set to the positions of the field-side `Ψ⊥ = μ_{2l}·(q_w^{j²})^ℕ` (`Raw.splitPosRun_eq_perpAt`, proved from the injectivity of the Kummer map). Its Gaussian element is **defined** from `D.qroot`, not computed from the theta class of `Π_w`. The theta class `thetaClassV` (WP-B0c) exists, conditional on `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`); it is not used in the raw output, but since WP-GAP (#158) the fourth conjunct of `Thm311i` compares it with the Gaussian element (`gaussEt^ℓ` up to sign, on open subgroups, `MonoTheta.PsiGaussFromPiV`) |
| (c) | `Raw.modF`, `modPosF` | `M^⊛_MOD(∘D^⊚) ⊆ ∏_v K_v`, one copy, **the same for every input** (**by construction**); positions in the packets read through all identifications (union over them, **by construction**); since WP-RAW4 (#114) also at `v_ℚ = ∞` (`Raw.arcModPosF`, positions in the archimedean packets through all identifications and continuous embeddings `K_v → ℂ`; independence of the identifications and `ℤ/2`-invariance **by construction**, only the relabelling is proved). **Missing:** the Frobenioids `F^⊛_MOD ≅ F^⊛_mod`, the per-label copies |
| (Ind2) | `LogShell.Ind2At P` | genuine copies of `Ism` and `ℤ/2`, built from the input. Acts on (a) by images; since WP-RAW3 (#93) on the packet components (a'), (a''), (a'''), (b'), (c') through `LogShell.ismPacket`; since WP-RAW4 (#114) on the archimedean components (a_∞), (a'''_∞), (c'_∞) through the `ℤ/2`-copies (only the angular inversion = complex conjugation; the radial-sign and `−1` copies of the paper's poly-automorphism, Prop 1.2 (vii), do not act, as in WP-A2's deviation note); **trivially on (b) `gaussF` and (c) `modF`**: they are not subsets of the packets, and the paper's (b), (c) are acted on only as subsets of the packets ((b'), (c'), (c'_∞) here, which are acted on). Not constructed: the multiplicative action of `Ψ⊥_LGP` (since WP-GAP7, #170, it exists on the model summands, `Kummer.psiLGPAct`, not as a component of the raw output; its (Ind2)-equivariance is not stated) |
| lattice vertices `n,mHT` | `ht D a := HT.ofThetaData D` | the same Hodge theater (copies) at every vertex |
| vertical arrows | `vert D a`: all `HTLogLink`s (`fullLogLink`) | built over WP-L's `logLink`, which uses the `D`-strip of the HT plus chosen Kummer identifications. The field `k∼` of each level is the model's, so log-link statements do not depend on the strip |
| horizontal arrows | `horiz D a := thetaLink D 1` | WP-T's `Θ×μ_LGP`-link between the `F^{⊩▶×μ}`-strips `thetaPilotData D 1`, `qPilotData D`. **Built from `D` by formula, not from the vertices**; `thetaLink := Set.univ` (full poly-iso). At `V^arc` (WP-ARC): `horizArc`, the full poly-iso of the constituents carrying `D⊢_w` (**by construction**, not derived from `horiz`) |
| vertical arrows at `V^arc` | `vertArcVdash L` (WP-ARC3) | the mono-analyticisation (`id` or `conj` of `D⊢_w = (O^▷_ℂ, (0,1])`, `ellConj`) of the `V^arc`-component `vertArcD L` of the `D`-isomorphism the log-link `L` lies over (a projection, by definition); no choice of point. Strictly fewer than the horizontal ones induce (`vertArc_strictly_smaller`) |
| Kummer isomorphisms | `kumRegion`, `kumSplit`, `kumMOD`, `kumPacket`, `kumTri` | Frobenius-like sides are the **model's** (no extraction of `O^▷(†C_v)` or of the field of `†F^⊚` from the vertex). `kumSplit`, `kumPacket`, `kumTri` do not depend on the vertex. `kumMOD` depends on the vertex only through `A.Dcirc` |
| `D⊢_△`, `F⊢×μ_△(D⊢_△)` | `TriIso D`, `fmuTri D v` | tautological at every vertex (**by construction**) |

### 2.2 Clauses of the paper that are not stated

- (i): `Ψ^⊥_LGP` computed from `Π_v` (WP-PSI has only its Kummer image, in the packets as (b'); WP-GAP's
  fourth conjunct of `Thm311i` compares its Gaussian element with the theta class of `Π_v`, for
  `gaussEt^ℓ` up to sign on open subgroups, which does not determine it) and
  its multiplicative action on the mono-analytic packets of `D⊢`-strips (WP-GAP7 has it on the model summands
  `⊗_t K_{c t}`: faithful, with its log-volume change, the action by construction); (b) `Ψ^ss_gau` inside the packets; the Frobenioids of (c) and their global degrees (Prop 3.9 (iii)); at `V^arc`, `F^⊚|_v ≅ C_v` at the level of the orbispace `C_v` (WP-ARC2 has
  the `X_v`-level `F^⊚|_v ≅ F_v`, WP-ARC3 the `D-NF` arrow at that level, without `β ∈ Aut_ε(D^⊚)`).
- (ii): at `V^arc`, the surjections `↠` of (Ind3) (Prop 3.5 (ii)(b)) beyond the `ℂ`-reading of WP-GAP6
  (the iterates of the log-link built from the vertical arrows, the Kummer isomorphism from the `F`-strips to
  the archimedean packets), and the log-volumes at `V^arc` as `m` varies; Prop 3.9 (iv) for packets
  with two or more labels for regions that meet the non-deep units, and at the level of `R^ss`
  (one-label packets: WP-P39; product regions: WP-P39b; every Borel region of tuples of deep units in
  coordinates `Φ`: WP-GAP5);
  (iv)(a) for `C^⊩_LGP`, `C^⊩_lgp` themselves (only the ambient realified product, WP-P39b);
  the Frobenius-like packets of a vertex as an isomorphism `I(S^±_{j+1}; n,mF_{v_ℚ}) ⥲ I(S^±_{j+1};
  n,∘D⊢_{v_ℚ})`; (b) as a comparison of two independent constructions (WP-PSI's `Ψ^⊥_LGP` is the Kummer image of
  `Ψ^⊥_{F_LGP}`); the Frobenioids `F^⊛_MOD`,
  `F^⊛_mod`, `F^{⊛ℝ}` and the `F⊩`-strips of (c); the non-compatibility of `M_mod` with the log-links
  (Rem 3.10.1 (i)).
- (iii): (b) beyond `Kummer.envConj_image` (`F⊩_env`, Prop 2.1 (vi); `envConj_image` is not in
  `thm311`, see `thm311_iii_partial`); (c) beyond WP-IIIC's `Thm311iiicV` (the Frobenius-like mono-theta
  environments of the tempered Frobenioids and their Kummer isomorphisms, an injective `×μ`-Kummer map,
  cyclotomic rigidity `EtThCor219Cyc` beyond WP-CYCR's `Thm311iiicCycV` (which has it at the theta class,
  one `N` at a time, under the three inputs of `Phase1HypCyc`; not the reconstruction of `Π_μ`,
  compatibility over `N` not stated), (bv) with `Πμ ⊗ Q/Z`, (dv) in the limit over `N` (WP-DV's `Thm311iiicDvV`: one level at a time, one choice of section; WP-DV2's `Thm311iiicDv2V`: one section for each finite set of levels, invariance under `ker(augV) ∩ Π_Ÿ̲`-conjugation, `θ° ∈ ∞Ψ_env`; not `Δ^±_v`-independence of the choices), the evaluation maps, `F⊩_env`; all conditional on
  `ThetaYddCompatV`); (d) except the insulation and WP-IIID's κ-coric part
  (the labels `j`, the group-theoretic `M^⊛_{∞κ}(†D^⊚)` from an abstract `π₁(†D^⊚)`, the Kummer
  classes, the cyclotome of IUT I Ex 5.1 (v), `V^arc`); the `×μ`-Kummer structures; "strictly smaller" in
  Thm 1.5 (iii); `V^arc`. All of these need Theorem 2.2 for the genuine theta monoids (Frobenius-like theta
  monoids, `lim_N`, cyclotomic rigidity `EtThCor219Cyc`), which is not done.

### 2.3 Results that hold by construction or by definition

None of these is a proof of the corresponding paper statement:
`thm311_i` part 1 (formal given `run`); `possibleRegion_alg` and hence `thm311_ii_a_upperSemi`;
`Raw.modF_map_run` (`rfl`); the independence of `modPosRun` and `packetIntegral` of the identifications;
`frobRegion_eq`; `kumPacket` = identity on each factor; `kumSplit_gen`, `gaussRun_coric`;
`kumModEt_kumMOD`, `kumMOD_loc`, `kumMOD_MOD` and hence `thm311_ii_c_MOD`; `kumSplit` independent of the
vertex; `fmuTri`, `kumTri` the same at every vertex; `torsion_mk_eq_one`,
`oxMu_aut_fixes_torsion`; `etalePicture := Set.univ`; `thetaLink := Set.univ`; (WP-ARC) the fullness
of `horizArc` on `D⊢_w` (`horizArcVdash_surjective`), hence `biCoricArc_eq_univ`, (WP-ARC3)
`biCoricAll_eq_univ` and the `V^arc`-part of the third conjunct of `Thm311i`; (WP-ARC3)
`phiNFArc_eq_univ`, `HT.phiNFArcJ_eq_univ` (formal), so the lying-over of `ψ^NF` at `V^arc` is vacuous; (until WP-RAW4) `Raw.arcIntegralF_map_run` and `Raw.arcNvolF_map_run`
(constant functors; since WP-RAW4 proved for the genuine archimedean packets); (WP-RAW4)
`LogShell.arcPacketVolAt_arcIntegralAt` (`μ^log(I) = 0`, normalisation); (WP-GAP7) the action
`Kummer.psiLGPAct` itself and `Kummer.psiLGPAct_psiLGPEquiv`.

---

## 3. Assumptions

### 3.1 The hypothesis `Phase1Hyp D`

Each conjunct is a named `Prop` about genuine objects with a line in `scripts/debts.txt`. None is proved
in the library. The bundle itself has the line
`Phase1Hyp 23 MR30 Phase II bundle Phase1StripHyp and hEl … the hypothesis of thm311`.

| Conjunct | debts.txt line (name, owner, source as recorded) | Used by | Source | Status; possibly false / vacuous? |
|---|---|---|---|---|
| `Phase1StripHyp D` (bundle) | `Phase1StripHyp MR13/MR18/MR20 bundle of DeltaCharacteristic … PivAbsGaloisTFG, SmoothCurvePi1TFG, PivRegularModel, PivResolveIndet, ElimIndetBlowUp, PointBlowUpModel, SteinFactorisationAffine` (since WP-PMC; `SteinFactorisationAffine` since WP-SGF; `ElimIndetBlowUp`, `PointBlowUpModel` since WP-PMC2, replacing `PivModelsCountable`) | `Thm311i` (last clause: `biCoric`, `restrict0_etalePicture`, `restrict0Full_etalePicture`) | see the rows below | an alias; its status is that of its parts |
| … `DeltaCharacteristic D v`, all `v ∈ V^non` | `DeltaCharacteristic MR13/MR2 [AbsAnab] Lemma 1.3.8 for Pi_v` | via `Phase1StripHyp` | [AbsAnab] Lemma 1.3.8 | published; not flagged |
| … `PivAbsGaloisTFG D v` (since WP-PMC, replacing `PivEtaleCountable D v`), `PivRegularModel D v`, `PivResolveIndet D v`, `v ∈ V^bad` (WP-PLC, PR #129), and `SmoothCurvePi1TFG.{0}` (since WP-PMC), `ElimIndetBlowUp.{0}`, `PointBlowUpModel.{0}` (since WP-PMC2, replacing `PivModelsCountable D v`) | one line each (`PivAbsGaloisTFG`, `SmoothCurvePi1TFG`, `PivRegularModel`, `PivResolveIndet`, `ElimIndetBlowUp`, `PointBlowUpModel`; the lines `PivEtaleCountable` (WP-PMC) and `PivModelsCountable` (WP-PMC2) are deleted) | via `Phase1StripHyp` | [SGA1] V, IX Thm 6.1, XIII Cor 2.12, Krasner; Lipman 1978, Liu AGAC Thm 8.3.44, 8.3.16, Def 8.3.1, Cor 4.1.17, Thm 9.2.7, 8.1.19 (Liu numbering **(verify)**); [Stacks, Tag 0C5H] (verbatim), [Stacks, Tags 0806, 01OG, 01WS, 0C4P, 087S, 01W8], Lemma 31.33.13 | `PivEtaleCountable` (**not published in this form**) is **proved** (WP-ETC, `pivEtaleCountable_of_published`) from `PivAbsGaloisTFG D v` (published: Jannsen–Wingberg 1982, Diekert 1984; NSW numbering **(verify)**) and `SmoothCurvePi1TFG.{0}` (published, **not verbatim**). Since WP-PMC it is no longer a conjunct (accessor `Phase1StripHyp.pivEtaleCountable`). `PivRegularModel`, `PivResolveIndet` assemble published theorems (not verbatim). Since WP-PMC2 `PivRegularModel` also asks for a model of dimension `2` (stronger than before; a fibred surface has dimension 2, Liu Def 8.3.1 **(verify)**). **WP-PMC2: `PivModelsCountable` (not published in this form) is removed.** `PivLevelCofinal` is proved without counting models (`exists_countable_dominating`). The countable dominating family is the tree of iterated point blow-ups of one good model, each node dominated by a good model. It uses `ElimIndetBlowUp` ([Stacks, Tag 0C5H], verbatim, "agree" read as equality on `b⁻¹(U)`, **(verify)**) and `PointBlowUpModel` (published Stacks lemmas assembled, **not verbatim**). Blow-ups are defined by their universal property (Tag 0806); the comparison with the Proj construction is not formalised. All expected true, none shown false. `PivLevelCofinal` (WP-CTBL; no published source in this form) is **proved** from them (`pivLevelCofinal_of_classical`, `Phase1StripHyp.pivLevelCofinal`), and `PivCountable` from `PivLevelCofinal` (`pivCountable_of_levelCofinal`). |
| … `PivGalSurj D v`, `v ∈ V^bad` | `PivGalSurj MR13 GalFibreSurjOI for the presentation of X_v` | derived from `PivModelFibreTrans` in `Phase1StripHyp` | tempered Galois theory (André Ch. III, connected coverings; [SemiAnbd] §3) | **Proved since WP-GFSOI (#139) from `PivModelFibreTrans` (`Phase1StripHyp.pivGalSurj`, `pivGalSurj_of_pivModelFibreTrans`); no longer a conjunct of `Phase1StripHyp`. Statement since WP-GALOI (PR #130): `GalFibreSurjOI`, for tfg's open-immersion class `galOI`; expected true; not a verbatim published statement for tfg's category (not compared with André's).** WP-GFS2's counterexample is not in `galOI` (`not_galOI_coverTateObj`, proved). Exact form **(verify)**: it quantifies over every place of `Ω` over `O_{K_v}` and all objects of `galOI`. *History (before WP-GALOI, now the form `PivGalSurjO`, no consumer):* **FALSE as formalised unless one of two named inputs fails (WP-GFS2, PR #128; WP-GFS, PR #126 found it possibly false).** tfg's `galClassO` only asks `j` to be scheme-theoretically dominant, so `galO` contains disconnected coverings. Proved: `not_galFibreSurj_of_cover` (`PrimeStrip/GalFibreCounter.lean`) and `not_pivGalSurj`, `not_phase1StripHyp` (`PrimeStrip/PivGalSurjFalse.lean`): `TateLevelGalV hv → FourGonCoverV hv → ¬ Phase1StripHyp D` (inputs expected true, not proved; see the WP-GFS2 section). So the former `thm311` was vacuous unless an input fails (`not_phase1StripHyp`, removed with that form). Proved: `galFibreSurj_iff_lift`, `galFibreSurj_iff_trans` (`PrimeStrip/GalFibreSurjEquiv.lean`, formal), and for `galOI` `galFibreSurjOI_iff_lift`, `galFibreSurjOI_iff_trans` (`PrimeStrip/GalOI.lean`) |
| `hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar)` | `hEl MR9 [AbsTopI] Thm 1.7 (iii) for F_mod` | `Thm311ii` (`kumMOD`, pass-through) | [AbsTopI] Thm 1.7 (iii) | published; not flagged |
| `hDGC : ∀ k number field, RelIsomDGC.Exists k` | `hDGC MR7 existence half of the rel-isom-DGC ([LocAn] Thm A)` | `Thm311ii` (`kumMOD`, pass-through); also gives `hS` | [LocAn] Thm A (existence half of the relative isomorphism version of the Grothendieck conjecture) | published; not flagged |
| `Iut.Anabelian.CanLift27ArithNonCMAlgClosed` (WP-HJ; replaces pi1's `AffOrbicurve.CanLift27ArithNonCM.{0}`) | `CanLift27ArithNonCMAlgClosed [CanLift] Prop 2.7 (third assertion, non-CM part), k algebraically closed of char 0` | only to derive `hj` (`Phase1Hyp.hj`, `HodgeTheater.j_notMem_excJ`), used by `kumMOD` | [CanLift] Prop 2.7, `references/canlift.txt` l.572–577: "Let `k` be an algebraically closed field of characteristic 0; let `X` be a punctured hemi-elliptic orbicurve over `k`. [...] Finally, there exist precisely 4 isomorphism classes of `k`-arithmetic `X`, which are described explicitly in [Take2], Theorem 4.1, (i)" | published as a count of classes over an **algebraically closed** `k`, which is now the form of the conjunct. The identification of the two non-CM classes with the `j`-invariants `2¹⁴·31³/5³`, `2²·73³/3⁴` (`excJNonCM`) is Sijsling's (arXiv:1707.01158, Table 4), not in [CanLift] or [Take2]: **(verify)**. The passage to the non-closed field `K` of the Θ-data is **proved** in Lean (`CoreAscent.isCoreOf_hemi_baseChange`: if `(E ∖ 0)/±1` is the `k`-core of `E ∖ 0`, the same holds over every algebraic extension; this is [CanLift] Prop 2.3 (i) for this core). It uses the core condition IUT I Def 3.1 (d) of `D`. *History:* the former conjunct `AffOrbicurve.CanLift27ArithNonCM.{0}` (the same statement over every field of characteristic 0) was flagged **possibly false as formalised**. WP-HJ found it **expected true**: pi1's `Loc̄_k` objects are connected but not necessarily geometrically connected, as in [CanLift] Rem 2.1.1, and [CanLift] Prop 2.3 (i), l.315–320, gives "`X` is a `k`-core (respectively, `k`-arithmetic) if and only if `X_{k^sep}` is a `k^sep`-core (respectively, `k^sep`-arithmetic)" for any `k`. WP-HJ did not prove it: the ascent is proved only for the core `(E ∖ 0)/±1`, not for an arbitrary `k`-core. It implies the new conjunct (`canLift27ArithNonCMAlgClosed_of_canLift27ArithNonCM`) and is no longer used. |
| ~~`Kappa.Genuine.AbsTopIIIThm19Rat D`~~ (WP-IIID; **no longer a conjunct**) | line removed (WP-SGA, PR #107) | — | IUT I Ex 5.1 (i), `references/iut1.txt` l.7445–7458 | **proved** as `Kappa.Genuine.absTopIIIThm19Rat` (§WP-SGA below). The surjection used by `Thm311iii` is `Kappa.Genuine.prRat D` |

**Vacuity.** No conjunct is flagged possibly false (since WP-HJ; before, `CanLift27ArithNonCM` was flagged possibly false as formalised). `InitialThetaData` is nonempty
(`Iut.NonVacuity.exists_initialThetaData`; as formalised: IUT I Def 3.1 (a)–(c) literal, (d)–(f)
record model), but `thm311` is not shown to apply to any `D`, since no `D` is shown to satisfy
`Phase1Hyp D`. It is a statement `∀ D, Phase1Hyp D → …`.

### 3.1a The separate bundle `Phase1HypCyc D` (WP-CYCR; not a hypothesis of `thm311`)

The three inputs of WP-DOV's `etThCor219Cyc_thetaClassV_of_pi` that are not in `Phase1Hyp`. They enter
`thm311` only as **antecedents inside** the conjunct `Kummer.Thm311iiicCycV` of (iii); `thm311_cyc` takes
them as the bundle `Phase1HypCyc D` (debts.txt line `Phase1HypCyc`). They are **not** added to `Phase1Hyp`
because the third is not a verbatim published statement (and the first is checked only against an abstract);
putting them into `Phase1Hyp` would make all of `thm311` conditional on them, while only one conjunct uses them.

| Conjunct | debts.txt line | Source | Verbatim? possibly false? |
|---|---|---|---|
| `NikolovSegalLCSClosed.{0}` | `NikolovSegalLCSClosed` | N. Nikolov, D. Segal, Ann. of Math. 165 (2007) 171–238 (arXiv:math/0604399): "in every finitely generated profinite group, each term of the lower central series is closed" | published; checked against the arXiv abstract only (paper not in references/, theorem number unchecked); not flagged |
| `TempSlimPiX` at `X̲_v`, every `v ∈ V^bad` | `TempSlimPiX` | [SemiAnbd] = [Mzk14] Ex 3.10, last sentence ("both `Δ` and `Π` are temp-slim", smooth log curve over a finite extension of `ℚ_p`; `references/semianbd.txt`) | published; stated for tempered-fundamental-groups' `temperedPi1`, which that dependency identifies with André's `π₁^temp` (its Theorem A, proved); not flagged |
| `DeltaXTwoGenEtV D v`, every `v ∈ V^bad` | `DeltaXTwoGenEtV` | [SGA1] Exp. XIII Cor 2.12 (numbering unchecked; SGA1 not in references/): `π₁` of a genus-1 curve minus one point in char 0 is free profinite of rank 2 | **not verbatim**: it is about the étale `π₁` of `Spec R_{K̄_v}` (`R` the coordinate ring of the base change of `DGXv D v`), whose identification with `E_v ⊗ K̄_v ∖ {O}` is **not formalised**; expected true |

### 3.2 Derived, not assumed

- `hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) _` ([AbsTopII] Cor 3.7, 3.8):
  `Phase1Hyp.belyiCuspSpec`, from `belyiCuspSpec_oncePunctured` (curves-jacobian's `belyiCusp_spec`, only
  input `hDGC`) and `E_K[2] ⊆ E(K)` (`splits_Ψ₂Sq_of_sixTorsionRational`, from the rational 6-torsion of IUT I Def 3.1 (b)).
- `hj : j(E_F) ∉ excJ` (IUT I Def 3.1): `Phase1Hyp.hj`. `j ∉ {0, 1728}` is proved from the multiplicative
  reduction at `V^bad`; the two non-CM values are excluded by the core condition IUT I Def 3.1 (d) of `D`
  (`C_K` is the `K`-core of `C̲_K`, hence `(E_K ∖ 0)/±1` the `K`-core of `E_K ∖ 0`), carried to `K̄` by the
  proved ascent `CoreAscent.isCoreOf_hemi_baseChange`, and `CanLift27ArithNonCMAlgClosed` over `K̄`
  (`Iut.Anabelian.j_notMem_excJNonCM_of_isCoreOf`, proved; WP-HJ).

### 3.3 Not used by `thm311`

No IUT-internal claim and no unpublished or flagged debt is a hypothesis of `thm311`. (Since WP-CYCR,
`NikolovSegalLCSClosed`, `TempSlimPiX` and `DeltaXTwoGenEtV` — the last not verbatim published, §3.1a —
occur in the **statement** as antecedents inside the conjunct `Kummer.Thm311iiicCycV`, and `EtThCor219Cyc`
as its conclusion; none of them is a hypothesis of `thm311`.) In particular the
following are **not** used, because the constructions that need them are not consumed by the statement:
`Cor53iv` (IUT I Cor 5.3 (iv) at `V^bad`; false as formalised for the old slot), `TempAutLift`,
`CuspDivFixed` (possibly false), `KummerGeomV`, `ConstNoDivV`, `TauLift` at `V^bad`, `ThetaYddCompatV`
(proved, `thetaYddCompatV`), `EtThProp24V`, `ThetaYCompatV` (proved,
`thetaYCompatV`), `EtThThm16V`,
`EtThThm16`, `CuspDecompFix` (false unrestricted),
`hEvalKummer`, `CmodSemiAbsConj`, `TempToEtInjV`, `AbsTopIIICor110h`, `LatticeUniformization` (WP-ARC,
Silverman AEC VI Thm 5.1; used only by `lamV_g₂`, `lamV_g₃`, `lamV_equation`, not by the third conjunct
of `Thm311i`, so `Phase1Hyp` is unchanged by #91), and the §3.1 rows not listed above.

The other side of this: the parts of the paper that would need these inputs (Hodge-theater isomorphisms at
`V^bad`, the theta class, the theta monoids) are exactly the parts that are missing from `thm311` (§2.2).
So the short hypothesis list reflects how little is stated, not that the rest has been discharged.

---

## 4. Main open work (from `Plans/MR30Phase1.md` §4)

1. `Ψ^⊥_LGP` from `Π_v` and (ii)(b) as a comparison: WP-PSI (#109) has `Ψ^⊥_LGP` as the Kummer image of
   the field-side monoid. Missing: Gaussian monoids on the Hodge theaters (WP-H2), evaluation sections at
   all labels of the genuine `Π_v` (WP-B2c has them only for given rational points), base-point
   independence of the theta class, the `l`-cover `X̿_v` (for `q_v^{j²}` instead of its `ℓ`-th power), theta
   values from `thetaClassV` (WP-B0c; remove `ThetaYddCompatV`).
2. ~~`Ism` on the packets~~ (WP-RAW3, #93); at `V^arc`: the `ℤ/2`-action on the packets (WP-RAW4, #114; ~~done~~ only for the angular inversion = complex conjugation; the radial-sign and `−1` copies of Prop 1.2 (vii) are not made to act), Gaussian
   monoids, the orbispace `C_v` and `β ∈ Aut_ε(D^⊚)` in `φ^NF_v`, multi-label packet volumes against
   `O` (factor `2`), WP-ii and WP-iii (also caveat H5).
3. Frobenius-like data extracted from the vertices (strips of an HT for `horiz`, the field of `†F^⊚`),
   so that the Kummer isomorphisms are not identities by construction.
4. Theorem 2.2 for the genuine theta monoids, and with it the rest of (iii)(c) (WP-IIIC states a part,
   conditional on `ThetaYddCompatV`) and (d) (and (iii)(b) beyond `Kummer.envConj_image`, see `thm311_iii_partial`).
5. The Frobenioids of (c) and the non-compatibility of `M_mod`.

---

## 5. Axioms

`#print axioms Iut.Multiradial.thm311`, re-run on 2026-12-26 on this branch after the merge of main
with #91 (WP-ARC), with `lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false` on a file
importing `Iut.Multiradial.Thm311` (CI builds the file with `--wfail`):

```
'Iut.Multiradial.thm311' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, no new `axiom`, no `opaque`, no `native_decide`.

Re-confirmed on 2027-01-02 (`main` at 22117d6c) by `scripts/phase1_closure.sh`, which calls
`Lean.collectAxioms` (`Plans/Phase1Closure.md` §1).

---

## 6. Closure, comparator challenge, comparison with `thetaPilotOn` (WP-30b, PR #113, 2026-12-28)

### 6.1 Comparator challenge: what `thm311` asserts

This is the statement as an external checker reads it. It is checked against `Iut/Multiradial/Thm311.lean`
on `main` at 22117d6c (after WP-DOV, #161, WP-GAP3, #162, WP-GAPJ, #164, WP-GAP4, #165, WP-CYCR, #166, WP-GAP5, #167, WP-GAP6, #169, WP-GAP7, #170, WP-NV, #171, WP-TAE, #172, WP-RMV, #173 and WP-NVW, #174). Names are fully qualified below `Iut.Multiradial` unless
stated otherwise.

**Signature.** `Iut.Multiradial.thm311 {D : Iut.InitialThetaData.{0}} (h : Phase1Hyp D) :
Thm311i D h ∧ Thm311ii D h ∧ Thm311iii D h`. Foundations: `propext`, `Classical.choice`, `Quot.sound`
(`Plans/Phase1Closure.md` §1).

**Hypothesis.** `Phase1Hyp D` is the conjunction of
(1) `Phase1StripHyp D` (`DeltaCharacteristic` at every `v ∈ V^non`; at every `v ∈ V^bad`:
`PivAbsGaloisTFG D v`, `PivRegularModel D v`, `PivResolveIndet D v`, and the `D`-independent
`SmoothCurvePi1TFG.{0}`, `SteinFactorisationAffine.{0}`, `BlowUp.ElimIndetBlowUp.{0}`,
`BlowUp.PointBlowUpModel.{0}`). History: `PivAbsGaloisTFG`, `SmoothCurvePi1TFG` replaced `PivEtaleCountable`
(WP-PMC, #151; it is derived via `Phase1StripHyp.pivEtaleCountable`); `ElimIndetBlowUp`, `PointBlowUpModel`
replaced `PivModelsCountable D v` (WP-PMC2, #154); `SteinFactorisationAffine` replaced `SteinGaloisFibreTrans`
(WP-SGF, #148), which had replaced `PivModelFibreTrans` (WP-MFT, #142; before, `PivGalSurj`, WP-GFSOI, #139).
`PivGalSurj D v` and `PivModelFibreTrans D v` are derived (`Phase1StripHyp.pivGalSurj`,
`Phase1StripHyp.pivModelFibreTrans`). `RegularModelExists`, hence `PivRegularModel`, also asks for a model of
dimension `2`; WP-RMV: this clause is implied by the others (paper argument via [Stacks, Tag 02JU],
`Plans/NonVacuity.md` §7.3), so it does not strengthen the statement),
(2) `Iut.HodgeTheater.Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar)`,
(3) `∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k`,
(4) `Iut.Anabelian.CanLift27ArithNonCMAlgClosed` (since WP-HJ; before, `AffOrbicurve.CanLift27ArithNonCM.{0}`,
flagged possibly false as formalised over non-closed fields).
None is proved in the library. None of these conjuncts of `Phase1Hyp` is flagged possibly false (the
WP-NV input `ModelTempAutExtends` is possibly false as formalised, only via the model caveat of
`ModelTempProfCompletion`). Since WP-NV, `Phase1Hyp D` holds for every
`D`, and `∃ D, Phase1Hyp D`, under twelve `D`-independent hypotheses, none of them proved
(`Iut.NonVacuity.phase1Hyp_of_published`, `Iut.NonVacuity.exists_phase1Hyp`, `Iut/NonVacuity/Phase1Hyp.lean`; §1; since WP-NVW also `phase1Hyp_of_profCompletion`, `exists_phase1Hyp'` with `ModelTempProfCompletion`, `Iut/NonVacuity/ModelTempProfCompletion.lean`).
The `D`-dependent conjuncts (2) and, inside (1), `DeltaCharacteristic`, `PivAbsGaloisTFG`, `PivRegularModel`,
`PivResolveIndet` are **instances** of `D`-independent statements, one of which (`ModelTempProfCompletion`, since WP-NVW,
used only at `V^bad` for `DeltaCharacteristic`) is published ([AbsTopI] §4) with a model caveat (false as formalised iff `tempToEtale` is not the
profinite-completion map; not less likely to be false than `ModelTempAutExtends`, which it implies). So `thm311` is non-vacuous modulo these
statements; it is not shown non-vacuous outright.

**Not a hypothesis, the separate bundle** (`Thm311.lean`, WP-CYCR, #166). `Phase1HypCyc D :=
NikolovSegalLCSClosed.{0} ∧ ∀ v ∈ D.VBad, TempSlimPiX (X̲_v) ∧ DeltaXTwoGenEtV D v` is **not** a conjunct
of `Phase1Hyp D` and `thm311` does not take it. It is the hypothesis of the separate theorem
`thm311_cyc (h : Phase1Hyp D) (hc : Phase1HypCyc D) (v ∈ D.VBad) (hY : ThetaYddCompatV hv) (N ≥ 1) :
EtThCor219Cyc hv N (thetaClassV hv N hY)`. In `thm311` its three inputs occur only as antecedents of
the conjunct `Kummer.Thm311iiicCycV` of (iii).4 (below), so they are part of the statement, not assumed.
`DeltaXTwoGenEtV` is not verbatim published, which is why the bundle is kept separate.

**Conclusion, (i)** (`Thm311i D h`, four conjuncts since WP-GAP, #158; five since WP-GAP7, #170):
1. `Thm311iShape (raw D) (alg D) (coricProc D) (etalePicture D)`: `alg` is functorial in isomorphisms
   of inputs (`IsFunctorialAlg`), and for all `n n' : ℤ` and every `f ∈ etalePicture D n n'`,
   `MRRep.transport f (alg D (coricProc D n)) = alg D (coricProc D n')`. Here `alg D P` is the class of
   the output of `run D` at `P` modulo `Aut P` (Ind1) and the (Ind2)-group (`MRRep.mk`), and
   `coricProc D n` does not depend on `n`.
2. For all `n n'`: `restrict0 '' etalePicture D n n' = biCoric h.1 (n, 0) (n', 0)`, and every
   `c ∈ biCoric h.1 (n, 0) (n', 0)` is `restrict0 f` for some `f ∈ etalePicture D n n'` with
   `MRRep.transport f (alg D (coricProc D n)) = alg D (coricProc D n')`. This is the `V^non`-part of the
   `D⊢`-prime-strips.
3. The same as 2 with `restrictAll` and `biCoricAll` (whole strips, `V^non` and `V^arc`).
4. (WP-GAP) For every `v : Vnon D` with `hv : v ∈ D.VBad`, `j : Fin (Iut.Wall.nC D)`, `m : ℕ`:
   `MonoTheta.PsiGaussFromPiV hv j m`, i.e. `∃ i (hi : i ^ 2 = -1)`, `MonoTheta.ThetaGaussValuedExtG …
   hi (piYddTemp hv) (thetaYddCompatV hv) (j+1) m (gaussValPiV hv j m)`: a complete finite `K'/K_v`,
   `u, u₀ ∈ K'^×` with `u^{2(m+1)} = s_v^{j+1}·i`, `u₀^{2(m+1)} = i`, places `A`, `A₀` of `Ω_v` lying
   over them (`LiesOverExt`) and a finite `T ⊆ k̄`, such that for every `σ ∈ G_{K_v}` fixing `T` there
   are `γ, γ₀ ∈ piYddTemp hv` with `MovedEvalAtPl` over `A`, `A₀`, `augT γ = augT γ₀ = σ`, and for every
   proof that `σ` fixes `μ_{m+1}(k̄)` and every `ψ : PadicAlgCl p →ₐ[K_v] k̄`:
   `θ(γ) = gaussValPiV hv j m ψ σ _ · θ(γ₀)` (`θ` = `thetaClassPull` at level `m+1` of `thetaClassV`'s
   system; `gaussValPiV` = `ψ` of the value at `resOf ψ σ` of the `h1Proj` mod `m+1` of
   `(kum v (svSign hv) ^ (j+1) * gaussEt v j ^ l)⁻¹`).
5. (WP-GAP7) For every `p : Nat.Primes`, `j : Fin (Iut.Wall.nC D)`, `c : Fin (j.1 + 1 + 1) → LogShell.Vp D p`:
   `Kummer.PsiLGPActV j c`, i.e. if `v := (c (Fin.last _)).1` satisfies `IsBadK D (D.V.sectFin v)`, then
   (a) `Kummer.psiLGPAct j c : PsiLGP.psiLGP v →* (LocalConstruct.Tensor D.Kt (.finite p) (cPl c))ˣ` is
   injective; (b) for `ζ` with `ζ ^ (2 * D.ℓ) = 1`, `N : ℕ` and `X` with `0 < haar X < ⊤`,
   `componentVol (psiLGPAct j c (psiLGPEquiv v (perpElt j c ζ hζ N)) • X) = componentVol X −
   N·(j+1)²·ordp (D.qroot (D.V.sectFin v))·log p`; (c) `0 < ordp (D.qroot (D.V.sectFin v))`; (d) for every
   `y ∈ psiLGP v`, `IsUnit y ↔ psiLGPAct j c y • integralAt = integralAt`. Here `psiLGPAct j c y` is
   `incl` (factor `Fin.last`) of the `j`-th component of `psiLGPEquiv.symm y` (**by construction**).

Both sides of 2 and 3 are full poly-isomorphisms (`biCoric_eq_univ`, `biCoricAll_eq_univ`). 4 is
proved content (WP-PSI3–5 chain); its right-hand side `gaussValPiV` is a definition and `gaussEt` is
defined from `D.qroot`, so 4 compares the theta class of `Π_v` with that defined element; it does not
construct `Ψ⊥_LGP` from `Π_v`.

**Conclusion, (ii)** (`Thm311ii D h`): for every column `n : ℤ`, eighteen conjuncts:
1. `UpperSemiCompatible (fun m => kumRegion D (n, m)) (MRRep.possibleRegion (reg D (coricProc D n))
   (alg D (coricProc D n)))`, i.e. `kumRegion D (n, m) ⊆` the union of the possible regions, for
   every `m`.
2. For all `m`, labels `t`, `v ∈ V^non`: the image under `kummerTaut' v` of the étale-like region is
   the Frobenius-like region `Kummer.frobRegion`.
3. The Kummer image of the Frobenius-like packet lattice lies in `Raw.integralRun D (coricProc D n) j p`.
4. For every packet region `S`: `packetVol (coricProc D n) j p c (kumPacket '' S) =
   componentVol (.finite p) (placeOf ∘ c) (packetProj c '' S)`.
5. Prop 3.9 (iv)(b) for one-label packets: for a measurable `A ⊆ closedBall 1 ‖2p‖` of `K_v`, the
   log-link of every strip of `ht D (n, m)` maps `a ∈ A` to `ι(log a)`, and the packet log-volumes of
   regions with summand projections `log A` and `A` are equal.
6. The same for any number of labels, for product regions `Φ(∏ log A_i)` and `Φ(∏ A_i)` along any
   `ℚ_p`-linear `Φ : K_v^σ ≅ ⊗_t K_{c t}`.
7. `ModFrob.lgpVol` is invariant under isomorphisms in `ModFrob.LgpAmb D P`.
8. `ModFrob.lgpVol (ofIdeals J)` is the average over `j` of the weighted sums of local log-volumes
   (finite places) and `log` of radii (infinite places).
9. `kumSplit D (n, m) v` is `G_v`-equivariant.
10. A unit `u ∈ O^×_{K_v}` is killed by the log-link of a strip of `ht D (n, m)` iff `u` is torsion.
11. The localisations of the Kummer images `kumModEt (kumMOD … (n, m) x)`, `x ∈ F_mod^×`, form exactly
    `Raw.modRun D (coricProc D n)`.
12. `Kummer.integralAll D ∩ Raw.modRun D (coricProc D n)` is the set of localisations of the roots of
    unity of `F_mod`.
13. If `locMod x ∈ integralAll D`, then at every `v ∈ V^non` the log-links of every strip of
    `ht D (n, m)` kill the unit `u ∈ O^×_{K_v}` with `u = embFin v x`.
14. `PsiLGP.kumVec v` is a bijection `PsiLGP.perpUnits v → PsiLGP.psiLGP v`, for every `v ∈ V^non`.
15. At `v ∈ V^bad`, `y ∈ psiLGP v` is a unit iff `y` is the diagonal Kummer class of a `2l`-th root of
    unity.
16. At `v ∈ V^bad`, an element of `perpUnits v` with a component in `O^×_{K_v}` is the diagonal of a
    `2l`-th root of unity, and that component is killed by every log-link of `ht D (n, m)`.
17. (WP-GAP5) 6. for **every Borel region in coordinates**: for every `ℚ_p`-linear
    `Φ : K_v^σ ≅ ⊗_t K_{c t}` and every Borel set `B ⊆ K_v^σ` of `σ`-tuples of deep units, the log-link
    of every strip of `ht D (n, m)` maps every coordinate `x_i` of `x ∈ B` to `ι(log x_i)`, and the
    packet log-volumes of regions with summand projections `Φ(Log B)` and `Φ(B)` are equal (`Log` =
    `log` in every coordinate). 6. is the case `B = ∏ A_i`.
18. (WP-GAP6) `Kummer.ArcUpperSemiArc D n`, (Ind3) at `V^arc` (Prop. 3.5 (ii)(b)) read in `ℂ`: for every
    `m′ ≥ 1`, `Complex.exp^[m′] '' {z | z ∈ closedBall 0 π ∧ LogLink.ArcChain m′ z} = LogLink.arcIterDom m′`
    (`ArcChain m′ z`: `‖exp^[i] z‖ = 1` for `1 ≤ i ≤ m′`; `arcIterDom m′ = exp^[m′] '' {z | ArcChain m′ z}`);
    `arcIterDom 1 = sphere 0 1`; `arcIterDom 2 = {exp I, exp (-I)}`; `arcIterDom m′ = ∅` for `m′ ≥ 3`; for
    every unit `e` of the arc constituent at `v` of the strip with label `t` of `ht D (n, m − m′)` whose
    reading `kummerRead … e` (any `ψ`) lies in `arcIterDom m′`, some `z ∈ closedBall 0 π` with
    `ArcChain m′ z` has `exp^[m′] z = kummerRead … e`; and for every identification `ψ` of the archimedean
    factors of `coricProc D n`, `ArcPacket.mkAt ψ (arcTprod fun t v => x t v / π) ∈ Raw.arcIntegralRun …`
    whenever `x t` is supported at one place `w t` with `‖x t (w t)‖ ≤ π`.

**Conclusion, (iii)** (`Thm311iii D h`, four conjuncts; the fourth has seven parts since WP-CYCR):
1. For every vertex `a : ℤ × ℤ`: `Kummer.kumConj '' horiz D a = Set.univ`. Every element of
   `Kummer.fmuInduced c`, for any `c : TriIso D`, is `kumConj L` for some `L ∈ horiz D a` lying over `c`.
   Some family of automorphisms of the `fmuTri D v` lies in no `fmuInduced c`.
2. For every `A : DCircCat D` and `s : Global.MmodKum D A` whose image in `F_mod` has all local
   absolute values `≤ 1`, every prime `p`, every `ι : F_mod^× →* unitsOneBar p` and every
   automorphism `φ` of `OxMuBar p`: the class of `ι(kumFmod A s)` in `OxMuBar p` is `1` and is fixed by
   `φ`.
3. `Kappa.Genuine.Thm311iiidKappa D (Kappa.Genuine.prRat D)`: the κ-coric part of (d) at `V^non`.
4. For every `v ∈ V^bad` and every proof `hY` of `MonoTheta.ThetaYddCompatV hv`:
   `Kummer.Thm311iiicV hv hY ∧ Kummer.FrobRowV hv hY ∧ Kummer.Thm311iiicTorsV hv hY`, a part of (c)
   for WP-iii3's `lim_N` theta monoids, with WP-FROB's Frobenius-like row (MR14's theta level units and
   their Kummer map onto `∞Ψ_env`) and WP-GAP2's torsion and `×μ` parts (`∞Ψ^μ_env = kumV(μ(K_v))`,
   `O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env` through `kumXmuV`) and, as `… ∧ Kummer.Thm311iiicCnsV hv hY`,
   WP-GAP3's Kummer map `∞Ψ^{×μ}_env → O^{×μ}(G_v)` (injective, image the lattice of `G_v`) and, as
   `… ∧ Kummer.Thm311iiicLimV hv hY`, WP-GAPJ's system over the levels `J_L = aug⁻¹(G_L)` (`L/K_v`
   finite): `∞Ψ^μ_env(J_L) = kum_L(μ(L))` at every level and `lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)`, all roots of unity and, as
   `… ∧ Kummer.Thm311iiicXmuLimV hv hY`, WP-GAP4's `×μ`-parts over the same levels with an isomorphism
   `lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}(G_v)` extending WP-GAP3's `κ`,
   and, as `… ∧ Kummer.Thm311iiicCycV hv hY` (WP-CYCR), the implication
   `NikolovSegalLCSClosed.{0} → TempSlimPiX (X̲_v) → DeltaXTwoGenEtV D v → ∀ N ≥ 1,
   MonoTheta.EtThCor219Cyc hv N (MonoTheta.thetaClassV hv N hY)` (cyclotomic rigidity at the theta class,
   [EtTh] Cor 2.19 (i); vacuous if an antecedent fails; the third antecedent is not verbatim published;
   the conclusion is weaker than Cor 2.19 (i): `EtThCor219Cyc` identifies the algorithm's relation `IsCyc`
   with `s^alg(l) ↦ x(l)⁻¹` but does not assert an isomorphism of cyclotomes (at `x = η̈^Θ` it is `ℓ` times
   an isomorphism: not one for `ℓ ∣ N`; bijectivity not stated for `ℓ ∤ N` either).
   **`ThetaYddCompatV`
   is an antecedent inside the statement**; it is proved (`MonoTheta.thetaYddCompatV`), so
   `hY` can be discharged and the conjunct is not vacuous.

**How much this asserts.** Several conjuncts hold by construction or by definition: (i).1; the
fullness in (i).2, (i).3 and (iii).1; (iii).3's compatibility with the horizontal arrows (by
construction); in (iii).4, (av) partly by definition, `κ(Θ_F) = ∞θ_env` (WP-FROB, by definition), the last `α∘φ` clause (formal by definition of
`×μ`) and `n,◦R ⥲ n+1,◦R` (the identity, by construction); (ii).1; (ii).11; the surjectivity half of (ii).14. The
Frobenius-like sides of (ii), (iii) are the same for every vertex. §1, §2 and the docstrings of
`Thm311.lean` say which is which. A checker should read `thm311` as "these definitions and their
stated properties exist and are consistent under `Phase1Hyp D`", **not** as IUT III, Theorem 3.11.
(WP-GAP, #158: (i).4 is proved content — the theta class of the genuine `Π_v` against the Gaussian
element of `Ψ⊥_LGP` — but its right-hand side `gaussValPiV` is a definition built from `D.qroot`.
`Phase1Hyp` is unchanged; the remaining gaps of the conclusion are ranked in `Plans/MR30Phase1.md` §6.x.
`Plans/Phase1Closure.md` was regenerated at edc5c01: 19 debts reached, 86 not reached; axioms unchanged. It was regenerated again at b0184948 (after #165, #166): 43 reached, 63 not reached, see §6.2.)
(WP-GAP2, #160: (iii).4 gained proved content — `∞Ψ^μ_env = kumV(μ(K_v))` and the kernel of `kumXmuV`
is `μ(K_v)`, both from WP-F2's `infPsiTors_eq'` and WP-KUMINJ's `kumV_injective`. The two isomorphisms
`μ(K_v) ≃* ∞Ψ^μ_env`, `O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env` are formal given these. This is (bv) of Thm. 2.2 (ii)
**only at the level `J = Π_v`**: the paper's `Πμ ⊗ Q/Z ⥲ ∞Ψ^μ_env` lives on the direct limit over `J`
(all roots of unity), which is not formed. No new debt; `Phase1Hyp` unchanged. The regeneration at edc5c01 confirms the same 19 reached debts (the new proof uses only
`h.1.pivCountable`, `h.1.pivGalSurj`, already used by (iii).4).)
(WP-GAP3, #162: (iii).4 gained the comparison with `Ψ^ss_cns(†D⊢_△)^{×μ}_v = O^{×μ}(G_v)` at `J = Π_v`:
a map `κ : ∞Ψ^{×μ}_env → O^{×μ}(G_v)`, `κ (kumXmuV a) = kumUnits v [ι a]` (by definition; this determines
`κ`), proved injective and with image exactly `latticeG G_v ⊤` (the image of `O^×(G_v)`, built from `G_v`
alone; content: WP-GAP2's kernel and WP-A1's local class field theory with Galois descent); the
`G_v`-invariance of the image is formal. Built through `K_v` and `ι`, not group-theoretically from
`Π_v ↠ G_v`; onto the lattice only (no direct limit over `J`); one map, not the poly-isomorphism. No new
debt; `Phase1Hyp` unchanged; same inputs `h.1.pivCountable`, `h.1.pivGalSurj`, so the reached debts of
`Plans/Phase1Closure.md` are unchanged (regenerated at edc5c01: the same 19 reached).)
(WP-GAPJ, #164: (iii).4 gained the direct limit over `J` on torsion, i.e. (bv) of Thm. 2.2 (ii) beyond
`J = Π_v`: WP-iii3's construction is formed generically at the levels `J_L = aug⁻¹(G_L)` (`L/K_v` finite in
`Ω`; `MonoTheta/KummerLevel.lean`), with restriction maps; proved: `∞Ψ^μ_env(J_L) = kum_L(μ(L))` with `kum_L`
injective at every level, compatibility of the restrictions with the Kummer classes, and
`lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)` (Mathlib `DirectLimit`; all roots of unity; the class of `kum_L ζ` goes to `ζ`).
Not: all open `J` (only the `J_L`), `Πμ ⊗ Q/Z` (the source is `μ(Ω)`; no cyclotomic rigidity), the limit of the
whole `∞Ψ_env` or of its `×μ`-part, nor the extension of WP-GAP3's `κ` onto `O^{×μ}(G_v)`. No new debt;
`Phase1Hyp` unchanged; same inputs `h.1.pivCountable`, `h.1.pivGalSurj`, so the reached debts of
`Plans/Phase1Closure.md` are unchanged (regenerated at edc5c01: the same 19 reached; only the `max` of `Phase1Hyp` rose, 32 → 33).)
(WP-GAP4, #165: (iii).4 gained the `×μ`-parts over the direct limit over the levels `J_L`, and WP-GAP3's `κ`
extended to an **isomorphism** onto `O^{×μ}(G_v)`: at every level the `×μ`-Kummer map `O^×_L → ∞Ψ^{×μ}_env(J_L)`
is surjective with kernel `μ(L)` (proved), and for a chosen `τ : k̄ ≅ \bar{ℚ}_p` extending `ι` there is
`Λ : lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}(G_v)` (proved bijective; its value on `[kumXmuL a]` is `[τ a]` under
`oxMuGalEquiv`, by definition) which agrees with `κ` on the restrictions of `∞Ψ^{×μ}_env` (proved). Content:
integrality over `O_{K_v}` vs. spectral norm `≤ 1`, and local class field theory (WP-A1). Not: all open `J`;
not group-theoretic (through the fields `L`, `τ`, `ι`); one isomorphism (depending on `τ`), not the
poly-isomorphism; not the theta part of the limit. No new debt; `Phase1Hyp` unchanged; same inputs
`h.1.pivCountable`, `h.1.pivGalSurj`, so #165 itself reaches no new debt; the
regeneration at b0184948 (after #165 and #166) shows 24 further reached rows, all from #166 (§6.2).)
(WP-CYCR, #166: (iii).4 gained the cyclotomic rigidity at the theta class, `Kummer.Thm311iiicCycV`, as an
**implication** from `NikolovSegalLCSClosed.{0}`, `TempSlimPiX` at `X̲_v` and `DeltaXTwoGenEtV D v` to
`EtThCor219Cyc hv N (thetaClassV hv N hY)` for every `N ≥ 1`; proved from `h.1.pivCountable`,
`h.1.pivGalSurj` by WP-DOV's `etThCor219Cyc_thetaClassV_of_pi` (a pass-through). `Phase1Hyp` unchanged; the
three antecedents are bundled separately as `Phase1HypCyc D` (§3.1a; `thm311_cyc` is the unconditional form
under `Phase1Hyp D ∧ Phase1HypCyc D`). The closure report was regenerated at b0184948 (§6.2): the four
identifiers `NikolovSegalLCSClosed`, `TempSlimPiX`, `DeltaXTwoGenEtV`, `EtThCor219Cyc` appear
in the statement closure of `thm311` (as antecedents and conclusion of a conjunct, not as hypotheses).
Not done: an upgrade of WP-GAPJ's `μ(Ω)` to `Πμ ⊗ Q/Z` (model caveat: at `η̈^Θ` itself the pairing
`l·Δ_Θ ⊗ ℤ/N → μ_N` is `ℓ` times an isomorphism; the surjectivity of the pairing and the compatibility over
`N` are not formalised).)
(WP-DV, #177: (iii).4 gained (dv) at finite level, `Kummer.Thm311iiicDvV`: for every level `j`, a
homomorphic zero-labelled evaluation section `Fix(T) →* Π_Ÿ̲ ⊆ Π_v` of `augV` over a point of a finite
extension of `K_v`, along which the normalised theta `∞θ_env·kumV(Θ̈(i))^{−1}` restricts to `1` at
level `j + 1`, and the unique decomposition `x = kumV(a)·θ°^k` (`a ∈ μ(K_v)`) of `⟨θ°⟩·∞Ψ^μ_env`, whose
torsion part has the same restriction. Proved from `h.1.pivCountable`, `h.1.pivGalSurj`; `Phase1Hyp`
unchanged; no debt. Not: the limit over `N`, conjugacy-independence, `θ° ∈ ∞Ψ_env`.)
(WP-DV2, #178: (iii).4 gained `Kummer.Thm311iiicDv2V`: `Θ̈(i)` is a unit (`‖Θ̈(i)‖ = 1`, proved), so
`θ° ∈ ∞Ψ_env` and `⟨θ°⟩·∞Ψ^μ_env ⊆ ∞Ψ_env`; `θ°` is compatible in `N`; for every finite set of levels one
section along which `θ°` restricts to `1` at all of them; the restriction is invariant under conjugating
the section by `δ ∈ Π_Ÿ̲` with `augV δ = 1`. Same inputs; `Phase1Hyp` unchanged; no debt. Not: the limit
over `N`, `Δ^±_v`-conjugacy beyond `ker(augV) ∩ Π_Ÿ̲`, independence of the choices, all of `G_{K_v}`.)
(WP-GAP5: (ii) gained a 17th conjunct, Prop. 3.9 (iv)(b) for packets of every capsule and **every Borel
region in coordinates**, `Kummer.thm311_ii_a_packetLogLinkBorel`: for every `ℚ_p`-linear
`Φ : K_v^σ ≅ ⊗_t K_{c t}` and every Borel set `B` of `σ`-tuples of deep units of `K_v`, the regions `Φ(Log B)`
and `Φ(B)` have equal packet log-volumes (proved; WP-P39b had only `B = ∏ A_i`). Content: a coordinatewise
isometry of balls preserves the product Haar measure of every Borel subset (not a formal consequence of the
rectangle case). It holds for every `F`-prime-strip alike (the `V^non` log-link does not depend on the strip,
by definition), so it does not distinguish the vertices of a column; `Φ` is quantified, not canonical; regions
meeting the non-deep units, `R^ss` and `V^arc` are not covered. No new debt; `Phase1Hyp` unchanged; the proof
uses no conjunct of `Phase1Hyp`, so the reached debts of `Plans/Phase1Closure.md` are unchanged (regenerated at
95ad194c, after #167: the same 43 reached, 63 not reached; only the declaration counts of §2 of the report rose).)
(WP-GAP6: (ii) gained an 18th conjunct, `Kummer.ArcUpperSemiArc D n`, the surjections "↠" of (Ind3) at `V^arc`
(Prop. 3.5 (ii)(b)), proved with no input from `Phase1Hyp`. What it asserts: the archimedean log-link read in
`ℂ` is `exp` (the universal covering of Def. 1.1 (ii)), and its `m′`-th iterate, as a correspondence that only
concerns units, maps a subset of the closed ball of radius `π` **onto** the units on which it is defined; these
units are the whole circle for `m′ = 1`, `{exp(±i)}` for `m′ = 2` and **none** for `m′ ≥ 3` (so the paper's
clause has content only for `m′ = 1, 2`); and (1), (2) of Prop. 3.5 (ii)(b) in the coordinates of the genuine
archimedean packets (a tensor-norm computation). What it does not assert: the iterates are not built from the
vertical arrows of the lattice, the Kummer isomorphism from the `F`-strips to the packets at `V^arc` is not
constructed, nothing distinguishes the vertices. No new debt; `Phase1Hyp` unchanged; reached debts of
`Plans/Phase1Closure.md` expected unchanged (confirmed by the regeneration at 22117d6c: the same 43 reached).)
(WP-GAP7: (i) gained a 5th conjunct, `Kummer.PsiLGPActV j c`, the multiplicative action of `Ψ⊥_LGP` of datum
(b), proved with no input from `Phase1Hyp`. How much this asserts: the action itself is a definition (inverse
Kummer map, then the factor labelled `j+1` of the model summand `⊗_t K_{c t}`; this is the paper's "regard via
the natural poly-isomorphisms as a subset equipped with a multiplicative action"). What is asserted about it
and proved: it is faithful; the Gaussian element `γ` moves every region of positive finite measure by exactly
`−(j+1)²·ord_p(q_v)·log p` in normalised log-volume, with `ord_p(q_v) > 0`, and the roots of unity by `0`; the
units of `Ψ⊥_LGP` are exactly the elements preserving `(R_I)^∼`. What it does not assert: the action on the
mono-analytic packets of `D⊢`-strips (the raw output's packets are identified with the model summands only
through chosen identifications, WP-A3), the log-shell integral structure, (Ind2)-equivariance, anything about
`Ψ⊥_LGP` computed from `Π_v` (`γ` is still defined from `D.qroot`). No new debt; `Phase1Hyp` unchanged; no
debts.txt count changed; reached debts of `Plans/Phase1Closure.md` unchanged (confirmed by the regeneration at 22117d6c: the same 43 reached).)
(#171–#174, WP-NV, WP-TAE, WP-RMV, WP-NVW: no change to `Thm311.lean`'s conjuncts or to `Phase1Hyp`. They add the non-vacuity theorems `exists_phase1Hyp`, `exists_phase1Hyp'` and nine lines to `scripts/debts.txt`, none reached by `thm311`. The regeneration at 22117d6c: 43 reached, 72 not reached, the reached set unchanged; only the `max` column of the reached rows and the declaration counts rose.)

### 6.2 Closure report (`Plans/Phase1Closure.md`)

`scripts/phase1_closure.sh` runs `scripts/Phase1Closure.lean` and regenerates `Plans/Phase1Closure.md`.
It computes two dependency closures of `thm311`. The *statement closure* follows types and the bodies
of definitions. The *full closure* also follows proofs. Third-party roots (Lean core, Mathlib, …) are
counted but not expanded.

Result on `main` at 22117d6c (regenerated 2027-01-02 after #169–#174; **43 reached / 72 not reached**, 43 + 72 = 115 = the non-comment lines of `scripts/debts.txt`). **Changes since the report at 95ad194c** (43 reached / 63 not reached of 106 lines): the reached rows are the same 43. Nine lines were added to `scripts/debts.txt` and none is reached: `PointBlowUpHProj` (WP-RMV), `TempFinIndexOpen` (WP-TAE), and WP-NV's `NFGaloisVeryElastic`, `CompletionAbsGaloisTFG`, `ModelAbsAnab138`, `ModelTempAutExtends`, `ModelRegularModel`, `ModelResolveIndet`, plus `ModelTempProfCompletion` (WP-TAE). They are inputs of the non-vacuity theorems, not of `thm311`. Only the `max` column of reached rows and the sizes changed (`Phase1Hyp` 49 → 66, `Phase1StripHyp` 57 → 61, `hDGC` 467 → 478, `hEl` 158 → 171, …). **Changes at the report of 95ad194c** (regenerated 2027-01-01 after #165, #166, #167; 43 reached / 63 not reached, 43 + 63 = 106 lines). **Changes since the report at edc5c01** (19 reached / 86 not reached of 105 lines): 24 lines of `scripts/debts.txt` are newly reached. `Phase1Hyp` did not change, and none of the 24 is a hypothesis of `thm311`; `Phase1HypCyc` itself is **not reached** (it is the hypothesis of `thm311_cyc`, not of `thm311`; §3.2 of the report). The 24 (§3.1 of the report), by how they are reached:
Note (2027-01-02): #175 (after 22117d6) added two debts lines, `AndreFinIndexOpen` and `ModelAndreProfCompletion`, not reached by thm311 (they feed only the NonVacuity theorems); the next regeneration will list them. The counts 43 / 72 above are unchanged and refer to 22117d6.
  - **in the statement of `thm311`, only as antecedents or conclusion of the conjunct `Kummer.Thm311iiicCycV`** ("in the statement" = yes): `EtThCor219Cyc` (the conclusion, for every `N ≥ 1`, at `thetaClassV hv N hY`), `NikolovSegalLCSClosed`, `TempSlimPiX`, `DeltaXTwoGenEtV` (the three antecedents; the third is not verbatim published). Not assumed: if an antecedent fails the conjunct is vacuous;
  - **reached in proofs only** ("in the statement" = no; not assumed, not in the statement closure): `CoverCommGen`, `ThetaCommGenV`, `CoverCommTemp`, `ThetaCommTempV`, `CoverCommRelClosed`, `TempCommRelClosedV`, `CoverVertexOpen`, `TempVertexOpenV`, `CoverVertexAbOpen`, `VertexAbOpenV`, `CoverVertexLineOpen`, `VertexLineOpenV`, `CoverLineLevels`, `LineLevelsV`, `CoverDivLine`, `DivLineV`, `CoverDivLineAt`, `DivLineAtV`, `DivLineGenV`, `DivLineOrdV`. These are inputs of the proof `Kummer.thm311iiicCycV`, a pass-through of WP-DOV's `MonoTheta.etThCor219Cyc_thetaClassV_of_pi`; `thm311` reaches that proof only through the `Thm311iiicCycV` conjunct (#166), which is why they were not reached at edc5c01. (The report does not separate proof uses by conjunct; this attribution is by the commit that added the conjunct, not by a separate closure run.) #165 (WP-GAP4) reaches no new debt.

  The 19 rows reached at edc5c01 are unchanged; the paragraph below is the history up to edc5c01 (then 19 reached / 86 not reached of the 105 lines of `scripts/debts.txt`; the reached set is the same as in the regeneration at 467fa4a; WP-GAP #158, WP-GAP2 #160, WP-GAP3 #162, WP-GAPJ #164, WP-DLA/DLG/DLO #155, #157, #159, WP-DOV #161 changed no row of §3.1, only the counts below; the new `Thm311iiicLimV` (#164) changed only the `max` of `Phase1Hyp`, 32 → 33). **Changes since the report at 5481a02:** the reached set of `thm311` changed at that time. `Phase1StripHyp` and `Phase1Hyp` changed (WP-PMC, WP-PMC2, WP-SGF, WP-MFT, WP-SSN, WP-HJ): `PivEtaleCountable` is replaced as a reached row by `PivAbsGaloisTFG`, `AbsGaloisTFG`, `SmoothCurvePi1TFG` (#151); `PivModelsCountable` by `ElimIndetBlowUp`, `PointBlowUpModel` (#154); `SteinFactorisationAffine` is a new row (#148). `PivModelFibreTrans` is no longer a row (proved, no longer a line of `scripts/debts.txt`); `ModelFibreTrans`, `ModelFibreTransOI` are still reached, but only in proofs (not in the statement closure, not assumed). `CanLift27ArithNonCM` is no longer reached; `CanLift27ArithNonCMAlgClosed` replaces it (#150). The new lines `CoverVertexAbOpen`, `VertexAbOpenV`, `DeltaXTwoGenEtV`, `CoverVertexLineOpen`, `VertexLineOpenV`, `CoverLineLevels`, `LineLevelsV`, `CoverDivLine`, `DivLineV`, `CoverDivLineAt`, `DivLineAtV` are not reached. `DecompOrdV` is proved (WP-DOV, #161) and no longer a line of `scripts/debts.txt`; `DivLineOrdV`, `DivLineGenV`, `DivLineAtV` (still lines, not reached) now follow from `PivCountable` and `PivGalSurj`. 19 identifiers of `scripts/debts.txt` are reached (§3.1 of the report). §6.1 was compared with `Input.lean` and `Thm311.lean` at edc5c01 (`Phase1Hyp`, `Phase1StripHyp`, `Thm311i`, `Thm311ii`, `Thm311iii`); it lists all conjuncts of (i), (ii), (iii), including `PsiGaussFromPiV`, `Thm311iiicTorsV`, `Thm311iiicCnsV`, `Thm311iiicLimV` (as of edc5c01); at b0184948 it also lists `Thm311iiicXmuLimV`, `Thm311iiicCycV` and the separate `Phase1HypCyc`, `thm311_cyc`, checked against `Thm311.lean` and `Input.lean` (`Input.lean` is unchanged since edc5c01). At 95ad194c (after #167) §6.1 was checked again against `Thm311.lean` and `Input.lean`: it lists all 17 conjuncts of (ii) (the 17th, `Kummer.thm311_ii_a_packetLogLinkBorel`, is new), all four conjuncts of (iii) and all seven parts of (iii).4 (`Thm311iiicV`, `FrobRowV`, `Thm311iiicTorsV`, `Thm311iiicCnsV`, `Thm311iiicLimV`, `Thm311iiicXmuLimV`, `Thm311iiicCycV`), the four conjuncts of (i) including `PsiGaussFromPiV`, and the separate `Phase1HypCyc`, `thm311_cyc`; the hypothesis paragraph matches `Phase1Hyp` and `Phase1StripHyp` (`Input.lean` unchanged). At 5b1d5b9f (after #169, WP-GAP6) §6.1 was checked again against `Thm311.lean` and `Input.lean`: the list of (ii) now has eighteen conjuncts, the 18th being `Kummer.ArcUpperSemiArc D n` ((ii).18), and the hypothesis paragraph still matches `Input.lean` (unchanged). Report regenerated at 95ad194c; no debt change since (#169 adds no debt, so the 43 reached / 63 not reached and the sizes of the report stay valid). *History, from the regeneration at 5481a02 (against the report at 57c6804):* `GalFibreSurj` and `PivGalSurj` (WP-GFSOI, #139) are no longer rows of §3.1; `PivGalSurj D v` is now proved from `PivModelFibreTrans` (#139). `GalFibreSurj` and `PivGalSurjO` are now in §3.2 (not reached). `TempDenseV` is no longer a line of `scripts/debts.txt`; `CoverCommRelClosed`, `TempCommRelClosedV`, `CoverVertexOpen`, `TempVertexOpenV` (#141) are new, not reached. *Earlier history:* the debts `PivCountable`, `ThetaYddCompat`, `ThetaYddCompatV` are no longer lines of `scripts/debts.txt` (proved, #118, #127). `PivLevelCofinal` (which replaced `PivCountable`) is proved (#129) and no longer a line of `scripts/debts.txt`. `DeltaXFinGenV` is proved (#134) and no longer a line; the lines `PivAbsGaloisTFG`, `AbsGaloisTFG`, `SmoothCurvePi1TFG` (#132, #134) were not reached until WP-PMC.

- **Foundations:** `propext`, `Classical.choice`, `Quot.sound` (as in §5).
- **Size:** 10547 declarations in the statement closure, 98777 in the full closure. Of the full
  closure, 18037 are in `Iut` and 24967 in Mathlib. The rest are in the lana-agents dependencies; the
  largest are `Oka` 14875, `CurvesJacobian` 13673 and `TemperedFundamentalGroups` 12378.
- **Debts reached** (`Plans/Phase1Closure.md` §3.1). The script matches each identifier of
  `scripts/debts.txt` against declaration names and binder names. Since `thm311` has the single
  hypothesis `h : Phase1Hyp D`, each hit is one of the following:
  - **assumed, through `Phase1Hyp`:** `Phase1Hyp`, `Phase1StripHyp`, `DeltaCharacteristic`,
    `PivAbsGaloisTFG`, `SmoothCurvePi1TFG` (WP-PMC; they replace `PivEtaleCountable`), `PivRegularModel`,
    `PivResolveIndet`, `ElimIndetBlowUp`, `PointBlowUpModel` (WP-PMC2; they replace `PivModelsCountable`),
    `SteinFactorisationAffine` (WP-SGF), `hEl`,
    `hDGC` (the `Phase1Hyp.hEl`, `Phase1Hyp.hDGC` projections and 11 / 325 lemmas with binders of
    these names, all fed from `h`), `CanLift27ArithNonCMAlgClosed` (since WP-HJ; before, `CanLift27ArithNonCM`);
  - **reached through `PivAbsGaloisTFG`, not assumed:** `AbsGaloisTFG` (`PivAbsGaloisTFG D v` is
    `AbsGaloisTFG (Kv D v)`); it is not itself a conjunct of `Phase1Hyp`;
  - **reached in proofs only, not assumed:** `ModelFibreTrans`, `ModelFibreTransOI` (WP-GFSOI, #139; reached through proofs of derived statements (`PivModelFibreTrans` from `SteinFactorisationAffine`); not in the statement closure);
  - **an antecedent inside the statement, not a debt:** `ThetaYddCompatV` in (iii).4 (unfolding to
    `CoordChange.ThetaYddCompat`). Proved (`thetaYddCompatV`, WP-YDD, #127), not assumed; it is no longer a
    line of `scripts/debts.txt`, hence no row of §3.1; the conjunct is not vacuous at `v`;
  - **a defining condition of the data:** `IsThetaRootModel`, a field of `InitialThetaData`
    (`Cor312/ThetaData/Basic.lean`; [EtTh] Def 2.5 (i) in the record model, ROADMAP shell #37). It
    is not a hypothesis of `thm311`; it is part of what `D` is. **WP-ITR (PR #136):** no proof uses it (the
    genuine `Π_v` needs only `M ≤ E[ℓ]`). Its genuine-π₁ content, the first clause of [EtTh] Def 2.5 (i), is
    now stated on the genuine tempered groups as `ThetaRootTempV` (`Π^tp_Y ≤ ι(Π^tp_X̲_v)`, `MonoTheta/ThetaRootV.lean`).
    `thetaRootTempV_of` reduces it, via MR14's proved `zM`, to `CoverEtaleV` and `ThetaRootFieldV`.
    **WP-CEV (PR #137):** `CoverEtaleV` is proved (`coverEtaleV`). **WP-TRF (PR #138):** `ThetaRootFieldV` is
    proved (`thetaRootFieldV`, an instance of `CoordChange.thetaRootField_of`, from `isThetaRootModel_Xv`, no named
    hypothesis), hence `ThetaRootTempV` is **proved** (`thetaRootTempV`): the record-model condition implies the
    genuine first clause. It cannot replace `IsThetaRootModel` in `D`: the converse is not proved, and the field
    sits below the tempered groups in the import graph. The second clause ({±1}-structure)
    is not formalised. None of these is in the statement or proof closure of `thm311`, and `IsThetaRootModel`
    stays reached;
  - **proved, in proofs only:** `KummerLift` (`kummerLift`, from `DeltaCharacteristic` and
    `PiToGQuotient`) and `TempRecon` (`tempRecon_of_countable`, from `PivCountable`). Neither is in
    the statement closure.

  At `main` 22117d6c, the remaining 72 identifiers of `scripts/debts.txt` (the count at that sha; later additions to the file change it) are not reached (§3.2 there). These include
  `Cor53iv`, `TauLift`, the `FieldLift*` and `Local*Conj*` families, `ThetaAutLift`,
  `Phase1HypCyc`, `EtThThm16*`, `LatticeUniformization` and `WeierstrassAnalyticIso`.
- **Model layer** (`Plans/Phase1Closure.md` §4). From the tier-`model` prefixes the full closure
  uses only:
  - `Iut.LogLink.embFin`, `Iut.LogLink.logEquiv` (`LogLink/Global.lean`, `LogLink/Galois.lean`;
    the embedding `F_mod → K_v` and a logarithm isomorphism, both in the statement of (ii));
  - `Iut.ThetaLink.gaussGen` and `Iut.EtaleTheta.lgpValue` (the values `q_v^{j²}` of `Ψ⊥`, (ii).14–16
    and (i)(b'));
  - `Iut.Wall.nC` (`(ℓ - 1)/2`);
  - seven `Iut.Arakelov` definitions around `ArithLineBundle` (through `ModFrob`, (ii).7–8).

  All of these are in the statement closure except `primeNorm`, `finDeg`. No definition of
  `Iut.WallEquiv` is used. The pre-MR30 layers contribute 80 (`Iut.Concrete`: completions, tensor
  packets, log-shells, Haar log-volumes, `D.qroot`), 129 (`Iut.Cor312`: `InitialThetaData` and its
  conditions) and 88 (`Iut.HodgeTheater`: labels, `D^⊚`, `F_mod`, `Elastic.IsVeryElastic`)
  definitions.
- **Shell lint of the closure** (`Plans/Phase1Closure.md` §5). No allowlist entry tagged `shell`,
  `statement` or `new` has its structure in the full closure. 402 entries tagged `baseline` do, all
  in lana-agents dependencies (`TemperedFundamentalGroups`/`SemistableReduction`, `OrbicurveCores`,
  `Pi1`, `PadicField`, `TateCurvesTheta`, `Uniformization`, …), none in `Iut`. Since `thm311` has no
  hypothesis besides `h`, every structure of these whose fields are read is constructed inside the
  closure, not an open input: the fields of `D` and of the quantified hypotheses (`Phase1Hyp D`, the
  proof `hY` of `ThetaYddCompatV`) are given, not constructed. They remain unclassified (MR0 baseline).

### 6.3 The theta-pilot objects of `thm311` and `thetaPilotOn` (ROADMAP shell #40)

`InitialThetaData.thetaPilotOn` (`Concrete/ThetaRegion.lean`) is the hand-built theta-pilot region of the
Corollary 3.12 track. `thm311` contains **no theta-pilot region** and no statement about the possible
images of a Θ-pilot object under `alg`. Its theta objects are:
- the splitting monoids `Ψ⊥_FLGP = PsiLGP.perpUnits v = μ_{2l} · (q_v^{j²})_j^ℕ` and
  `Ψ⊥_LGP = PsiLGP.psiLGP v` of (ii).14–16;
- their positions (b') in the packets of the raw output (`Raw.splitPosRun`, inside `raw D` of (i));
- the `lim_N` theta monoids of (iii).4.

So shell #40's check ("the possible images of the constructed Θ-pilot under `alg` lie in
`thetaPilotOn`") **cannot be stated yet**. `Iut/Multiradial/ThetaPilotCompare.lean` proves what can be
compared: both sides use the same theta values, placed in the same tensor factors.

- `PsiLGP.coe_gaussUnit_eq_qroot` (by definition): the generator of `Ψ⊥` at index `i` is
  `q_v^{(i+1)²}`, with `q_v = D.qroot (D.V.sectFin v)`.
- `scaleEltAt_eq_incl_gaussUnit` (by definition): `thetaPilotOn` scales the summand of a tuple
  `c = (v_l)_l` by an element. That element is the inclusion `1 ⊗ ⋯ ⊗ γ_i(v_l) ⊗ ⋯ ⊗ 1` (factor `l`,
  capsule `i`) of the generator `γ_i(v_l) = PsiLGP.gaussUnit v_l i` of `Ψ⊥`. Reason:
  `placeSect = D.V.sectFin`, and both sides use `D.qroot`.
- `thetaFiniteOn_eq_gaussUnit`: the finite components of `thetaPilotOn`, rewritten with it:
  `⋃_{φ ∈ indAut} φ(⋃_{l ∈ S} incl_l(γ_i(v_l)) · ⊗_l 𝓘_{v_l})`.
- `Raw.packetProj_modelSplitEmb_self`, `_of_ne` (proved): the position (b') `1 ⊗ ⋯ ⊗ (y at w) ⊗ ⋯ ⊗ 1`
  (factor `t`) projects to the summand `⊗_u K_{c u}` of a tuple `c` as
  `LocalConstruct.incl … t … y` if `c t = w`, and as `0` otherwise.
- `Raw.packetProj_splitPos_gauss`: for the generator of `Ψ⊥(c t)` at capsule `j ≥ 1` (`ζ = 1`, `N = 1`),
  this projection is `1 ⊗ ⋯ ⊗ q_{c t}^{j²} ⊗ ⋯ ⊗ 1`. That is the element by which `thetaPilotOn` scales
  `⊗_u 𝓘_{c u}` at the label `t` (concrete capsule `j - 1`).

**Not identified.**
- *Indexing.* The summands of `thetaPilotOn` are indexed by tuples on the labels
  `InitialThetaData.Lab` of the standard procession; those of the raw output by `Fin (j + 1)`. The
  comparison is made factor by factor, not region by region.
- *Saturation.* `thetaPilotOn` takes the union over every `ℤ_p`-linear automorphism of the
  log-shells (`indAut`, a deliberate enlargement of `Ism`) and over the labels `S` (Ind1). It scales
  the log-shells (Ind3). In `thm311` the region of the output is the whole log-shell ((ii).1). The
  positions (b') have no (Ind2)-saturation and no multiplicative action.
- *Source of `q_v^{j²}`.* On both sides it is the field-side value `D.qroot`, not computed from the
  theta class of `Π_v` (`Multiradial/PsiLGP.lean`).

---

## WP-ARC2 (PR #98, 2026-12-26): archimedean places, continued

Not used by `thm311` except through the new raw component `Raw.arcNvolF` (which changes the type of
`raw D` and the tuple `run D`, not any conjunct). New results, with their inputs:

- `Theater/FCircLocArc.lean`: `F^⊚|_v ≅ F_v` at `v ∈ V^arc` (`fCircLocArcIso`), under
  `LatticeUniformization` and the new published debt `WeierstrassAnalyticIso` (Silverman AEC VI
  Prop 3.6 (b); plan §3.1 row 22). The Aut-holomorphic space is computed from `E_F ⊗ F̄` and `ι`; the
  Frobenioid part is `C_v` by definition; the Kummer compatibility holds by construction.
- `Theater/NFBridgePsiArc.lean`: `ψ^NF` at `V^arc` is the full poly-isomorphism onto `F^⊚|_v` (by
  definition), nonempty, and bijective onto the `D`-parts (Cor 5.3 (ii) at `V^arc`, proved). `HT` has no
  archimedean `D-NF`-arrow, so no lying-over condition is imposed.
- `LogShell/ArcPacketVol.lean`: archimedean packet log-volumes (IUT III Prop 3.9 (i), (ii) at `∞`);
  scaling law and invariance under the readings proved; normalisation relative to `I` by definition.
- `ModFrob/HaarArc.lean`: `deg_eq_logVol_all`, the degree of an object of `F^⊛_mod` by Haar log-volumes at
  all places (archimedean scalars `[K_v : (F_mod)_v]⁻¹` computed); no hypothesis.

---

## WP-P39 (PR #99, 2026-12-26): Prop 3.9 (iii), (iv) for packets at `V^non`

No named hypothesis, no new debt. `thm311` keeps its hypothesis `Phase1Hyp D`; `Thm311ii` has one more
conjunct (§1.2, `thm311_ii_a_packetLogLink`). New results, with their inputs:

- `ModFrob/HaarModulus.lean`: **`distribHaarChar_adicCompletion`**, the Haar modulus of `K_v`
  (`v.adicCompletion K`, any number field) is Mathlib's normalised `‖·‖_v`. Hence `c_v = 1`
  (`cV_eq_one`) and `deg_eq_logVol_weight`: the degree of an object of `F^⊛_mod` is
  `Σ_{V^non} weight_v · logVol_v(J_v) + Σ_{V^arc} weight_v · log r_v(J)`, with one normalisation
  (`μ(O_{K_v}) = 1`) and the global weights of `deg`. This replaces the place-by-place scalars
  `weight_v / c_v` of WP-MOD's `deg_eq_logVol`. Inputs: Mathlib only (`exists_valuation_sub_lt_of_integer`,
  density of `K` in `K_v`, `Ideal.absNorm`).
- `LogShell/PacketHaar.lean`: for any `ℚ_p`-algebra isomorphism `E : L ≅ ⊗_t K_{c t}` of an ultrametric
  proper field onto a concrete packet, `E(O_L) = (R_I)^∼` and `componentVol (E S) = logVol_L(S) / [L : ℚ_p]`.
  Such an `E` exists for the one-label packets (`oneFactorEquiv`; D-level `Kummer.capsuleEquiv`).
  Corollary: `‖p‖_v = p^{-[K_v : ℚ_p]}` (`norm_prime_eq`). So WP-A3's packet normalisation and the Haar
  log-volume of WP-MOD differ by the factor `[K_v : ℚ_p]⁻¹` on one-label packets, both normalised by `O_{K_v}`.
- `ModFrob/PacketDeg.lean`: `deg_eq_componentVol`, the degree of an object of `F^⊛_mod` with the packet
  log-volumes: `Σ_{V^non} weight_v · [K_v : ℚ_{p_v}] · componentVol_v(E_v(J_v)) + Σ_{V^arc} weight_v · log r_v(J)`.
  Each `v` carries its own weight; the normalized weights of Rem 3.1.1 over `v ∣ v_ℚ` are not formalised.
- `Kummer/PacketLogLink.lean`: Prop 3.9 (iv)(b) for the one-label coric packets (`packetVol_logLink`),
  and its instance at the vertices of WP-Λ's lattice (`thm311_ii_a_packetLogLink`). It holds for every
  `F`-strip alike (the vertices carry the same model `K_v`). `kumPacket` is the identity on the factors
  **by construction** (WP-ii).

Not done: packets with two or more labels (the log-link is not additive, so it does not act on
`⊗_t K_{c t}`), (iv)(a) for the Frobenioids `F^⊩_LGP`, `F^⊩_lgp` of Prop 3.7 (iii), (iv), and `V^arc`.

---

## WP-P39b (PR #101, 2026-12-26): Prop 3.9 (iv) for packets with several labels, (iv)(a) at `V^non`

No named hypothesis, no new debt. `thm311` keeps its hypothesis `Phase1Hyp D`; `Thm311ii` has three more
conjuncts (§1.2). Mechanism (the paper's, IUT III Rem 3.9.4 (i), (v), `references/iut3.txt` l.6914–7307):
the packet `k_{i_A} = ⊗_α k_{i_α}` is a `k_{i_α}`-algebra and is regarded as a product measure space of copies
of `k_{i_α}`; the log-link compatibility for `R^ss(k_{i_A})` is "the `d_α`-th tensor power" of that for
`R^ss(k_{i_α})`. New results, with their inputs:

- `LogShell/PacketProduct.lean` (generic; inputs: `T` as a finite-dimensional `ℚ_p`-space with Haar measure and
  integral structure, a proper normed field `k` finite over `ℚ_p`, `Φ`; nothing from `D` or IUT): for every
  `ℚ_p`-linear `Φ : k^σ ≅ T`, `μ_T(Φ(∏ A_i)) = κ_Φ ∏ μ_k(A_i)`, `κ_Φ ≠ 0` (`haar_image_pi`, uniqueness of Haar
  measure); `componentVol_image_pi_congr`; `componentVol_image_pi`
  (`componentVol (Φ(∏ A_i)) = componentVol (Φ(O_k^σ)) + Σ_i logVol_k(A_i) / [T : ℚ_p]`);
  `exists_semilinear_coords`; `factorAlgHom`.
- `Kummer/PacketLogLinkMulti.lean`: `packetVol_logLink_multi` (Prop 3.9 (iv)(b), coric packets of every capsule,
  product regions; WP-L's `logLink_prop12_iii_borel` in each coordinate), `packetVol_logLink_multi_eq`,
  `exists_kvCoords` (`K_v`-linear coordinates through the factor `α`, `d = d_α`),
  `thm311_ii_a_packetLogLinkMulti` (in `Thm311ii`). Depends on the strip only through WP-L's `logLinkUnits`,
  which ignores the strip **by definition**: it does not distinguish the vertices.
- `ModFrob/LgpVol.lean`: `LgpAmb D P = ∏_j FrobRlf D P j` (ambient product of Prop 3.7 (v); definition),
  `lgpVol` (average over `j` of global degrees; definition), `RlfObj.deg_eq_of_iso`, `lgpVol_eq_of_iso`,
  `lgpVol_ofIdeals` (content: Prop 3.9 (iii)), `lgpVol_ofIdeals_packet`. The last two facts (`lgpVol_eq_of_iso`, `lgpVol_ofIdeals`) are in `Thm311ii`.

Not done: `R^ss(−)` itself; non-product regions; the `α`-independent `ℚ_p`-variant; `C^⊩_LGP`, `C^⊩_lgp`
(need `C^⊩_gau`, IUT II Cor 4.10); local fractional ideals in `I^ℚ(^{A,α}F_v)`; `V^arc`.

---

## WP-IIID (PR #104, 2026-12-26): the κ-coric part of Theorem 3.11 (iii)(d) at `V^non`

One new named published debt, `AbsTopIIIThm19Rat` (§3.1), then the fifth conjunct of `Phase1Hyp`
(proved and removed by WP-SGA, see the next section). It says that a continuous surjection `π₁^{rat}(C_{F_mod}) = Gal(\bar{L}_C/F_mod(x)) ↠ π₁(C_{F_mod})`
exists and is compatible with the projections to `Gal(F̄/F_mod)` (IUT I Ex 5.1 (i); [AbsTopIII] Thm 1.9
(a), (d), (e); SGA 1 V 8.2). `Thm311iii` now takes `h` and has a third conjunct,
`Kappa.Genuine.Thm311iiidKappa D h.prRat` (§1.3; since WP-SGA `Kappa.Genuine.Thm311iiidKappa D (Kappa.Genuine.prRat D)`). What this conjunct states:

- isomorphisms of `D^⊚`s induce nonempty, functorial poly-isomorphisms `kapPoly` of the genuine pair
  `GalMod D ↷ MInfKappa D`. They are read through identifications with `B(π₁(C̲_K))⁰` and are stable
  under the kernel of `prRat`. Nonemptiness uses `Mmod.allRelated` (from `hEl`, `hDGC`, `hS`, `hj`) and
  the surjectivity of `prRat`.
- the elements of `kapPoly` are automorphisms of `M^{∞κ}` and `M^{∞κ×}`.
- the action factors through `π₁^{κ-sol}`.
- the localization poly-morphism `M^{∞κ} → M^{∞κ}_v` is stabilized at every `v ∈ V^non`.

What it does not state:

- It is **not** a faithful (iii)(d). The pair is not reconstructed from an abstract `π₁(†D^⊚)`.
- There are no labels `j`, no `V^arc`, no Kummer classes in `lim→_H H¹(H, μ_Ẑ)`, and no evaluation maps of (ii)(c).
- The compatibility with the horizontal arrows holds **by construction**: nothing depends on an
  `F^{⊢×μ}`-prime-strip.

---

## WP-ARC3 (PR #105, 2026-12-26): vertical arrows, `D-NF` arrow and factor `π` at `V^arc`

No new debt. `thm311` keeps its hypothesis `Phase1Hyp D`; the third conjunct of `Thm311i` changes from
WP-ARC's `biCoric ×ˢ biCoricArc` (horizontal arrows only at `V^arc`) to `biCoricAll` (vertical and horizontal
arrows at `V^non` and `V^arc`), §1.1 item 3. New results, with their inputs:

- `Lattice/BiCoricArcVert.lean` (IUT III Thm 1.5 (iii), Thm 3.11 (i) last clause, at `V^arc`).
  `vertArcD L w := (HTLogLink.toD L).1.2 w` (a projection, **by definition**): the automorphism of
  `D_w = E_{Λ_w}` the log-link `L` lies over. `vertArcVdash L w := tmIsoOfConj (ellConj (vertArcD L w) ptE)`:
  IUT I Ex 3.4 (ii) on isomorphisms (`A_{D_w}` read through the identity of `E_{Λ_w}`, as WP-H2c's
  `FArcData.Iso.vdashTM`). **Depends on `L` only through `vertArcD L`**; independent of the point
  (`vertArcVdash_apply`). Proved, no hypothesis: `vertArcVdash_id_or_conj`, `vertArcVdash_ne_tmSq`,
  `vertArc_strictly_smaller` (`tmSq : z ↦ z·|z|`, an automorphism of `(O^▷_ℂ, (0,1])` in `TM⊢`, is induced by
  a horizontal arrow — **by construction** of `horizArc` — and by no vertical arrow; the `D⊢`-level
  archimedean analogue of "strictly smaller" in Thm 1.5 (iii), which the paper states for `F⊢×μ`-strips).
  Under `Phase1StripHyp`: `vertArcVdash_image` (with `vertVdash`: the pairs are the mono-analyticisations of
  all `D`-isomorphisms, from `vertCoric`), `exists_pathAll`, `biCoricAll_eq_univ`, `restrictAll_etalePicture`,
  `biCoricAll_eq_prod`. Not done: the identification of this reading with WP-H2c's object-level
  `DArcComp.toVdash` (chosen point and chart); the `F⊢×μ`-level for the vertical arrows.
- `Theater/NFBridgeArc.lean` (IUT I Ex 4.3 (iii), Def 4.1 (v), Def 5.5 (i)(d) at `V^arc`). `ArcNFMor`
  (morphisms into the localisation `arcLocSpace hU hW ι` of WP-ARC2), `phiNFArcDot := (arcLocSpaceIso hU hW
  ι).symm` (the Weierstrass map; **uses** `LatticeUniformization`, `WeierstrassAnalyticIso`, `E_F ⊗ F̄`, `ι`),
  `phiNFArc := {φ_• ∘ α | α ∈ Aut(D_v)}`, `HT.phiNFArcJ` (composites with all `‡D_{j,v} ≅ D_v`). Proved:
  `HT.psiNFArc_liesOver` (`F ↦ D` maps `ψ^NF_{j,v}` onto `φ^NF_{j,v}`), `HT.psiNFArc_liesOver_unique` (from the
  proved Cor 5.3 (ii) at `V^arc`), `HT.psiNFArc_eq_liesOver`. **Formal:** `phiNFArc_eq_univ`,
  `HT.phiNFArcJ_eq_univ`, so the lying-over condition is vacuous at `V^arc`. **Deviations / not done:** the
  target is the `X_v`-level space, not the orbispace `C(D^⊚, w)` of `C_v` (degree-2 map not formalised); `β ∈
  Aut_ε(D^⊚)` (the other archimedean valuations) is omitted; `HT` still records `φ^NF_j` at `V^non` only.
- `ModFrob/ArcPacketHaar.lean` (IUT III Rem 3.9.1 (ii), Prop 3.9 (i) vs (iii) at `∞`, one label). Generic:
  `toReal_div_image_eq` (ratios of Haar measures are preserved by additive homeomorphisms; uniqueness of Haar
  measure). `packetCoord e : L ≃+ ArcSummand 0`, `x ↦ π⁻¹ · (re, im)(e x)` (the coordinate `z/π` of WP-A2/WP-ARC,
  so `I_v = π · O_{K_v}` is the unit ball); depends only on `e : K_v ≃+ ℂ` (Mathlib's `extensionEmbedding`).
  Proved, no hypothesis: `arcComponentVol_packetCoord` (`= logVol_L(S)/2 − log π`), `isComplex_sectInf`
  (`√−1 ∈ F`), `dArc_eq_two`, `arcComponentVol_Karc`, `arcPacketVol_Karc` (`μ^log_pkt(T) = (1/[F_mod:ℚ]) Σ_v
  (weight_v/[K_v:ℝ]) logVol_v(S_v) − log π`, the scalars of `deg_eq_logVol_all`), `exists_arcRegion`,
  `arcPacketVol_unitBalls` (`⊕_v O_{K_v}` has packet log-volume `−log π`, while `μ^log(I) = 0`). Not done:
  two or more labels (factor `2` of Rem 3.9.1 (ii)(a)); the radial log-volume **(verify)**. Not used by
  `thm311`.

## WP-SGA (PR #107, 2026-12-27): `AbsTopIIIThm19Rat` proved, removed from `Phase1Hyp`

`Phase1Hyp D` is again the conjunction of four named inputs (`Phase1StripHyp`, `hEl`, `hDGC`,
`CanLift27ArithNonCM`). The debts.txt line `AbsTopIIIThm19Rat` is removed.

- **Construction** (`Kappa/RatSurj.lean`, generic; `Kappa/RatSurjMod.lean`, at `D`):
  `prRat D : Gal(\bar{L}_C/F_mod(x)) →* piCmod D` is `genuinePi1HemiEquiv⁻¹ ∘ toPi1 ∘ galLCEquiv`.
  Here `galLCEquiv` is conjugation by a field isomorphism `\bar{L}_C ≃ Ω = K(Ē_mod)^alg`. That
  isomorphism extends `F̄(x) → Ω`, `c ↦ constFmodEquiv⁻¹ c`, `x ↦ x`, and is **a choice**
  (`IsAlgClosure.equiv`). `toPi1` is the quotient map `Gal(Ω/F_mod(x)) ↠ Gal(Ω/F_mod(x)) ⧸ ⟨⟨inertia⟩⟩`
  (curves-jacobian's `hemiData`). `prRat D` depends on `D` only through `F_mod`, `F̄`, `curveMod D.E`
  and the choices `constFmodEquiv`, `omEquiv`.
- **Proved:** `continuous_prRat` and `prRat_surjective` (formal: `galLCEquiv` is an isomorphism of
  topological groups, and the quotient map is continuous and surjective), and `piCmodPr_prRat`
  (`piCmodPr ∘ prRat = coef`, from `galLCEquiv_apply_ι`).
- **Not claimed:** that `prRat D` does not depend on the choice of `omEquiv`. The name
  `AbsTopIIIThm19Rat` is historical: what is proved is the classical surjection, not [AbsTopIII]
  Thm 1.9. The group-theoretic reconstruction from an abstract `π₁(†D^⊚)` is still replaced by
  `Mmod.allRelated`.

## WP-IIIC (PR #108, 2026-12-27): a part of Theorem 3.11 (iii)(c) at `V^bad`

No new debt. `Thm311iii` has a fourth conjunct,
`∀ (v : Vnon D) (hv : v ∈ D.VBad) (hY : MonoTheta.ThetaYddCompatV hv), Kummer.Thm311iiicV hv hY`
(`Kummer/Thm311iiic.lean`; §1.3). `thm311` keeps its hypothesis `Phase1Hyp D`. The proof of the conjunct
uses `PivCountable D v` (proved from `PivLevelCofinal D v`, `pivCountable_of_levelCofinal`, which is proved from the WP-PLC conjuncts)
and the conjunct `PivGalSurj D v`, through WP-F2's `thetaGeomNontriv`.

- **The compatibility hypothesis is inside the statement.** `ThetaYddCompatV hv` is needed for
  `thetaClassV`, hence for every theta object at `V^bad`. It is **proved** (`CoordChange.thetaYddCompat_of`,
  `MonoTheta.thetaYddCompatV`; no longer in scripts/debts.txt), so `hY` can be discharged by
  `thetaYddCompatV hv` and the conjunct is not vacuous. It is not added to `Phase1Hyp`.
- **Inputs used:** `R^bad` depends on `D`, `v` only through the inputs of WP-iii3's `infPsiEnv` (the
  Galois presentation of `Π_v`, `Π_Ÿ̲`, `K_v ⊆ Ω`, chosen `N`-th roots, MR14's chosen theta system pulled
  back along `ι`). Nothing depends on a vertex of the lattice or on an `F⊢×μ`-prime-strip.
- **New, proved:** generic `xmuOfHom`, `xmuOfHom_surjective`, `xmuOfHom_eq_one_of_isOfFinOrder`,
  `perpOf_inf_unitsOf` (`M^⊥ ∩ M^× = M^μ` for `M = U·θ^ℕ` with no positive power of `θ` in `U`); at
  `V^bad`: `kumXmuV` and `kumXmuV_surjective`, `kumXmuV_eq_one_of_isOfFinOrder`,
  `infPsiPerp_inf_infPsiUnits`. Assembled: `thm311iiicV` (with WP-iii3's `thm22_ii_V`, `envTrans` and
  WP-F2's primed lemmas).
- **Formal / by construction:** the compatibility with arbitrary automorphisms of `F⊢×μ_△(D⊢_△)_v`
  (by definition of `×μ`); the independence of the vertex (no vertex argument, not stated).
- **Why it is not a faithful (iii)(c):** the Frobenius-like side (tempered Frobenioids of the Hodge
  theater with a theta function) does not exist; since WP-GAP2 (#160, `Kummer.Thm311iiicTorsV`), the kernel of `kumXmuV` is `μ(K_v)` at `J = Π_v`; the Kummer poly-isomorphism to `Ψ^ss_cns` is still not constructed (since WP-GAP3, #162, `Kummer.Thm311iiicCnsV`: one injective Kummer map `∞Ψ^{×μ}_env → O^{×μ}(G_v)` at `J = Π_v`, image the lattice of `G_v`, built through `K_v`; since WP-GAPJ, #164, `Kummer.Thm311iiicLimV`: the torsion over the direct limit over the levels `J_L = aug⁻¹(G_L)` is all roots of unity, `μ(Ω)`; since WP-GAP4, #165, `Kummer.Thm311iiicXmuLimV`: `κ` extended to an isomorphism `lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}(G_v)`, through the fields and a chosen `τ : k̄ ≅ \bar{ℚ}_p`); the cyclotomic rigidity of the environments is the debt
  `EtThCor219Cyc` (PR #102 open, not used); the lifting of `Aut(Π_v)` to the environments
  (`etThCor218_thetaClassV`) needs the debts `EtThThm16V`, `EtThProp24V`, `TempSlimPiX` (`ThetaYCompatV` is proved) and is
  left out of `thm311`; the theta monoids are not shown to be `Aut(Π_v)`-stable (`ThetaAutLift` allows
  any cocycle of `G_{K_v}`); (bv), (dv), the evaluation maps of (ii)(b), `V^arc` are missing.

## WP-FROB (PR #115, 2026-12-28): the Frobenius-like row of (iii)(c) at `V^bad`

No new debt. The fourth conjunct of `Thm311iii` is now
`∀ v (hv : v ∈ V^bad) (hY : ThetaYddCompatV hv), Kummer.Thm311iiicV hv hY ∧ Kummer.FrobRowV hv hY`
(`Kummer/FrobThetaV.lean`; §1.3). The proof of `FrobRowV` uses `PivCountable D v`, `PivGalSurj D v`
(through WP-F2) like WP-IIIC.

- **Inputs used:** the Frobenius-like side depends on `D`, `v` only through `K_v`, `q_v`, `s_v` and MR14's
  theta system for `E_{q_v} ∖ {O}` chosen by `Classical.choose` (the same choice as for `thetaClassV`); the
  Kummer map uses in addition everything `thetaClassV` uses and `ThetaYddCompatV` (flagged until WP-YDD; proved since, `thetaYddCompatV`).
- **Proved (new content):** `CoordChange.kumFrob_constUnit`: the tempered Kummer class of a constant
  `a ∈ K^×` at a level of the theta system, restricted to `Π^tp_Ÿ` and pulled back along `ι`, is the
  Galois Kummer class `κ_K(a)` pulled back along the augmentation `P → G_K` (from `kummerMap_const`, the
  change of level and `tempToPi_iota`); hence `κ(Ψ_F) = ∞Ψ_env`; generic algebra of `U·θ^ℕ`
  (`Env/LimNKummer.lean`): image, surjectivity, injectivity criterion, splittings.
- **By definition:** `κ(Θ_F) = ∞θ_env` (`kumFrob_thetaFrob`; `infTheta` is built from the same classes).
- **Why it is not a faithful Frobenius-like row:** `Θ_F` is not a theta function of the Hodge theater's
  tempered Frobenioid `tempFrobVF` (which has none); MR14's units are not embedded into `tempFrobVF`'s
  function field; exponents `ℕ`, not `ℚ≥0`; no `Π_v`-conjugates. (The injectivity of `kumV`, open here
  in PR #115, is proved by WP-KUMINJ, PR #122: `Kummer.kumV_injective`, `Kummer.kumPsiVEquiv :
  Ψ_F ≃* ∞Ψ_env`, from `PivCountable`, `PivGalSurj` only, no new debt.)

---

## WP-RAW4 (PR #114, 2026-12-28): the `ℤ/2`-copies of (Ind2) on the archimedean packets

No new debts, no named hypotheses; `Thm311i` and `thm311` keep their form (the raw output has one more
component, (c'_∞) `Raw.arcModPosF`; `raw_ind2_fixed` has two more conjuncts). New file
`LogShell/ArcIsmPacket.lean`; changed `Raw.lean`, `Main.lean`.

- **Genuine archimedean packets** `LogShell.ArcPacket P j`: the model packet `ArcPkt D j` read through all
  identifications `ψ_{t,v} : C(P_{j,t,v}) ≃ O^▷_ℂ`, compatibly with the changes of identification (a flag:
  identity or the automorphism of order 2 on the log-shell; `exists_flagRel`, `FlagRel.unique`, proved from
  WP-A2's `ArcLogShell.map_eq_or`). Depends on `P` only through the `TM^⊢`-objects of the capsule `j`; no
  choice. Transport along isomorphisms of processions (`ArcPacket.map`, functorial, proved).
- **The `ℤ/2`-copies** (IUT III Thm 3.11 (i) (Ind2)): the copy at `(j, t, v)` conjugates the summand `(t, v)`;
  depends on `β ∈ Ind2At P` only through its `V^arc`-factors. Proved: equivariance of the transport
  (`ArcPacket.map_smul`); the action on elementary tensors of log-shell points is induced by WP-A2's action on
  the log-shells (`arcElem_smul`); `ℤ/2` fixes `I(S_j; P_∞)` (`smul_arcIntegralAt`) and the packet- and
  procession-normalised log-volumes (`arcPacketVolAt_smul`, `arcProcVolAt_smul`; IUT III Prop 3.9 (i), (ii) at
  `∞`, not a separate assertion of the paper); the log-volumes do not depend on the identification
  (`arcPacketVolAt_eq`); naturality (`map_image_arcIntegralAt`, `arcProcVolAt_map`). By definition:
  `arcPacketVolAt_arcIntegralAt`.
- **(c'_∞)** `Raw.arcModPosF`: positions of `M^⊛_MOD(∘D^⊚)` in the factor `t` of the archimedean packets
  (`Raw.arcModEmb`, coordinate `z/π`), read through all identifications and continuous embeddings
  `K_v → ℂ`; independence of the identifications and `ℤ/2`-invariance hold **by construction** (as (c'): the
  datum is the union over all identifications and all `σ_v`, `arcModModel_stable`; `LogShell.smul_posAt` only unfolds
  this); only the relabelling is a proof (`LogShell.map_image_posAt`).
- **Scope of (Ind2) at `V^arc`:** Only the `ℤ/2` of automorphisms of `C(P_{j,t,v})` acts, i.e. the angular inversion, which is complex conjugation; the paper's poly-automorphism of IUT III Prop 1.2 (vii) is the orbit under independent `{±1}` on the radial and the angular factor, so the radial-sign and `−1` copies of (Ind2) are not made to act (as in WP-A2's deviation note).
- **(b), (c):** the action on `gaussF` and `modF` stays the identity; reason in `Raw.lean` ("Why (Ind2) acts
  trivially on (b) and (c)"): the paper's (Ind2) acts on the summands of the packets and its (b), (c) are
  regarded as subsets of the packets; those subsets are (b'), (c'), (c'_∞), which are acted on.
- **Not done:** the multiplicative action of `Ψ⊥_LGP`; naturality of `arcElem`; the universal property of
  `ArcPkt` as a tensor product.

## WP-PMC2 (PR #154, 2026-12-31): `PivModelsCountable` removed from `Phase1StripHyp`

* **Why it was needed.** `PivModelsCountable` (`GoodModelsCountable`: countably many good models of each cover of
  `X̲_v` up to isomorphism; **not published in this form**) was used only in Step 2 of `pivLevelCofinal_of_classical`.
  There it supplied, for each cover, a countable set of good models containing a model dominating any given model.
  For that a countable family of good models **dominating** every model suffices; counting up to isomorphism is not
  needed.
* **Proved (`exists_countable_dominating`, `PrimeStrip/PivLevelCofinalModels.lean`).** Fix a good model `(c₀, j₀)` of
  dimension `2` (`PivRegularModel`). The tree of iterated blow-ups of `c₀` at closed points (`BlowUp.blowUpTree`, with
  blow-ups realised as `ModelCode` schemes by `PointBlowUpModel`) is countable: closed points of `ModelCode` schemes over a
  local ring with countable residue field are countable (`BlowUp.ModelCode.countable_closedPoints`, proved from a finite
  affine cover and the primes of a finite type algebra over the maximal ideal). Each node to which `j₀` lifts is dominated
  by a chosen good model (`PivResolveIndet`). Every model `(c₁, j₁)` is dominated by a node. This uses `ElimIndetBlowUp`
  applied to `c₀ ⇢ c₁`, i.e. `j₁ ∘ j₀⁻¹` on the image of `j₀`. The resulting sequence is a node up to isomorphism, because
  blow-ups are unique up to isomorphism. `j₀` lifts along it, because the centres do not lie over `U`. Both facts are
  formal from the universal property (`PrimeStrip/BlowUpPoint.lean`).
* **Definitions.** `BlowUp.IsBlowUpAt` is the universal property of [Stacks, Tag 0806] (final object; effective
  Cartier divisors in the local form of [Stacks, Tag 01WS]). It is the definition used here; the comparison with the
  `Proj` construction of [Stacks, Tag 01OG] is **not formalised** (Mathlib has no relative `Proj`). `IsPtBlowUpSeq` is
  the shape of the sequences of Tag 0C5H. These hold by definition and are not claimed as proofs of anything.
* **New named inputs** (conjuncts of `Phase1StripHyp`, debts.txt lines, independent of `D` and `v`):
  `ElimIndetBlowUp.{0}`: [Stacks, Tag 0C5H] (Lemma 54.4.3), quoted verbatim. The formalisation reads "`f_n` and `f`
  agree" as `f_n = f ∘ b` on `b⁻¹(U)`, which is what the proof gives via [Stacks, Tag 0C4V]. If only equality of
  rational maps is meant, this reading is stronger **(verify)**.
  `PointBlowUpModel.{0}`: published, **not verbatim**. It assembles [Stacks, Tag 01OG], 0806, Lemma 31.33.13 (blowing
  up in a finite type ideal is projective), [Stacks, Tag 0C4P] (composition of projective morphisms over a qcqs base),
  087S (projective over an affine base implies H-projective) and 01W8. The identification with tfg's `ModelCode` is not
  formalised.
* **Strengthened:** `RegularModelExists` (hence `PivRegularModel`) also asks `topologicalKrullDim c = 2`, the hypothesis
  "dimension 2" of Tag 0C5H. A regular fibred surface has dimension 2 ([Liu] Def 8.3.1 **(verify)**). Still assembled,
  not verbatim, as before.
* **No longer needed:** [Liu] Thm 9.2.2, the uniqueness of contractions, and any count of models up to isomorphism.
  `GoodModelsCountable` and `PivModelsCountable` are deleted; debts.txt line deleted.
* **Net effect on the hypothesis.** The one remaining conjunct "not published in this form" is replaced by one
  verbatim published statement and one assembly of published lemmas, and `PivRegularModel` is slightly strengthened.
  Accessors (`Phase1StripHyp.pivLevelCofinal`, `.steinGaloisFibreTrans`) are adapted; consumers are unchanged.
* **Closure report:** `Plans/Phase1Closure.md` (generated by `scripts/phase1_closure.sh`; regenerated at 95ad194c).

## WP-PMC (PR #151, 2026-12-31): the unpublished WP-PLC conjuncts `PivEtaleCountable`, `PivModelsCountable`

* **(A) `PivEtaleCountable`.** Proved since WP-ETC (#132) from `PivAbsGaloisTFG D v` and `SmoothCurvePi1TFG.{0}`
  (`pivEtaleCountable_of_published`). It is **replaced in `Phase1StripHyp`** by these two inputs (`Input.lean`; accessor
  `Phase1StripHyp.pivEtaleCountable`, so `Phase1StripHyp.pivLevelCofinal` and every consumer are unchanged). debts.txt:
  line `PivEtaleCountable` deleted; `PivAbsGaloisTFG`, `SmoothCurvePi1TFG` are now reached by `thm311`. Net effect on
  the hypothesis: one statement **not published in this form** replaced by one published statement
  (`PivAbsGaloisTFG`: Jannsen–Wingberg 1982, Diekert 1984) and one published but **not verbatim** statement
  (`SmoothCurvePi1TFG`: [SGA1] XIII Cor 2.12, needs the smooth compactification and tameness in characteristic 0).
* **(B) `PivModelsCountable`: not reduced.** It stays a conjunct, **not published in this form**, expected true. The
  published route and what a formal reduction needs are recorded in the module docstring of
  `PrimeStrip/PivLevelCofinalModels.lean`: (1) [Liu] Thm 9.2.7 (resolving `X₀ ⇢ c` by blow-ups of a fixed good model
  at closed points), (2) [Liu] Thm 9.2.2 (a birational morphism of regular fibred surfaces is a composition of blow-ups
  at closed points) with the uniqueness of contractions (source not checked), (3) countably many closed points of the
  special fibres (finite residue field; `O_{K_v}` itself is uncountable). Missing in Mathlib and tfg: blow-ups of
  schemes at closed points (Mathlib has `ReesAlgebra` and `Proj` of a graded ring only), their universal property and
  projectivity over `O` (blow-ups of `ModelCode` schemes as `ModelCode` schemes), fibred surfaces, exceptional curves,
  contractions. [Liu] is not in `references/`: no verbatim quotes, numbering **(verify)**.
* **Closure report:** `Plans/Phase1Closure.md` (generated by `scripts/phase1_closure.sh`; regenerated at 95ad194c).

## WP-GFSOI (PR #139, 2026-12-30): `GalFibreSurjOI` reduced to the model statement `ModelFibreTransOI`

* **Result.** `GalFibreSurjOI` (hence `PivGalSurj D v`) is **proved** from `ModelFibreTransOI`
  (`galFibreSurjOI_of_modelFibreTransOI`, `PrimeStrip/GalFibreOIInd.lean`; standard axioms). `ModelFibreTransOI`: for
  every morphism `f : G ⟶ H` in tfg's `galOI`, the model automorphisms of `G` over `f` act transitively on the
  connected components of the fibres of the special fibre map `Z_G → Z_H` — a statement about models only.
* **Phase1StripHyp.** Its last conjunct is now `PivModelFibreTrans D v` (`PrimeStrip/PivModelFibreTrans.lean`) instead of
  `PivGalSurj D v`; `Phase1StripHyp.pivGalSurj` derives the latter. debts.txt: lines `GalFibreSurjOI`, `PivGalSurj`
  deleted; new lines `ModelFibreTrans`, `ModelFibreTransOI`, `PivModelFibreTrans`.
* **WP-MFT (PR #142).** `PivModelFibreTrans D v` is **proved** (`pivModelFibreTrans_of_classical`, standard axioms) from
  the two new named statements `SteinGaloisFibreTrans` and `SemistableNormal` (`PrimeStrip/ModelFibreStein.lean`; not
  verbatim published); they replace it in `Phase1StripHyp`; debts.txt line `PivModelFibreTrans` deleted
  (`Plans/MR30Phase1.md` §3.2 row WP-MFT).
* **WP-SSN.** `SemistableNormal` is **proved** (`semistableNormal`, `PrimeStrip/SemistableNormalProof.lean`, standard
  axioms: tfg's normality of the node and of local rings of étale algebras over normal domains, faithfully flat
  descent); it is removed from `Phase1StripHyp`, which keeps `SteinGaloisFibreTrans` (`pivModelFibreTrans_of_stein`);
  debts.txt line `SemistableNormal` deleted (`Plans/MR30Phase1.md` §3.2 row WP-SSN).
* **WP-SGF (PR #148).** `SteinGaloisFibreTrans` is **proved** (`SteinGaloisProof.steinGaloisFibreTrans_of_stein`,
  `PrimeStrip/SteinGaloisProof.lean`, standard axioms) from the new named **published** statement
  `SteinFactorisationAffine` ([Stacks, Tag 03H0] over an affine base, with Tag 01LY; `PrimeStrip/SteinGalois.lean`) and
  Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq` (Bourbaki's transitivity, a Mathlib theorem); it is replaced
  by `SteinFactorisationAffine.{0}` in `Phase1StripHyp` (accessor `Phase1StripHyp.steinGaloisFibreTrans`); debts.txt
  line `SteinGaloisFibreTrans` deleted, new line `SteinFactorisationAffine` (`Plans/MR30Phase1.md` §3.2 row WP-SGF).
* **Proved.** General topology (`GalFibreTop.lean`: lifting through a closed map with fibre-transitive group, clopen
  argument; noetherian spaces are locally connected), the `TempObj` reduction (`GalFibreOI.lean`), and the induced-level
  algebra/geometry (`GalFibreOIInd.lean`: copy maps, lifting of geometric points, surjectivity of the model map onto a
  copy, `fibreLiftCond_orbGal`).
* **Not proved.** `ModelFibreTransOI`: expected true from Zariski's connectedness theorem (EGA III₁ 4.3.1, Hartshorne
  III Cor 11.4) applied to the quotient of the model of `G` by the automorphisms over `B_H`, and quotients by finite
  groups (SGA1 V 1.1); not a verbatim published statement; sources not in `references/`, numbering to verify. No
  counterexample known. **Possibly false as formalised**: the argument needs tfg's models projective and normal,
  extension of the automorphisms over `B_H` to the model compatibly with `f.ψ`, and transitivity on the copies of
  the induced level over a copy of `B_H`; none of this is checked against tfg's definitions.

## WP-GALOI (PR #130, 2026-12-29): `PivGalSurj` moved to tfg's open-immersion class `galOI`

* **Result.** `PivGalSurj D v` is now `GalFibreSurjOI` at `DGv D v` (`PrimeStrip/GalOI.lean`): surjectivity on
  fibres of morphisms between objects of tfg's `galOI` (`galClassO` + `IsOpenImmersion Lv₁.j`, tfg PR #4,
  commit `1f3ea1c`, (gal), (dom), (rig) proved unconditionally). **Not proved; no refutation known.** The
  WP-GFS2 counterexample object is not in `galOI` (`not_galOI_coverTateObj`, `PrimeStrip/GalOICounter.lean`,
  proved), so `Phase1StripHyp D` is **no longer known to be false**. The former `galO` form is kept as
  `PivGalSurjO` (refuted, `not_pivGalSurjO`; no consumer).
* **`Π_v` unchanged.** tfg's `temperedPi1` is the automorphism group of the fibre functor on all of
  `TempObj`; it does not depend on the class. Only the named hypothesis changed.
* **Countability.** `PivCountable` stays with `galO` (tfg's `temperedPi1_hasONSChainO` is stated so); the
  `galO` and `galOI` forms are equivalent (`hctblOI_iff`, formal). `LevelCofinal` (proved from the
  four WP-PLC statements) now only concerns `galOI`.
* **Consumers.** The change of base point is `exists_tempFibre_isoOI`; `tempQuotient_of_ratPoint`,
  `nonempty_fibreIso_V` use it, so all their consumers run on `galOI` unchanged. `TateLoopV` and
  `exists_fibreAut_app_eq_V` are stated with `galOI`.
* **Not done.** A proof of `GalFibreSurjOI` (needs that the objects of `galOI` are connected for the fibre
  functor, the content of [André] Ch. III for tfg's category).

## WP-GFS2 (PR #128, 2026-12-29): `PivGalSurj D v` refuted modulo two named inputs

*Superseded in part by WP-GALOI (above): the refuted statement is now `PivGalSurjO`; `not_pivGalSurj` is
`not_pivGalSurjO`, and `not_phase1StripHyp` was removed with the former form of `Phase1StripHyp`.*

* **Result.** `PivGalSurj D v` (a conjunct of `Phase1StripHyp D`, hence of the hypothesis of `thm311`) is
  **false as formalised** unless one of two named inputs at `X̲_v` fails: `not_pivGalSurj`,
  `not_phase1StripHyp` (`PrimeStrip/PivGalSurjFalse.lean`; standard axioms only):
  `TateLevelGalV hv → FourGonCoverV hv → ¬ Phase1StripHyp D` for any `v ∈ V^bad`.
* **Generic theorem.** `not_galFibreSurj_of_cover` / `not_galFibreSurj_of_fourGon`
  (`PrimeStrip/GalFibreCounter.lean`): `GalFibreSurj O R A Ω` fails whenever the base carries Tate data
  with `TateLevelGal` and a topological double cover with tfg's `4`-gon object. The counterexample: the
  orbifold Galois object `H` over the level `(R', Tate model of the base, Spec(R → R') ≫ j_T)` (its `j` is
  not birational), an object `G ∈ galO` dominating `H` and the `4`-gon object, and the morphism `G ⟶ H`,
  which is not surjective on fibres (tfg's (dom), (rig), `OrbGal.twHom`, and the formal
  `not_surjective_of_shadow`).
* **Inputs (named hypotheses of the refutation, not of `thm311`; `scripts/debts.txt`):**
  `TateLevelGalV` (side conditions of `galClassO` for tfg's Tate model of `E_v`: semistable, special fibre
  noetherian of dimension `≤ 1`, `j` dominant; `T₀`, quasi-sober, connected are proved) and `FourGonCoverV` (a topological double cover of `X̲_v` with the
  `4`-gon input; constructed in iut only for the Tate curve `E_q ∖ {O}`, `exists_fourGonInput`). Both are
  expected true; neither is proved; neither has a verbatim published source.
* **Not claimed.** Nothing about André's tempered group or the paper: the failure is a defect of the
  formalised class `galO` (no birationality of `j`), not of IUT. Repair: restrict `galO` to
  open-immersion `j` (Plans/MR30Phase1.md §3.2 row WP-GFS).
