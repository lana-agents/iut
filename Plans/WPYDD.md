# WP-YDD: the flagged compatibility `ThetaYddCompat` / `ThetaYddCompatV` (result)

**Status: proved.** `MonoTheta.thetaYddCompatV hv : ThetaYddCompatV hv`
(`Iut/Multiradial/MonoTheta/ThetaYddV.lean`). No new named hypothesis, no debt; the debts.txt
lines `ThetaYddCompat`, `ThetaYddCompatV` are deleted. In addition WP-B0d's flagged
`ThetaYCompatV` is proved (`MonoTheta.thetaYCompatV`, from `CoordChange.thetaYCompat_of`,
`EtaleTheta/ThetaYCompatProof.lean`); its debts.txt lines `ThetaYCompat`, `ThetaYCompatV` are
deleted too. Both theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

## 1. What the statement says

`CoordChange.ThetaYddCompat h2 h12 hs hO hgp hC hV P` (`EtaleTheta/ThetaClassPull.lean`) is, by
definition, `∀ γ ∈ P, ι γ ∈ piYddotX …`, i.e. `P ≤ ι⁻¹(Π^tp_Ÿ)`, where

* `ι = iota hgp hC O hV : Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}`: tfg's `temperedPi1Map` of the cover
  `X̲ → X` (Galois presentation, same `Ω(E)`), then the transport `tempPiXEquiv` along
  `omegaEquiv hC : Ω(E) ≃ K(Ē_q)^alg` (change of geometric point and of coordinate ring);
* `piYddotX = TateObject.piY (tateDataX) ⊓ range(Π^tp_{L 0} → Π^tp_{X'})`: MR14's `Π^tp_Y` (kernel of
  tfg's deck character of the `ℤ`-covering of the special fibre of the Tate model of `E_q`) and the
  level `L 0 ≤ K(E_q[2])` of the chosen theta system.

`ThetaYddCompatV hv` is this at `P = piYddTemp hv = Ker χ_v ⊓ Ker ε_v` of the genuine `Π_v`,
`χ_v` = deck character of `tateDataV hv`, `ε_v` = sign character of `γ_v = √(x − e_v)`,
`e_v = X(s_v)`, `s_v² = q_v`. No theta class occurs in it.

The paper counterpart: [EtTh] §1 (the curve `Ÿ` as the `ℤ`-covering of the `[2]`-type cover `Ÿ'_2`,
Prop 1.8's tower `Ÿ → Ẍ → X`) and IUT I Def 3.1 (e), IUT II §1 (`Π_v ⊇ Π_Ÿ̲`): the two Lean
constructions describe the same subgroup; this is not a published statement, it is the
identification of two formalisations.

## 2. Proof (all proved, generic where possible)

1. **Naturality of the graph character** (`EtaleTheta/TateCharNatural.lean`, generic tfg):
   `Pi1.Orbifold.FibreAut.deckCharacter_restrict` (deck characters along a restriction of fibre
   functors, no base-point condition since `ℤ` is commutative); `TateObject.character_temperedPi1Map`
   (`χ_D ∘ temperedPi1Map μ = χ_{D.map R'}`, via the morphism `bcToX₀ : (X₀ D) ×_R R' ⟶ X₀ (D.map R')`,
   identity on model and covering space); `character_temperedPi1PointEquiv`.
2. **`ι⁻¹(Π^tp_Y) = Ker χ`** (`EtaleTheta/ThetaYddChi.lean`): `character_tempPiEquiv`,
   `character_iota : χ_{tateDataX} ∘ ι = χ_{tateDataCover}`, `comap_iota_piY`.
3. **`2`-torsion square roots** (`EtaleTheta/TateTwoTorsSqrt.lean`, generic elliptic curves in Tate
   normal form): `sqrtTT e = ((X − e)² − d)/(2Y + X)`, `sqrtTT_sq : sqrtTT² = [2]^*X − e`,
   `translateEndo_sqrtTT : τ_T^* sqrtTT = −sqrtTT` for distinct `2`-torsion points
   (explicit identities; coefficients by polynomial division; this is the computational content of
   `e₂(P, T) = −1`, [Silverman, AEC] III.8, the Weil pairing is not used), `map_mulByTwoEndo_genX`.
4. **The level** (`EtaleTheta/ThetaYddLevel.lean`): `fix_of_involution_of_sign` (generic Galois),
   `levelCoords_zero` (MR14's level coordinates of `Ÿ'_2` are `[2]^*x, [2]^*y`),
   **`fix_mulByNField_two`**: `σ` fixing `K(E_{q²}) = levelQN 0` and `√(τ − X(s))` fixes
   `L_{[2]} = mulByNField 2`.
5. **Assembly** (`EtaleTheta/ThetaYddProof.lean`): `thetaYddCompat_of`: `ThetaYddCompat … P` for
   every `P ⊆ Ker χ` whose lifts fix `√(x − X(s))`; uses `zM` (MR14's `(Z_0)`, proved),
   `tempToPi_iota`, `mem_range_muL_iff(_forall)`, `thetaSys_L0`.
6. **At `v ∈ V^bad`** (`MonoTheta/ThetaYddV.lean`): `tateDataV_eq` (`tateDataV hv` is
   `tateDataCover` at the data of `X̲_v`), `eV_eq` (`e_v = X(s_v)`, the Tate structure's `iso_x`),
   `piYddTemp_le_ker`, `gammaV_sq'`, `piYddTemp_fix`, **`thetaYddCompatV`**.

Inputs actually used (honesty requirement (1)): of the chosen theta system only `L 0 ≤ K(E_q[2])`;
of `Π_v` only `Ker(χ_v, ε_v) ⊆ Ker χ_v` and that `Ker ε_v` fixes `γ_v`.

## 3. What is not done

* The downstream statements (≈ 80 hypotheses `h : ThetaYddCompatV hv`, e.g. `thetaClassV`,
  `envDTheta`, the (iii)(c) conjunct of `Thm311iii`) were **not rewritten**; `h` can be supplied by
  `thetaYddCompatV hv`. The docstrings of `ThetaYddCompat` (`ThetaClassPull.lean`) and
  `ThetaYddCompatV` (`ThetaClassV.lean`) still say "not proved"; they were not edited because those
  modules are upstream of most of `Multiradial` (CI time). This file and plan §3.2 are authoritative.
* `ThetaYCompat(V)` (WP-B0d): **proved** as well (`thetaYCompatV`): the reverse inclusion
  `ι⁻¹(Π^tp_Ÿ) ⊆ Π^tp_Ÿ̲` uses that `L 0 = K(τ)(φ₂ x, φ₂ y)` contains `φ₂(sqrtTT)`
  (`sqrtTT_mem_L0`, from `thetaSys_explicit`). The docstrings of `ThetaYCompat`
  (`ThetaClassPullAutLift.lean`) and `ThetaYCompatV` (`ThetaClassVAutLift.lean`) were not edited
  either (same CI reason).
