/-
Copyright (c) 2027 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.Thm311iiicCns
import Iut.Multiradial.Kummer.Thm311iiicLim
import Iut.Util.SkipPremiseIndex

/-!
# IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`: `lim_J ∞Ψ^{×μ}_env(J) ≃* O^{×μ}(G_v)` (WP-GAP4)

IUT III, Thm. 2.2 (ii) (`references/iut3.txt`, l.3690–3732), which Thm. 3.11 (iii)(c) invokes at
`v ∈ V^bad` (l.9220–9240), has in its commutative diagram the final upper horizontal arrow

  `∞Ψ_env(†D>)^{×μ}_v ⥲ Ψ^ss_cns(†D⊢_△)^{×μ}_v`

("the final upper horizontal arrow is the poly-isomorphism determined by composing the
isomorphism determined by the inverse of the second displayed natural isomorphism of
Proposition 2.1, (vi), with the poly-automorphism of `Ψ^ss_cns(†D⊢_△)^{×μ}_v` induced by the
full poly-automorphism of the `D⊢`-prime-strip `†D⊢_△`", l.3727–3732). Its source is formed over
the open subgroups `J ⊆ Π_v` (IUT II, Prop. 3.1 and the discussion before it), its target is
`O^{×μ}(G_v)` (`LogShell.OxMuG`, built by WP-A1 from the topological group `G_v` alone).

WP-GAP3 (`Kummer/Thm311iiicCns.lean`) built, at the level `J = Π_v` only, an injective
`κ : ∞Ψ^{×μ}_env → O^{×μ}(G_v)` with image the lattice of `G_v`; WP-GAPJ
(`MonoTheta/KummerLevel.lean`, `Kummer/Thm311iiicLim.lean`) built WP-iii3's construction at the
levels `J_L = aug⁻¹(G_L)` (`L/K_v` finite in `Ω`) and its direct limit on torsion. Both left open
(item 3 of `Plans/MR30Phase1.md` §6.x) "the isomorphism onto `O^{×μ}(G_v)`". This file passes the
`×μ`-parts to the direct limit and identifies the limit with `O^{×μ}(G_v)`, extending `κ`.

## The construction, and which inputs it uses (honesty requirement (1))

Generic (in the setting of `KummerLevel.lean`: `k ⊆ k̄ ⊆ Ω`, `aug : Π_X → G_k`, `Π_Ÿ`, a valuation
ring `O ⊆ k`, classes `θ`; plus `k` finite over `ℚ_p`, a field `Ω'` algebraically closed and
algebraic over `ℚ_p`, a `ℚ_p`-embedding `ι : k → Ω'`):

* `XmuL L = ∞Ψ^{×μ}_env(J_L) = (envL)^× / (envL)^μ` (`Env.LimN.xmuOf`), the `×μ`-Kummer map
  `kumXmuL : O^×_L → ∞Ψ^{×μ}_env(J_L)`, `a ↦ [kum_L a]`, the transitions `xmuLL` (restriction
  `J_L ⊇ J_{L'}`), the restriction `xmuBaseL` from the level `J = Π_X`, and the direct limit
  `XmuLim` (Mathlib's `DirectLimit` over the finite `L/k` in `Ω`);
* `extIota : k̄ ≃+* Ω'`, an isomorphism extending `ι` (a **choice**: `IsAlgClosure.equiv`, since
  `Ω'` is an algebraic closure of `k` through `ι`);
* `unitsLToΩ : O^×_L → O^×_{Ω'}`, `a ↦ τ a` (`τ = extIota`), into the units of spectral norm `1`;
* `xmuLimEquiv : lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}_{Ω'} = O^×_{Ω'}/μ`, the class of `kumXmuL a`
  going to the class of `τ a`.

At the genuine objects (`k = K_v`, `Ω = OmV D v`, `Π_X = Π_v`, `aug = augV hv`, `Π_Ÿ = piYddV hv`,
`O = O_{K_v}`, `θ = infTheta hv h`, `Ω' = \bar{ℚ}_p`, `ι = LogLink.iotaV v`), composed with the
inverse of WP-A1's `oxMuGalEquiv : O^{×μ}(G_v) ≃* O^{×μ}_{\bar{ℚ}_p}` (local class field theory).
So the statement depends on `D` and `v` through the inputs of WP-GAPJ's system (`Π_v` with its
Galois presentation, `Π_Ÿ̲`, `K_v ⊆ Ω`, MR14's chosen theta system, chosen roots), the chosen
`ι : K_v → \bar{ℚ}_p` and its chosen extension `τ : k̄ ≅ \bar{ℚ}_p`, and
`G_v = Gal(\bar{ℚ}_p/ι K_v)`.
Proofs use `h : ThetaYddCompatV hv` (proved, `thetaYddCompatV`) and the debts `PivCountable D v`,
`PivGalSurj D v` (through WP-F2's `thetaGeomNontriv`, WP-KUMINJ's `finiteIndex_map_piYddV`),
available under `Phase1Hyp`. **No new debt; `Phase1Hyp` unchanged.**

## Results, and how they hold (honesty requirement (2))

* `nrm_extIota_le_one`, `isIntegral_of_nrm_extIota_le_one` (**proved**): for `y ∈ k̄`, `y` is
  integral over `O` iff `τ y` has spectral norm `≤ 1` (given `O` = the unit ball of the spectral
  norm of `k`, `mem_canonical_iff_nrm` at `K_v`). One direction: a monic equation over `O` maps to
  one over the unit ball (`nrm_le_one_of_monic_root`); the other: the minimal polynomial of `τ y`
  over `ℚ_p` has coefficients in `ℤ_p` (`nrm_le_one_iff_coeff`), lift it to `ℤ_p[X]` and pull back
  through `τ`.
* `exists_unitsLToΩ_eq` (**proved**): every unit of `Ω'` of norm `1` is `τ a` for some
  `a ∈ O^×_L`, `L = k(τ⁻¹ u)` finite.
* `kumXmuL_surjective` (**proved**; `θ|_{J_L}` adds no units, `resL_theta_pow_notMem`),
  `kumXmuL_eq_one_iff` (**proved**; kernel `μ(L)`, `kumL_injective`): the level-`L` analogues of
  WP-IIIC's `kumXmuV_surjective` and WP-GAP2's `kumXmuV_eq_one_iff`.
* `xmuLL_kumXmuL`, `xmuBaseL_kum` (**proved**, from WP-GAPJ's `resLL_kumL`, `resL_kumHom`):
  restriction sends `×μ`-Kummer classes to `×μ`-Kummer classes.
* `xmuLimToMu_injective` (**proved**: level-wise, the kernel is `μ(L)` and `τ` is injective),
  `xmuLimToMu_surjective` (**proved**, `exists_unitsLToΩ_eq`), hence `xmuLimEquiv`. That
  `xmuLimEquiv` sends `[kumXmuL a]` to `[τ a]` holds **by definition**; it determines the map.
* **`Thm311iiicXmuLimV`** / `thm311iiicXmuLimV`: these at the genuine objects, with the
  compatibility with WP-GAP3: `Λ` sends the restriction to any `J_L` of `kumXmuV a`
  (`a ∈ O^×_{K_v}`) to `cnsKv a = κ (kumXmuV a)` (**proved**; `τ` extends `ι`). As `kumXmuV` is
  surjective (WP-IIIC), this says `Λ ∘ res_{J_L} = κ` on `∞Ψ^{×μ}_env`.

## What this is not (precisely)

* **Not all open `J`**: only the `J_L = aug⁻¹(G_L)` of WP-GAPJ (which contain `ker aug`); the
  comparison of a general open `J` with `J_{K_J}` is not formalised.
* **Not the group-theoretic arrow of Prop. 2.1 (vi)**: `Λ` is built through the fields `L`, the
  Kummer maps of the `L` on `Π_Ÿ̲ ∩ J_L`, the chosen `τ : k̄ ≅ \bar{ℚ}_p` and local class field
  theory.
  `G_{K_v} = Gal(k̄/K_v)` of the Galois presentation of `Π_v` is **not** compared with `G_v` (nor
  the levels `J_L` with the open subgroups of `G_v`; that the image of level `L` is the lattice of
  `Gal(\bar{ℚ}_p/τ L)` is **not** stated). `Λ` depends on the choice of `τ` (another choice changes
  it by the action of an element of `Gal(\bar{ℚ}_p/ι K_v)`; not formalised).
* **One isomorphism, not the poly-isomorphism** (the poly-part is the formal last clause of
  `Thm311iiicV`); no Frobenius-like lower row; only the `×μ`-parts (and, by WP-GAPJ, the torsion)
  are passed to the limit, not the whole monoids `∞Ψ_env(J_L)` (the theta part `θ^ℕ`).
* Cyclotomic rigidity (`EtThCor219Cyc`), `Πμ ⊗ Q/Z`, (dv): as in `Kummer/Thm311iiicLim.lean`.
-/

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN Iut.Reconstruction PadicField
  KummerTheory KummerTheory.Curve

section ExtIota

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {k Ω Ω' : Type} [Field k] [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Field Ω'] [Algebra ℚ_[p] Ω'] [IsAlgClosed Ω'] [Algebra.IsAlgebraic ℚ_[p] Ω']
  (ι : k →ₐ[ℚ_[p]] Ω')

/-- `Ω'` is an algebraic closure of `k` through `ι`. -/
lemma isAlgClosure_of_iota :
    letI : Algebra k Ω' := ι.toRingHom.toAlgebra
    IsAlgClosure k Ω' :=
  letI : Algebra k Ω' := ι.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ_[p] k Ω' :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) k⟩

variable (Ω) in
/-- **An isomorphism `τ : k̄ ≅ Ω'` extending `ι`** (a **choice**, `IsAlgClosure.equiv`: both are
algebraic closures of `k`, `Ω'` through `ι`). -/
def extIota : kbar k Ω ≃+* Ω' :=
  letI : Algebra k Ω' := ι.toRingHom.toAlgebra
  haveI := isAlgClosure_of_iota ι
  (IsAlgClosure.equiv k (kbar k Ω) Ω').toRingEquiv

/-- `τ` extends `ι` (**by construction**). -/
lemma extIota_algebraMap (x : k) : extIota Ω ι (algebraMap k (kbar k Ω) x) = ι x :=
  letI : Algebra k Ω' := ι.toRingHom.toAlgebra
  haveI := isAlgClosure_of_iota ι
  (IsAlgClosure.equiv k (kbar k Ω) Ω').commutes x

variable (O : ValuationSubring k)

/-- `O ⊆ k̄`, as a ring homomorphism from `intΩ Ω O`. -/
def intToKbar : intΩ Ω O →+* kbar k Ω where
  toFun c := ⟨c, by
    obtain ⟨x, -, hx⟩ := Subring.mem_map.1 c.2
    rw [← hx]
    exact (kbar k Ω).algebraMap_mem x⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma intToKbar_eq (c : intΩ Ω O) : ∃ x ∈ O, intToKbar O c = algebraMap k (kbar k Ω) x := by
  obtain ⟨x, hx, hxc⟩ := Subring.mem_map.1 c.2
  exact ⟨x, hx, Subtype.ext hxc.symm⟩

/-- **Integral over `O` implies spectral norm `≤ 1` after `τ`** (**proved**). -/
theorem nrm_extIota_le_one (hO : ∀ x : k, x ∈ O ↔ nrm p k x ≤ 1) (y : kbar k Ω)
    (hy : IsIntegral (intΩ Ω O) (y : Ω)) : nrm p Ω' (extIota Ω ι y) ≤ 1 := by
  obtain ⟨f, hf, hroot⟩ := hy
  have h1 : Polynomial.eval₂ (intToKbar O) y f = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ f (intToKbar O) (kbar k Ω).val.toRingHom y
    exact this.trans hroot
  have h2 : Polynomial.eval₂ ((extIota Ω ι).toRingHom.comp (intToKbar O)) (extIota Ω ι y) f =
      0 := by
    have := Polynomial.hom_eval₂ f (intToKbar O) (extIota Ω ι).toRingHom y
    rw [h1, map_zero] at this
    exact this.symm
  refine nrm_le_one_of_monic_root (f.map ((extIota Ω ι).toRingHom.comp (intToKbar O)))
    (hf.map _) ?_ fun i => ?_
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, Algebra.algebraMap_self, RingHom.id_comp]
    exact h2
  · rw [Polynomial.coeff_map]
    obtain ⟨x, hx, hxc⟩ := intToKbar_eq O (f.coeff i)
    change nrm p Ω' (extIota Ω ι (intToKbar O (f.coeff i))) ≤ 1
    rw [hxc, extIota_algebraMap, nrm_map]
    exact (hO x).1 hx

/-- **Spectral norm `≤ 1` after `τ` implies integral over `O`** (**proved**; through the
minimal polynomial over `ℚ_p`, lifted to `ℤ_p[X]`). -/
theorem isIntegral_of_nrm_extIota_le_one (hO : ∀ x : k, x ∈ O ↔ nrm p k x ≤ 1) (y : kbar k Ω)
    (hy : nrm p Ω' (extIota Ω ι y) ≤ 1) : IsIntegral (intΩ Ω O) (y : Ω) := by
  have hc := (nrm_le_one_iff_coeff (p := p) (extIota Ω ι y)).1 hy
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := PadicInt.Coe.ringHom) ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hc n⟩, rfl⟩)
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (extIota Ω ι y)))
  let α : ℤ_[p] →+* kbar k Ω :=
    (algebraMap k (kbar k Ω)).comp ((algebraMap ℚ_[p] k).comp PadicInt.Coe.ringHom)
  let φ : ℤ_[p] →+* intΩ Ω O := ((kbar k Ω).val.toRingHom.comp α).codRestrict (intΩ Ω O)
    fun z => ⟨algebraMap ℚ_[p] k z, (hO _).2 (by
      rw [nrm_algebraMap]
      exact PadicInt.norm_le_one z), rfl⟩
  refine ⟨q.map φ, hqm.map φ, ?_⟩
  have hαφ : (algebraMap (intΩ Ω O) Ω).comp φ = (kbar k Ω).val.toRingHom.comp α :=
    RingHom.ext fun _ => rfl
  have hτα : (extIota Ω ι).toRingHom.comp α = (algebraMap ℚ_[p] Ω').comp PadicInt.Coe.ringHom :=
    RingHom.ext fun z => by
      change extIota Ω ι (algebraMap k (kbar k Ω) _) = _
      rw [extIota_algebraMap, RingHom.comp_apply, AlgHom.commutes]
      rfl
  have h0 : Polynomial.eval₂ α y q = 0 := by
    apply (extIota Ω ι).injective
    have := Polynomial.hom_eval₂ q α (extIota Ω ι).toRingHom y
    change extIota Ω ι _ = _ at this
    rw [this, map_zero, hτα, ← Polynomial.eval₂_map, hq]
    exact minpoly.aeval _ _
  rw [Polynomial.eval₂_map, hαφ]
  have := Polynomial.hom_eval₂ q α (kbar k Ω).val.toRingHom y
  rw [h0, map_zero] at this
  exact this.symm

end ExtIota

/-! ### Generic: level units `O^×_L → O^×_{Ω'}` -/

section LevelUnits

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {k Ω Ω' : Type} [Field k] [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Field Ω'] [Algebra ℚ_[p] Ω'] [IsAlgClosed Ω'] [Algebra.IsAlgebraic ℚ_[p] Ω']
  (ι : k →ₐ[ℚ_[p]] Ω') (O : ValuationSubring k) (hO : ∀ x : k, x ∈ O ↔ nrm p k x ≤ 1)

lemma le_kbar (L : IntermediateField k Ω) [Algebra.IsIntegral k L] : L ≤ kbar k Ω :=
  fun x hx => (Algebra.IsIntegral.isIntegral (R := k) (⟨x, hx⟩ : L)).map L.val

/-- The inclusion `L ⊆ k̄` of an integral intermediate field. -/
def toKbar (L : IntermediateField k Ω) [Algebra.IsIntegral k L] : L →+* kbar k Ω :=
  (IntermediateField.inclusion (le_kbar L)).toRingHom

lemma nrm_eq_one_of_le {x : Ω'} (hx : x ≠ 0) (h1 : nrm p Ω' x ≤ 1) (h2 : nrm p Ω' x⁻¹ ≤ 1) :
    nrm p Ω' x = 1 := by
  rw [nrm_inv] at h2
  exact le_antisymm h1 ((inv_le_one₀ (nrm_pos_iff.2 hx)).1 h2)

include hO in
lemma nrm_extIota_toKbar (L : IntermediateField k Ω) [Algebra.IsIntegral k L] (a : unitsL O L) :
    nrm p Ω' (extIota Ω ι (toKbar L ((a : Lˣ) : L))) = 1 := by
  refine nrm_eq_one_of_le ?_ (nrm_extIota_le_one ι O hO _ a.2.1) ?_
  · rw [map_ne_zero_iff _ (extIota Ω ι).injective, map_ne_zero_iff _ (toKbar L).injective]
    exact (a : Lˣ).ne_zero
  · rw [← map_inv₀, ← map_inv₀, ← Units.val_inv_eq_inv_val]
    exact nrm_extIota_le_one ι O hO _ a.2.2

/-- **`O^×_L → O^×_{Ω'}`**, `a ↦ τ(a)` for the chosen `τ = extIota : k̄ ≅ Ω'` extending `ι`
(**definition**; the norm is `1` by `nrm_extIota_toKbar`). -/
def unitsLToΩ (L : IntermediateField k Ω) [Algebra.IsIntegral k L] : unitsL O L →* unitsΩ p Ω' where
  toFun a := ⟨Units.map ((extIota Ω ι).toRingHom.comp (toKbar L) : L →* Ω') (a : Lˣ),
    nrm_extIota_toKbar ι O hO L a⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

lemma coe_unitsLToΩ (L : IntermediateField k Ω) [Algebra.IsIntegral k L] (a : unitsL O L) :
    (((unitsLToΩ ι O hO L a : unitsΩ p Ω') : Ω'ˣ) : Ω') = extIota Ω ι (toKbar L ((a : Lˣ) : L)) :=
  rfl

lemma unitsLToΩ_injective (L : IntermediateField k Ω) [Algebra.IsIntegral k L] :
    Function.Injective (unitsLToΩ ι O hO L) := fun a b hab => by
  have h := congrArg (fun u : unitsΩ p Ω' => ((u : Ω'ˣ) : Ω')) hab
  simp only [coe_unitsLToΩ] at h
  exact Subtype.ext (Units.ext ((toKbar L).injective ((extIota Ω ι).injective h)))

/-- **Every unit of `Ω'` comes from some `O^×_L`** (**proved**): for `u` with `‖u‖ = 1`, the
preimage `y = τ⁻¹ u ∈ k̄` and `y⁻¹` are integral over `O` (`isIntegral_of_nrm_extIota_le_one`),
and `L = k(y)` is finite over `k`. -/
theorem exists_unitsLToΩ_eq (u : unitsΩ p Ω') :
    ∃ (L : FinExt k Ω) (a : unitsL O L.1), unitsLToΩ ι O hO L.1 a = u := by
  set y : kbar k Ω := (extIota Ω ι).symm (u : Ω'ˣ)
  have hy0 : (y : Ω) ≠ 0 := fun h => (u : Ω'ˣ).ne_zero (by
    rw [← (extIota Ω ι).apply_symm_apply (u : Ω'ˣ)]
    change extIota Ω ι y = 0
    rw [show y = 0 from Subtype.ext h, map_zero])
  have hint : IsIntegral k (y : Ω) := y.2
  let L : FinExt k Ω :=
    ⟨IntermediateField.adjoin k {(y : Ω)}, IntermediateField.adjoin.finiteDimensional hint⟩
  haveI : FiniteDimensional k L.1 := IntermediateField.adjoin.finiteDimensional hint
  haveI : Algebra.IsIntegral k L.1 := Algebra.IsIntegral.of_finite k L.1
  have hmem : (y : Ω) ∈ L.1 := IntermediateField.mem_adjoin_simple_self k _
  let z : L.1ˣ := Units.mk0 ⟨_, hmem⟩ fun h0 => hy0 (congrArg Subtype.val h0)
  have hzy : toKbar L.1 (z : L.1) = y := rfl
  have hzy' : toKbar L.1 ((z⁻¹ : L.1ˣ) : L.1) = y⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hzy]
  have hnu : nrm p Ω' (extIota Ω ι y) = 1 := by
    rw [RingEquiv.apply_symm_apply]
    exact u.2
  refine ⟨L, ⟨z, ?_, ?_⟩, ?_⟩
  · exact isIntegral_of_nrm_extIota_le_one ι O hO y hnu.le
  · have := isIntegral_of_nrm_extIota_le_one ι O hO y⁻¹ (by
      rw [map_inv₀, nrm_inv, hnu, inv_one])
    rw [← hzy'] at this
    exact this
  · apply Subtype.ext
    apply Units.ext
    rw [coe_unitsLToΩ]
    change extIota Ω ι (toKbar L.1 (z : L.1)) = _
    rw [hzy, RingEquiv.apply_symm_apply]

end LevelUnits

/-! ### Generic: `∞Ψ^{×μ}_env(J_L)`, the `×μ`-Kummer maps at `J_L`, transitions -/

section XmuLevel

set_option linter.unusedSectionVars false

variable {k Ω PX : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Group PX]
  (aug : PX →* Gk k Ω) (PYdd : Subgroup PX) (O : ValuationSubring k)
  (θ : ∀ N, Cls aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N)

/-- **`∞Ψ^{×μ}_env(J_L)`** `= ∞Ψ^×_env(J_L) / ∞Ψ^μ_env(J_L)` (`Env.LimN.xmuOf` of `envL`). -/
abbrev XmuL (L : IntermediateField k Ω) [Algebra.IsIntegral k L] : Type :=
  xmuOf (envL aug PYdd O θ L)

/-- **The `×μ`-Kummer map of `L`**, `O^×_L → ∞Ψ^{×μ}_env(J_L)`, `a ↦ [kum_L a]` (**definition**;
level-`L` form of `Kummer.kumXmuV`). -/
def kumXmuL (L : IntermediateField k Ω) [Algebra.IsIntegral k L] :
    unitsL O L →* XmuL aug PYdd O θ L :=
  xmuOfHom (kumL aug PYdd L) (unitsL O L) le_unitsOf_envOf

/-- **`kumXmuL` is surjective** (**proved**): under `GeomNontriv θ` the units of `∞Ψ_env(J_L)` are
the Kummer classes of `O^×_L` (`resL_theta_pow_notMem`, `unitsOf_envOf`). -/
theorem kumXmuL_surjective (hθ : GeomNontriv aug PYdd θ) (L : IntermediateField k Ω)
    [Algebra.IsIntegral k L] : Function.Surjective (kumXmuL aug PYdd O θ L) :=
  xmuOfHom_surjective _ _ _ (unitsOf_envOf (resL_theta_pow_notMem aug PYdd O θ L hθ)).le

/-- **The kernel of `kumXmuL` is `μ(L)`** (**proved**; `kumL_injective`). -/
theorem kumXmuL_eq_one_iff (p : ℕ) [Fact p.Prime] [CharZero k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [(PYdd.map aug).FiniteIndex] (L : IntermediateField k Ω)
    [FiniteDimensional k L] (a : unitsL O L) :
    kumXmuL aug PYdd O θ L a = 1 ↔ IsOfFinOrder a :=
  xmuOfHom_eq_one_iff _ (kumL_injective aug PYdd L p) _ _ a

variable {aug PYdd O θ} in
lemma resLL_mem_unitsOf {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L]
    [Algebra.IsIntegral k L'] (h : L ≤ L') {c : ∀ N, ClsL aug PYdd L N}
    (hc : c ∈ unitsOf (envL aug PYdd O θ L)) :
    resLL aug PYdd h c ∈ unitsOf (envL aug PYdd O θ L') :=
  ⟨resLL_mem_envL aug PYdd O θ h hc.1, by
    rw [← map_inv]
    exact resLL_mem_envL aug PYdd O θ h hc.2⟩

/-- Restriction `∞Ψ^×_env(J_L) → ∞Ψ^×_env(J_{L'})`. -/
def unitsLL {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L] [Algebra.IsIntegral k L']
    (h : L ≤ L') : unitsOf (envL aug PYdd O θ L) →* unitsOf (envL aug PYdd O θ L') :=
  ((resLL aug PYdd h).comp (unitsOf (envL aug PYdd O θ L)).subtype).codRestrict _
    fun x => resLL_mem_unitsOf h x.2

/-- **The transition maps** `∞Ψ^{×μ}_env(J_L) → ∞Ψ^{×μ}_env(J_{L'})` (restriction). -/
def xmuLL {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L] [Algebra.IsIntegral k L']
    (h : L ≤ L') : XmuL aug PYdd O θ L →* XmuL aug PYdd O θ L' :=
  QuotientGroup.map _ _ (unitsLL aug PYdd O θ h) fun _ hx =>
    resLL_mem_torsionOf aug PYdd O θ h hx

lemma xmuLL_mk {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L] [Algebra.IsIntegral k L']
    (h : L ≤ L') (x : unitsOf (envL aug PYdd O θ L)) :
    xmuLL aug PYdd O θ h (QuotientGroup.mk x) = QuotientGroup.mk (unitsLL aug PYdd O θ h x) :=
  rfl

/-- `O^×_L ⊆ O^×_{L'}`. -/
def unitsLLIncl {L L' : IntermediateField k Ω} (h : L ≤ L') : unitsL O L →* unitsL O L' :=
  ((Units.map (IntermediateField.inclusion h : L →* L')).comp (unitsL O L).subtype).codRestrict _
    fun a => map_unitsL_le O h ⟨a, a.2, rfl⟩

/-- **The `×μ`-Kummer maps are compatible with the transitions** (**proved**, `resLL_kumL`). -/
theorem xmuLL_kumXmuL {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L]
    [Algebra.IsIntegral k L'] (h : L ≤ L') (a : unitsL O L) :
    xmuLL aug PYdd O θ h (kumXmuL aug PYdd O θ L a) =
      kumXmuL aug PYdd O θ L' (unitsLLIncl O h a) :=
  congrArg QuotientGroup.mk (Subtype.ext (resLL_kumL aug PYdd h (a : Lˣ)))

/-- Restriction from the base (`J = Π_X`) `∞Ψ^×_env → ∞Ψ^×_env(J_L)`. -/
def unitsBaseL (root : ℕ+ → kˣ → (kbar k Ω)ˣ)
    (hroot : ∀ (N : ℕ+) (a : kˣ),
      root N a ^ (N : ℕ) = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a)
    (L : IntermediateField k Ω) [Algebra.IsIntegral k L] :
    unitsOf (envOf ((unitsSub O).map (kumHom aug PYdd root hroot)) θ) →*
      unitsOf (envL aug PYdd O θ L) :=
  ((resL aug PYdd L).comp (unitsOf _).subtype).codRestrict _ fun x =>
    ⟨resL_mem_envL aug PYdd O θ L root hroot x.2.1, by
      rw [← map_inv]
      exact resL_mem_envL aug PYdd O θ L root hroot x.2.2⟩

/-- **Restriction of the `×μ`-parts from `J = Π_X` to `J_L`**,
`∞Ψ^{×μ}_env → ∞Ψ^{×μ}_env(J_L)`. -/
def xmuBaseL (root : ℕ+ → kˣ → (kbar k Ω)ˣ)
    (hroot : ∀ (N : ℕ+) (a : kˣ),
      root N a ^ (N : ℕ) = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a)
    (L : IntermediateField k Ω) [Algebra.IsIntegral k L] :
    xmuOf (envOf ((unitsSub O).map (kumHom aug PYdd root hroot)) θ) →* XmuL aug PYdd O θ L :=
  QuotientGroup.map _ _ (unitsBaseL aug PYdd O θ root hroot L) fun _ hx =>
    ⟨resL_mem_envL aug PYdd O θ L root hroot hx.1, MonoidHom.isOfFinOrder (resL aug PYdd L) hx.2⟩

/-- `O^×_k ⊆ O^×_L`. -/
def unitsSubL (L : IntermediateField k Ω) : unitsSub O →* unitsL O L :=
  ((Units.map (algebraMap k L : k →* L)).comp (unitsSub O).subtype).codRestrict _
    fun a => map_unitsSub_le O L ⟨a, a.2, rfl⟩

/-- **Restriction from `J = Π_X` to `J_L` on the `×μ`-Kummer classes** (**proved**,
`resL_kumHom`): the class of `kum a` (`a ∈ O^×_k`) goes to the class of `kum_L a`. -/
theorem xmuBaseL_kum (root : ℕ+ → kˣ → (kbar k Ω)ˣ)
    (hroot : ∀ (N : ℕ+) (a : kˣ),
      root N a ^ (N : ℕ) = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a)
    (L : IntermediateField k Ω) [Algebra.IsIntegral k L] (a : unitsSub O) :
    xmuBaseL aug PYdd O θ root hroot L
        (xmuOfHom (kumHom aug PYdd root hroot) (unitsSub O) le_unitsOf_envOf a) =
      kumXmuL aug PYdd O θ L (unitsSubL O L a) :=
  congrArg QuotientGroup.mk (Subtype.ext (resL_kumHom aug PYdd L root hroot (a : kˣ)))

end XmuLevel

/-! ### Generic: the direct limit `lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}_{Ω'}` -/

section XmuLim

set_option linter.unusedSectionVars false

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {PX : Type} [Group PX]
  (aug : PX →* Gk k Ω) (PYdd : Subgroup PX) (O : ValuationSubring k)
  (θ : ∀ N, Cls aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N)

/-- `∞Ψ^{×μ}_env(J_L)`, indexed by `FinExt`. -/
abbrev XmuFE (L : FinExt k Ω) : Type := XmuL aug PYdd O θ L.1

instance (priority := high) instCommGroupXmuFE (L : FinExt k Ω) :
    CommGroup (XmuFE aug PYdd O θ L) :=
  inferInstance

/-- The transition maps, indexed by `FinExt`. -/
def xmuFE (L L' : FinExt k Ω) (h : L ≤ L') : XmuFE aug PYdd O θ L →* XmuFE aug PYdd O θ L' :=
  xmuLL aug PYdd O θ (L := L.1) (L' := L'.1) h

instance : DirectedSystem (XmuFE aug PYdd O θ) (fun L L' h => xmuFE aug PYdd O θ L L' h) where
  map_self L x := by
    induction x using QuotientGroup.induction_on with
    | H z => exact congrArg QuotientGroup.mk (Subtype.ext (resLL_self aug PYdd L.1 z.1))
  map_map {L'' L' L} h h' x := by
    induction x using QuotientGroup.induction_on with
    | H z => exact congrArg QuotientGroup.mk (Subtype.ext
        (resLL_resLL aug PYdd (L := L.1) (L' := L'.1) (L'' := L''.1) h h' z.1))

/-- **`lim_J ∞Ψ^{×μ}_env(J)`**: Mathlib's `DirectLimit` of the `∞Ψ^{×μ}_env(J_L)` along
restriction, over the finite `L/k` in `Ω`. -/
abbrev XmuLim : Type := DirectLimit (XmuFE aug PYdd O θ) (xmuFE aug PYdd O θ)

/-- The class of `x ∈ ∞Ψ^{×μ}_env(J_L)` in the direct limit. -/
def xmuLimMk (L : FinExt k Ω) (x : XmuFE aug PYdd O θ L) : XmuLim aug PYdd O θ := ⟦⟨L, x⟩⟧

variable {p : ℕ} [Fact p.Prime] [CharZero k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [(PYdd.map aug).FiniteIndex] (hθ : GeomNontriv aug PYdd θ)
  {Ω' : Type} [Field Ω'] [Algebra ℚ_[p] Ω'] [IsAlgClosed Ω'] [Algebra.IsAlgebraic ℚ_[p] Ω']
  (ι : k →ₐ[ℚ_[p]] Ω') (hO : ∀ x : k, x ∈ O ↔ nrm p k x ≤ 1)

variable (p) in
/-- `O^×_L / μ(L) ≃* ∞Ψ^{×μ}_env(J_L)` (first isomorphism theorem; content: `kumXmuL_eq_one_iff`,
`kumXmuL_surjective`). -/
def kumXmuLEquiv (L : FinExt k Ω) :
    unitsL O L.1 ⧸ CommGroup.torsion (unitsL O L.1) ≃* XmuFE aug PYdd O θ L :=
  (QuotientGroup.quotientMulEquivOfEq
      (ker_xmuOfHom (kumL aug PYdd L.1) (kumL_injective aug PYdd L.1 p) _
        le_unitsOf_envOf).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (kumXmuL_surjective aug PYdd O θ hθ L.1))

lemma kumXmuLEquiv_mk (L : FinExt k Ω) (a : unitsL O L.1) :
    kumXmuLEquiv aug PYdd O θ p hθ L (QuotientGroup.mk a) = kumXmuL aug PYdd O θ L.1 a :=
  rfl

/-- The level map `O^×_L → O^{×μ}_{Ω'}`, `a ↦ [τ a]`. -/
def unitsLToMu (L : IntermediateField k Ω) [Algebra.IsIntegral k L] :
    unitsL O L →* unitsMu p Ω' :=
  (QuotientGroup.mk' _).comp (unitsLToΩ ι O hO L)

lemma unitsLToMu_eq_one_iff (L : IntermediateField k Ω) [Algebra.IsIntegral k L]
    (a : unitsL O L) : unitsLToMu O ι hO L a = 1 ↔ a ∈ CommGroup.torsion (unitsL O L) := by
  rw [unitsLToMu, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    CommGroup.mem_torsion, CommGroup.mem_torsion, ← orderOf_pos_iff,
    orderOf_injective _ (unitsLToΩ_injective ι O hO L) a, orderOf_pos_iff]

/-- **The level map `∞Ψ^{×μ}_env(J_L) → O^{×μ}_{Ω'}`**, `kumXmuL a ↦ [τ a]` (**definition**, via
`kumXmuLEquiv`; `Kummer.liftEquiv`). -/
def xmuToMu (L : FinExt k Ω) : XmuFE aug PYdd O θ L →* unitsMu p Ω' :=
  Kummer.liftEquiv _ (kumXmuLEquiv aug PYdd O θ p hθ L) (unitsLToMu O ι hO L.1)
    (unitsLToMu_eq_one_iff O ι hO L.1)

lemma xmuToMu_kumXmuL (L : FinExt k Ω) (a : unitsL O L.1) :
    xmuToMu aug PYdd O θ hθ ι hO L (kumXmuL aug PYdd O θ L.1 a) = unitsLToMu O ι hO L.1 a :=
  Kummer.liftEquiv_mk _ _ _ _ a

lemma xmuToMu_compat (L L' : FinExt k Ω) (h : L ≤ L') (x : XmuFE aug PYdd O θ L) :
    xmuToMu aug PYdd O θ hθ ι hO L x =
      xmuToMu aug PYdd O θ hθ ι hO L' (xmuFE aug PYdd O θ L L' h x) := by
  obtain ⟨a, rfl⟩ := kumXmuL_surjective aug PYdd O θ hθ L.1 x
  rw [xmuFE, xmuLL_kumXmuL, xmuToMu_kumXmuL, xmuToMu_kumXmuL]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
-- instance search through Mathlib's `DirectLimit` of the quotient groups `∞Ψ^{×μ}_env(J_L)`
set_option maxHeartbeats 1000000 in
-- unification of the `DirectLimit` group instances with those of the levels
/-- **The map `lim_J ∞Ψ^{×μ}_env(J) → O^{×μ}_{Ω'}`** induced by the level maps. -/
def xmuLimToMu : XmuLim aug PYdd O θ →* unitsMu p Ω' where
  toFun := DirectLimit.lift _ (fun L => (xmuToMu aug PYdd O θ hθ ι hO L ·))
    (xmuToMu_compat aug PYdd O θ hθ ι hO)
  map_one' := DirectLimit.lift_one _ _
  map_mul' := DirectLimit.lift_mul _ _

set_option synthInstance.maxHeartbeats 400000 in
-- instance search through Mathlib's `DirectLimit` of the quotient groups `∞Ψ^{×μ}_env(J_L)`
set_option maxHeartbeats 1000000 in
-- unification of the `DirectLimit` group instances with those of the levels
lemma xmuLimToMu_mk (L : FinExt k Ω) (x : XmuFE aug PYdd O θ L) :
    xmuLimToMu aug PYdd O θ hθ ι hO (xmuLimMk aug PYdd O θ L x) =
      xmuToMu aug PYdd O θ hθ ι hO L x :=
  rfl

set_option synthInstance.maxHeartbeats 400000 in
-- instance search through Mathlib's `DirectLimit` of the quotient groups `∞Ψ^{×μ}_env(J_L)`
set_option maxHeartbeats 1000000 in
-- unification of the `DirectLimit` group instances with those of the levels
theorem xmuLimToMu_injective : Function.Injective (xmuLimToMu aug PYdd O θ hθ ι hO) := by
  have hL : ∀ L, Function.Injective (xmuToMu aug PYdd O θ hθ ι hO L) := fun L =>
    Kummer.liftEquiv_injective _ _ _ _
  exact DirectLimit.lift_injective (xmuFE aug PYdd O θ)
    (fun L => (xmuToMu aug PYdd O θ hθ ι hO L ·)) (xmuToMu_compat aug PYdd O θ hθ ι hO) hL

set_option synthInstance.maxHeartbeats 400000 in
-- instance search through Mathlib's `DirectLimit` of the quotient groups `∞Ψ^{×μ}_env(J_L)`
set_option maxHeartbeats 1000000 in
-- unification of the `DirectLimit` group instances with those of the levels
theorem xmuLimToMu_surjective : Function.Surjective (xmuLimToMu aug PYdd O θ hθ ι hO) := by
  intro x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨L, a, rfl⟩ := exists_unitsLToΩ_eq (Ω := Ω) ι O hO u
  exact ⟨xmuLimMk aug PYdd O θ L (kumXmuL aug PYdd O θ L.1 a),
    xmuToMu_kumXmuL aug PYdd O θ hθ ι hO L a⟩

set_option synthInstance.maxHeartbeats 400000 in
-- instance search through Mathlib's `DirectLimit` of the quotient groups `∞Ψ^{×μ}_env(J_L)`
set_option maxHeartbeats 1000000 in
-- unification of the `DirectLimit` group instances with those of the levels
/-- **`lim_J ∞Ψ^{×μ}_env(J) ≃* O^{×μ}_{Ω'}`** (**proved** bijective). -/
def xmuLimEquiv : XmuLim aug PYdd O θ ≃* unitsMu p Ω' :=
  MulEquiv.ofBijective (xmuLimToMu aug PYdd O θ hθ ι hO)
    ⟨xmuLimToMu_injective aug PYdd O θ hθ ι hO, xmuLimToMu_surjective aug PYdd O θ hθ ι hO⟩

set_option synthInstance.maxHeartbeats 400000 in
-- instance search through Mathlib's `DirectLimit` of the quotient groups `∞Ψ^{×μ}_env(J_L)`
set_option maxHeartbeats 1000000 in
-- unification of the `DirectLimit` group instances with those of the levels
lemma xmuLimEquiv_mk (L : FinExt k Ω) (a : unitsL O L.1) :
    xmuLimEquiv aug PYdd O θ hθ ι hO (xmuLimMk aug PYdd O θ L (kumXmuL aug PYdd O θ L.1 a)) =
      QuotientGroup.mk (unitsLToΩ ι O hO L.1 a) :=
  xmuToMu_kumXmuL aug PYdd O θ hθ ι hO L a

end XmuLim

/-! ### Generic: the statement -/

section Spec

set_option linter.unusedSectionVars false

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {PX : Type} [Group PX]
  (aug : PX →* Gk k Ω) (PYdd : Subgroup PX) (O : ValuationSubring k)
  (θ : ∀ N, Cls aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N)
  {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  {Ω' : Type} [Field Ω'] [Algebra ℚ_[p] Ω'] [IsAlgClosed Ω'] [Algebra.IsAlgebraic ℚ_[p] Ω']
  (ι : k →ₐ[ℚ_[p]] Ω') (root : ℕ+ → kˣ → (kbar k Ω)ˣ)
  (hroot : ∀ (N : ℕ+) (a : kˣ),
    root N a ^ (N : ℕ) = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a)

set_option synthInstance.maxHeartbeats 400000 in
-- instance search through Mathlib's `DirectLimit` of the quotient groups `∞Ψ^{×μ}_env(J_L)`
set_option maxHeartbeats 1000000 in
-- unification of the `DirectLimit` group instances with those of the levels
/-- **The `×μ`-part over the direct limit over `J`, as a statement**, for a target group `T` with
an isomorphism `χ : T ≃* O^{×μ}_{Ω'}` and a map `κ₀ : O^×_k → T` (at the genuine objects:
`T = O^{×μ}(G_v)`, `χ = oxMuGalEquiv`, `κ₀ = cnsKv`): for some isomorphism `τ : k̄ ≅ Ω'` extending
`ι`, there is an isomorphism `Λ : lim_L ∞Ψ^{×μ}_env(J_L) ≃* T` such that `χ ∘ Λ` sends the class
of `kumXmuL a` (`a ∈ O^×_L`) to the class of `τ a`, and `Λ` sends the class of the restriction to
`J_L` of the `×μ`-Kummer class of `a ∈ O^×_k` (level `J = Π_X`) to `κ₀ a`. (The first property
determines `Λ`, since the `kumXmuL a` exhaust every level.) -/
def XmuLimSpec {T : Type} [CommGroup T] (χ : T ≃* unitsMu p Ω') (κ₀ : unitsSub O →* T) : Prop :=
  ∃ τ : kbar k Ω ≃+* Ω', (∀ x : k, τ (algebraMap k (kbar k Ω) x) = ι x) ∧
    ∃ Λ : XmuLim aug PYdd O θ ≃* T,
      (∀ (L : FinExt k Ω) (a : unitsL O L.1) (u : unitsΩ p Ω'),
        ((u : Ω'ˣ) : Ω') = τ (toKbar L.1 ((a : L.1ˣ) : L.1)) →
          χ (Λ (xmuLimMk aug PYdd O θ L (kumXmuL aug PYdd O θ L.1 a))) = QuotientGroup.mk u) ∧
      ∀ (L : FinExt k Ω) (a : unitsSub O),
        Λ (xmuLimMk aug PYdd O θ L (xmuBaseL aug PYdd O θ root hroot L.1
          (xmuOfHom (kumHom aug PYdd root hroot) (unitsSub O) le_unitsOf_envOf a))) = κ₀ a

set_option synthInstance.maxHeartbeats 400000 in
-- instance search through Mathlib's `DirectLimit` of the quotient groups `∞Ψ^{×μ}_env(J_L)`
set_option maxHeartbeats 1000000 in
-- unification of the `DirectLimit` group instances with those of the levels
/-- **`XmuLimSpec`** (**proved**: `τ = extIota`, `Λ = χ⁻¹ ∘ xmuLimEquiv`; `xmuBaseL_kum`,
`extIota_algebraMap`), given that `χ (κ₀ a)` is the class of `ι a`. -/
theorem xmuLimSpec [CharZero k] [(PYdd.map aug).FiniteIndex] (hθ : GeomNontriv aug PYdd θ)
    (hO : ∀ x : k, x ∈ O ↔ nrm p k x ≤ 1) {T : Type} [CommGroup T] (χ : T ≃* unitsMu p Ω')
    (κ₀ : unitsSub O →* T)
    (hκ₀ : ∀ (a : unitsSub O) (u : unitsΩ p Ω'), ((u : Ω'ˣ) : Ω') = ι ((a : kˣ) : k) →
      χ (κ₀ a) = QuotientGroup.mk u) :
    XmuLimSpec aug PYdd O θ ι root hroot χ κ₀ := by
  refine ⟨extIota Ω ι, extIota_algebraMap ι, (xmuLimEquiv aug PYdd O θ hθ ι hO).trans χ.symm,
    fun L a u hu => ?_, fun L a => ?_⟩
  · rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, xmuLimEquiv_mk]
    exact congrArg QuotientGroup.mk (Subtype.ext (Units.ext hu.symm))
  · rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq, xmuBaseL_kum, xmuLimEquiv_mk]
    refine (hκ₀ a _ ?_).symm
    rw [coe_unitsLToΩ]
    exact extIota_algebraMap ι _

end Spec

end Iut.Multiradial.MonoTheta

namespace Iut.Multiradial.Kummer

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN Iut.Multiradial.PrimeStrip
  Iut.Multiradial.MonoTheta Iut.Multiradial.LogShell Iut.Reconstruction Iut.Frobenioid PadicField
  NumberField KummerTheory
open TemperedFundamentalGroups (canonicalValuationSubring)

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv isAlgebraic_padicAlg

/-- `O_{K_v}` is the unit ball of the spectral norm (`mem_canonical_iff`, `hball_auto`). -/
lemma mem_canonical_iff_nrm (x : Kv D v) :
    x ∈ canonicalValuationSubring (Kv D v) ↔ nrm (pv D v) (Kv D v) x ≤ 1 :=
  (mem_canonical_iff x).trans (hball_auto x)

/-- **`∞Ψ^{×μ}_env(J_L)`** at the genuine objects. -/
abbrev xmuLV (h : ThetaYddCompatV hv) (L : FinExtV D v) : Type :=
  XmuFE (augV hv) (piYddV hv) (canonicalValuationSubring (Kv D v)) (infTheta hv h) L

/-- **The `×μ`-Kummer map of `L`** at the genuine objects. -/
abbrev kumXmuLV (h : ThetaYddCompatV hv) (L : FinExtV D v) :
    unitsL (canonicalValuationSubring (Kv D v)) L.1 →* xmuLV hv h L :=
  kumXmuL (augV hv) (piYddV hv) (canonicalValuationSubring (Kv D v)) (infTheta hv h) L.1

/-- **IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`: the `×μ`-parts over the direct limit over
`J`, and WP-GAP3's `κ` extended to an isomorphism onto `O^{×μ}(G_v)`** (WP-GAP4; for WP-iii3's
construction at the levels `J_L = aug⁻¹(G_L)` of WP-GAPJ, under `h : ThetaYddCompatV hv`).
Conjuncts, and how each holds:

1. for every finite `L/K_v` in `Ω`, the `×μ`-Kummer map `O^×_L → ∞Ψ^{×μ}_env(J_L)` is surjective
   (**proved**: `θ|_{J_L}` adds no units, WP-F2 restricted to `J_L`), and
2. its kernel is `μ(L)` (**proved**: `kum_L` injective, WP-KUMINJ for `L`);
3. (`XmuLimSpec` with `T = O^{×μ}(G_v)`, `χ = oxMuGalEquiv`, `κ₀ = cnsKv`) there are an
   isomorphism `τ : k̄ ≅ \bar{ℚ}_p` extending `ι = iotaV v` (a **choice**,
   `IsAlgClosure.equiv`) and an isomorphism `Λ : lim_L ∞Ψ^{×μ}_env(J_L) ≃* O^{×μ}(G_v)` (**proved**
   bijective) such that
   (a) under WP-A1's `oxMuGalEquiv` (local class field theory) `Λ` sends the class of
   `kumXmuL a` (`a ∈ O^×_L`) to the class of `τ a` (**by definition** of `Λ`; this determines `Λ`
   by 1.), and
   (b) `Λ` sends the restriction to any `J_L` of `kumXmuV a` (`a ∈ O^×_{K_v}`, level `J = Π_v`) to
   `cnsKv a`, i.e. to WP-GAP3's `κ (kumXmuV a)` (**proved**): `Λ` extends `κ`. (The class is
   written `xmuOfHom (kumHom …) (unitsSub O) _ a` in `XmuLimSpec`; it is `kumXmuV a` by definition.)

Injectivity of `Λ` is the level-wise kernel computation; surjectivity is the content "every unit
of `\bar{ℚ}_p` of norm `1` is, through `τ`, a unit of some finite `L/K_v` integral over
`O_{K_v}`" (spectral norm `≤ 1` iff integral over `ℤ_p`, `isIntegral_of_nrm_extIota_le_one`).
What this is **not** (module docstring): not all open `J`; built through the fields `L` and the
chosen `τ` (not the group-theoretic algorithm of Prop. 2.1 (vi); `Π_v → G_{K_v}` is not compared
with `G_v`); one isomorphism, not the poly-isomorphism. -/
def Thm311iiicXmuLimV (h : ThetaYddCompatV hv) : Prop :=
  (∀ L : FinExtV D v, Function.Surjective (kumXmuLV hv h L)) ∧
    (∀ (L : FinExtV D v) (a : unitsL (canonicalValuationSubring (Kv D v)) L.1),
      kumXmuLV hv h L a = 1 ↔ IsOfFinOrder a) ∧
    XmuLimSpec (augV hv) (piYddV hv) (canonicalValuationSubring (Kv D v)) (infTheta hv h)
      (LogLink.iotaV v) (rootV D v) rootV_pow (T := OxMuG (Gv D v))
      (oxMuGalEquiv (pv D v) (Lv D v) (PadicAlgCl (pv D v))) (cnsKv D v)

set_option maxHeartbeats 4000000 in
-- elaborating `XmuLimSpec` at the concrete `K_v`, `Π_v`
/-- **`Thm311iiicXmuLimV`** from `ThetaYddCompatV hv` and the debts `PivCountable D v`,
`PivGalSurj D v` (WP-F2's `thetaGeomNontriv`, WP-KUMINJ's `finiteIndex_map_piYddV`), with
WP-A1's local class field theory (`oxMuGalEquiv`, through WP-GAP3's `oxMuGalEquiv_cnsKv`). -/
theorem thm311iiicXmuLimV (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : Thm311iiicXmuLimV hv h := by
  haveI := finiteIndex_map_piYddV hv hc hs
  have hθ := geomNontriv_infTheta hv h (thetaGeomNontriv hv h hc hs)
  refine ⟨fun L => kumXmuL_surjective _ _ _ _ hθ L.1,
    fun L a => kumXmuL_eq_one_iff _ _ _ _ (pv D v) L.1 a,
    xmuLimSpec (augV hv) (piYddV hv) (canonicalValuationSubring (Kv D v)) (infTheta hv h)
      (LogLink.iotaV v) (rootV D v) rootV_pow hθ mem_canonical_iff_nrm
      (oxMuGalEquiv (pv D v) (Lv D v) (PadicAlgCl (pv D v))) (cnsKv D v) fun a u hu => ?_⟩
  rw [oxMuGalEquiv_cnsKv]
  exact congrArg QuotientGroup.mk (Subtype.ext (Units.ext hu.symm))

end Iut.Multiradial.Kummer

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
