/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.KummerLim
import Iut.Util.PadicPowInter

/-!
# Injectivity of the Kummer map of a `p`-adic field restricted to `Π_Ÿ` (WP-KUMINJ, generic)

Generic setting of `MonoTheta/KummerLim.lean`: fields `k ⊆ k̄ ⊆ Ω`, `aug : Π_X → G_k`, a subgroup
`Π_Ÿ ⊆ Π_X`, and the Kummer map `kumHom : k^× → ∏_N Cls_N`, `a ↦ (N ↦ [κ_N(a) ∘ aug])`, with
values in functions `Π_Ÿ → μ_N` modulo coboundaries.

* `exists_root_fixed_of_kumFam_eq_one` (**proved**): if `kumFam a N = 1`, then `a` has an `N`-th
  root in `k̄` fixed by `H = aug(Π_Ÿ)`. (If `κ_N(a)(aug g) = ζ/(aug g)(ζ)` on `Π_Ÿ`, then `αζ` is
  fixed by `H`, for `α^N = a`; roots of unity of `Ω` lie in `k̄`, `muEquiv`.)
* `finiteDimensional_fixedField_of_finiteIndex` (**proved**, `[CharZero k]`, `[IsAlgClosed Ω]`):
  if `H ⊆ G_k` has finite index, then its fixed field `L = k̄^H` is finite over `k`. (The closure
  of `H` is closed of finite index, hence open, and fixes `L`; `InfiniteGalois.isOpen_iff_finite`.)
* **`kumHom_injective`** (**proved**): if moreover `k` is finite-dimensional over `ℚ_p` (for some
  `ℚ_p`-algebra structure), `kumHom` is injective on all of `k^×`: `a` lies in `⋂_N (L^×)^N`,
  which is `1` since `L` is finite over `ℚ_p` (`Iut.Util.eq_one_of_forall_pow_eq_of_padic`).
* `finiteIndex_map_ker_prod` (**proved**, group theory): if `aug` restricted to `Ker χ` is
  surjective and `ε` takes values in a finite group, then `aug(Ker(χ, ε))` has finite index.
  This is the form in which the input `Π^tp_Y̲ = Ker χ_v ↠ G_{K_v}` is used at `v ∈ V^bad`;
  `finiteIndex_map_comap_equiv` transports it along an isomorphism (`Π_v ≅ Π^tp_v`).

Nothing here is specific to IUT; the inputs are exactly the displayed hypotheses.
-/

universe u

open KummerTheory KummerTheory.Curve

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN

section Root

variable {k Ω PX : Type u} [Field k] [Field Ω] [Algebra k Ω] [Group PX] (aug : PX →* Gk k Ω)
  (PYdd : Subgroup PX)
  (root : ℕ+ → kˣ → (kbar k Ω)ˣ)
  (hroot : ∀ (N : ℕ+) (a : kˣ),
    root N a ^ (N : ℕ) = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a)

set_option synthInstance.maxHeartbeats 400000 in
-- the action of `G_k` on `(k̄)ˣ` goes through the intermediate-field instances of `k̄ ⊆ Ω`
/-- **A trivial Kummer class on `Π_Ÿ` gives an `N`-th root fixed by `aug(Π_Ÿ)`** (**proved**). -/
theorem exists_root_fixed_of_kumFam_eq_one (a : kˣ) (N : ℕ+)
    (h : kumFam aug PYdd root hroot a N = 1) :
    ∃ β : kbar k Ω, β ^ (N : ℕ) = algebraMap k (kbar k Ω) a ∧
      ∀ g ∈ PYdd.map aug, g β = β := by
  have hmem : resAug aug PYdd (kummerCocycleK (N : ℕ) a (root N a) (hroot N a)) ∈
      cobSub aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N :=
    (QuotientGroup.eq_one_iff _).1 h
  obtain ⟨ζ, hζ⟩ := hmem
  obtain ⟨ζ', rfl⟩ := (muEquiv (k := k) (Ω := Ω) (N : ℕ)).surjective ζ
  refine ⟨((root N a * Mu.val ζ' : (kbar k Ω)ˣ) : kbar k Ω), ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, mul_pow, hroot, Mu.val_pow_n, mul_one]
    rfl
  · rintro _ ⟨g, hg, rfl⟩
    have e := congrFun hζ ⟨g, hg⟩
    change muEquiv (N : ℕ) ζ' * (psiMu (N : ℕ) (aug g) (muEquiv (N : ℕ) ζ'))⁻¹ =
      muMap (N : ℕ) (kbar k Ω) Ω (kummerFun (root N a) (smul_pow_of_pow_eq (hroot N a)) (aug g))
      at e
    rw [psiMu_muEquiv, ← muEquiv_apply, ← map_inv, ← map_mul] at e
    have e2 := congrArg (Mu.val : Mu (N : ℕ) (kbar k Ω) → (kbar k Ω)ˣ)
      ((muEquiv (k := k) (Ω := Ω) (N : ℕ)).injective e)
    rw [map_mul, map_inv, Mu.val_smul, val_kummerFun] at e2
    set A : (kbar k Ω)ˣ := root N a
    set z : (kbar k Ω)ˣ := Mu.val ζ'
    have hA : aug g • A = z * (aug g • z)⁻¹ * A := by rw [e2, div_mul_cancel]
    have hfix : aug g • (A * z) = A * z := by
      rw [smul_mul', hA]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    exact congrArg Units.val hfix

end Root

/-! ### The fixed field of a subgroup of finite index -/

section Fixed

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]

/-- **The fixed field of a subgroup of finite index of `Gal(K/k)` is finite over `k`**
(**proved**): the closure of `H` is closed of finite index, hence open, and it fixes `K^H`;
`InfiniteGalois.isOpen_iff_finite`. -/
theorem finiteDimensional_fixedField_of_finiteIndex (H : Subgroup Gal(K/k)) [H.FiniteIndex] :
    FiniteDimensional k (IntermediateField.fixedField H) := by
  rw [← InfiniteGalois.isOpen_iff_finite]
  have hle : H.topologicalClosure ≤ (IntermediateField.fixedField H).fixingSubgroup :=
    H.topologicalClosure_minimal ((IntermediateField.le_iff_le _ _).1 le_rfl)
      (InfiniteGalois.fixingSubgroup_isClosed _)
  haveI : H.topologicalClosure.FiniteIndex := Subgroup.finiteIndex_of_le H.le_topologicalClosure
  exact Subgroup.isOpen_mono hle
    (H.topologicalClosure.isOpen_of_isClosed_of_finiteIndex H.isClosed_topologicalClosure)

end Fixed

/-! ### Injectivity of the Kummer map -/

section Inj

variable {k Ω PX : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CharZero k]
  [Group PX] (aug : PX →* Gk k Ω) (PYdd : Subgroup PX)
  (root : ℕ+ → kˣ → (kbar k Ω)ˣ)
  (hroot : ∀ (N : ℕ+) (a : kˣ),
    root N a ^ (N : ℕ) = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a)

/-- **The Kummer map `k^× → ∏_N Cls_N` on `Π_Ÿ` is injective** if `k` is finite over `ℚ_p` and
`aug(Π_Ÿ)` has finite index in `G_k` (**proved**): a trivial family of classes gives `N`-th roots
of `a` in the fixed field `L = k̄^{aug(Π_Ÿ)}` for all `N` (`exists_root_fixed_of_kumFam_eq_one`);
`L` is finite over `k` (`finiteDimensional_fixedField_of_finiteIndex`), hence over `ℚ_p`, and
`⋂_N (L^×)^N = 1` (`Iut.Util.eq_one_of_forall_pow_eq_of_padic`). -/
theorem kumHom_injective (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [(PYdd.map aug).FiniteIndex] : Function.Injective (kumHom aug PYdd root hroot) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  haveI : FiniteDimensional k (IntermediateField.fixedField (PYdd.map aug)) :=
    finiteDimensional_fixedField_of_finiteIndex _
  letI : Algebra ℚ_[p] (IntermediateField.fixedField (PYdd.map aug)) :=
    ((algebraMap k (IntermediateField.fixedField (PYdd.map aug))).comp
      (algebraMap ℚ_[p] k)).toAlgebra
  haveI : IsScalarTower ℚ_[p] k (IntermediateField.fixedField (PYdd.map aug)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional ℚ_[p] (IntermediateField.fixedField (PYdd.map aug)) :=
    Module.Finite.trans k _
  have key : algebraMap k (IntermediateField.fixedField (PYdd.map aug)) a = 1 :=
    Iut.Util.eq_one_of_forall_pow_eq_of_padic p (by simp) fun N hN => by
      obtain ⟨β, hβ, hfix⟩ := exists_root_fixed_of_kumFam_eq_one aug PYdd root hroot a ⟨N, hN⟩
        (congrFun ha _)
      exact ⟨⟨β, (IntermediateField.mem_fixedField_iff _ _).2 hfix⟩, Subtype.ext hβ⟩
  exact Units.ext ((algebraMap k _).injective (by rw [key, Units.val_one, map_one]))

end Inj

/-! ### Finite index of the image of `Ker(χ, ε)` -/

/-- **`aug(Ker(χ, ε))` has finite index** if `aug` maps `Ker χ` onto `G` and `ε` takes values in a
finite group (**proved**, group theory: `Ker ε|_{Ker χ}` has finite index in `Ker χ`, and images
under surjections do not increase the index). -/
theorem finiteIndex_map_ker_prod {PX G A B : Type*} [Group PX] [Group G] [Group A] [Group B]
    [Finite B] (aug : PX →* G) (χ : PX →* A) (ε : PX →* B)
    (hs : ∀ σ : G, ∃ g ∈ χ.ker, aug g = σ) : ((χ.prod ε).ker.map aug).FiniteIndex := by
  let f : χ.ker →* G := aug.comp χ.ker.subtype
  have hf : Function.Surjective f := fun σ =>
    let ⟨g, hg, e⟩ := hs σ
    ⟨⟨g, hg⟩, e⟩
  let K : Subgroup χ.ker := (ε.comp χ.ker.subtype).ker
  haveI : K.FiniteIndex := Subgroup.finiteIndex_ker _
  haveI : (K.map f).FiniteIndex :=
    ⟨fun h0 => Subgroup.FiniteIndex.index_ne_zero (H := K)
      (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_map_dvd K hf))⟩
  refine Subgroup.finiteIndex_of_le (H := K.map f) ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨g, ?_, rfl⟩
  have hg' : ε g = 1 := hg
  change (χ.prod ε) g = 1
  rw [MonoidHom.prod_apply, Prod.mk_eq_one]
  exact ⟨g.2, hg'⟩

/-- Finite index of the image is invariant under pulling back along an isomorphism `e : P ≃* PX`
(**proved**, formal). -/
theorem finiteIndex_map_comap_equiv {P PX G : Type*} [Group P] [Group PX] [Group G] (e : P ≃* PX)
    (aug : PX →* G) (S : Subgroup PX) [(S.map aug).FiniteIndex] :
    ((S.comap e.toMonoidHom).map (aug.comp e.toMonoidHom)).FiniteIndex := by
  rwa [← Subgroup.map_map, Subgroup.map_comap_eq_self_of_surjective e.surjective]

end Iut.Multiradial.MonoTheta
