/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.LimN
import Iut.Multiradial.MonoTheta.ThetaMonoid

/-!
# Kummer classes of the constants in `lim_N` (MR30 Phase I, WP-iii3, generic part)

IUT II, Prop. 3.1 (i), (ii) (`references/iut2.txt`, l.5127–5215): the theta monoids contain
`M^×_TM(M^Θ_*)`, the Kummer classes of the units of the base field. WP-B1 uses, at a finite level
`N`, the Kummer cocycles `σ ↦ σ(α)/α` (`α^N = a`, `kummerCocycleK`) of the units `a ∈ O^×`
(`unitKummerGens`). This file assembles them over `N`, generically (any field `k ⊆ k̄ ⊆ Ω`, any
`aug : Π_X → G_k`, `Π_Ÿ ⊆ Π_X`), as classes in `lim_N Cls_N` (`Env/LimN.lean`).

## Constructions and inputs

* `kumFam root hroot a`: the family `N ↦ [resAug (κ_N(a))]` of classes of the Kummer cocycles of
  `a ∈ k^×` at the levels `N : ℕ+`, computed with **chosen** `N`-th roots `root N a ∈ k̄^×`
  (`hroot`: their `N`-th powers are `a`). The classes do not depend on the choice
  (`kummerCocycleK_cohomologous`).
* `kumHom root hroot : k^× →* ∏_N Cls_N` (the Kummer map to the limit);
* `unitsSub O`: the units `O^×` of a valuation subring, as a subgroup of `k^×` (its image under
  `kumHom` is `M^×_TM`, the unit part of `∞Ψ_env = M^×_TM · ∞θ^ℕ`, `Kummer/ThetaLink3.lean`).

## Results (all **proved**)

* `kummerCocycleK_cohomologous`: two `N`-th roots of `a` give cohomologous Kummer cocycles
  (their quotient is a root of unity `ζ`, and the cocycles differ by the coboundary of `ζ`);
* `kummerCocycleK_mul`, `kummerCocycleK_one`, `kummerCocycleK_apply_one`: multiplicativity,
  `κ(1, 1) = 1`, `κ(a, α)(1) = 1`;
* `geomEval_kumHom`: the Kummer classes vanish at geometric elements `g ∈ Π_Ÿ` (`aug g = 1`);
  this separates them from the theta class (`Kummer/ThetaLink3.lean`, `infTheta_pow_notMem`);
* `kumHom_mem_limSub`: the family is compatible in `N` (`transition_kummerCocycleK` of WP-B1 and
  root-independence), i.e. `kumHom` lands in `lim_N Cls_N`;
* `kumHom_mem_infPsi`: for `a ∈ O^×` and a system of monoids `S N` containing the restricted unit
  Kummer cocycles, `kumHom a ∈ lim_N S_N`; `kumHom_mem_unitsOf`: then `kumHom a` is a unit of
  `lim_N S_N` (its inverse is `kumHom a⁻¹`); `kumHom_mem_torsionOf`: for a root of unity
  `a ∈ μ(k) ⊆ O^×`, `kumHom a` lies in the torsion subgroup of `lim_N S_N`.

For a system `S N` of finite-level theta monoids, `lim_N S_N` is a group (every class has order
dividing `N`), so `kumHom_mem_unitsOf` there says no more than `kumHom_mem_infPsi`. The genuine
`∞Ψ_env = M^×_TM · ∞θ^ℕ` and the statement that the unit Kummer classes exhaust its units are in
`Kummer/ThetaLink3.lean`; the latter (`infPsiUnits_eq`) is conditional on the explicit hypothesis
`ThetaGeomNontriv` (possibly false, see `Kummer/ThetaLink3Nontriv.lean`). Injectivity of `kumHom`
(`∩_N (k^×)^N = 1` for `k` a `p`-adic field) is not proved here.
-/

noncomputable section

open KummerTheory KummerTheory.Curve

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN

universe u

section Cocycle

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (N : ℕ) [NeZero N]

set_option synthInstance.maxHeartbeats 400000 in
-- the actions of `G_k` on `k̄^×` and on `μ_N(k̄)` are found slowly
/-- **Two `N`-th roots of `a` give cohomologous Kummer cocycles**: if `α^N = β^N = a`, then
`κ(a, β) = ζ' · κ(a, α) · (σ·ζ')⁻¹` with `ζ' = (β/α)⁻¹ ∈ μ_N`. -/
theorem kummerCocycleK_cohomologous (a : kˣ) (α β : (kbar k Ω)ˣ)
    (hα : α ^ N = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a)
    (hβ : β ^ N = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a) :
    Cohomologous (psiMu N) (kummerCocycleK N a α hα) (kummerCocycleK N a β hβ) := by
  set ζ0 : Mu N (kbar k Ω) := Mu.mk (β / α) (by rw [div_pow, hα, hβ, div_self'])
  refine ⟨muEquiv N ζ0⁻¹, fun σ => ?_⟩
  change muEquiv N (kummerFun β (smul_pow_of_pow_eq hβ) σ) =
    muEquiv N ζ0⁻¹ * muEquiv N (kummerFun α (smul_pow_of_pow_eq hα) σ) *
      (psiMu N σ (muEquiv N ζ0⁻¹))⁻¹
  rw [psiMu_muEquiv, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  apply Mu.ext
  have hb : β = α * (β / α) := (mul_div_cancel α β).symm
  simp only [val_kummerFun, map_mul, map_inv, Mu.val_smul, ζ0, Mu.val_mk]
  conv_lhs => rw [hb]
  rw [smul_mul', smul_inv', smul_div']
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_div]
  abel

set_option synthInstance.maxHeartbeats 400000 in
-- as for `kummerCocycleK_cohomologous`
/-- **Multiplicativity of the Kummer cocycles**: `κ(ab, αβ) = κ(a, α) · κ(b, β)`. -/
theorem kummerCocycleK_mul (a b : kˣ) (α β : (kbar k Ω)ˣ)
    (hα : α ^ N = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a)
    (hβ : β ^ N = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) b)
    (hαβ : (α * β) ^ N = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) (a * b)) :
    kummerCocycleK N (a * b) (α * β) hαβ = kummerCocycleK N a α hα * kummerCocycleK N b β hβ := by
  funext σ
  change muEquiv N (kummerFun (α * β) (smul_pow_of_pow_eq hαβ) σ) =
    muEquiv N (kummerFun α (smul_pow_of_pow_eq hα) σ) *
      muEquiv N (kummerFun β (smul_pow_of_pow_eq hβ) σ)
  rw [← map_mul]
  congr 1
  apply Mu.ext
  simp only [val_kummerFun, map_mul]
  rw [smul_mul', mul_div_mul_comm]

set_option synthInstance.maxHeartbeats 400000 in
-- as for `kummerCocycleK_cohomologous`
/-- `κ(1, 1) = 1`. -/
theorem kummerCocycleK_one
    (h : (1 : (kbar k Ω)ˣ) ^ N = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) 1) :
    kummerCocycleK N 1 1 h = 1 := by
  funext σ
  change muEquiv N (kummerFun 1 (smul_pow_of_pow_eq h) σ) = 1
  rw [← map_one (muEquiv (k := k) (Ω := Ω) N)]
  congr 1
  apply Mu.ext
  simp only [val_kummerFun, smul_one, div_one, map_one]

set_option synthInstance.maxHeartbeats 400000 in
-- as for `kummerCocycleK_cohomologous`
/-- `κ(a, α)(1) = 1`. -/
theorem kummerCocycleK_apply_one (a : kˣ) (α : (kbar k Ω)ˣ)
    (hα : α ^ N = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a) :
    kummerCocycleK N a α hα 1 = 1 := by
  change muEquiv N (kummerFun α (smul_pow_of_pow_eq hα) 1) = 1
  rw [← map_one (muEquiv (k := k) (Ω := Ω) N)]
  congr 1
  apply Mu.ext
  simp only [val_kummerFun, one_smul, div_self', map_one]

end Cocycle

/-! ### The Kummer map to `lim_N Cls_N` -/

section Root

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

/-- **`N`-th roots exist in `k̄ ⊆ Ω`** (`k̄` is algebraically closed): every `a ∈ k^×` has an `N`-th
root in `k̄^×`. -/
lemma exists_root_kbar (N : ℕ+) (a : kˣ) :
    ∃ α : (kbar k Ω)ˣ, α ^ (N : ℕ) = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k (kbar k Ω) (a : k)) N.pos
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow N.ne_zero] at hx
    exact (map_ne_zero _).2 a.ne_zero hx.symm
  exact ⟨Units.mk0 x hx0, Units.ext (by simpa using hx)⟩

end Root

section Lim

variable {k Ω PX : Type u} [Field k] [Field Ω] [Algebra k Ω] [Group PX] (aug : PX →* Gk k Ω)
  (PYdd : Subgroup PX)

/-- The coefficient system `μ_N(Ω)`, `N : ℕ+`, with the cyclotomic action and the transitions. -/
abbrev muK (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (N : ℕ+) : Type u := Mu (N : ℕ) Ω

lemma transition_psiMu' {m n : ℕ+} (h : (m : ℕ) ∣ n) (g : Gk k Ω) (x : muK k Ω n) :
    Mu.transition h (psiMu (n : ℕ) g x) = psiMu (k := k) (m : ℕ) g (Mu.transition h x) :=
  transition_psiMu h g x

/-- Restrictions along `aug` of cohomologous cocycles of `G_k` are cohomologous. -/
lemma cohomologous_resAug {μ : Type u} [CommGroup μ] {ψ : Gk k Ω →* MulAut μ}
    {κ κ' : Gk k Ω → μ} (h : Cohomologous ψ κ κ') :
    Cohomologous (actDD aug ψ PYdd) (resAug aug PYdd κ) (resAug aug PYdd κ') :=
  let ⟨ζ, hζ⟩ := h
  ⟨ζ, fun g => hζ (aug (g : PX))⟩

variable (root : ℕ+ → kˣ → (kbar k Ω)ˣ)
  (hroot : ∀ (N : ℕ+) (a : kˣ),
    root N a ^ (N : ℕ) = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a)

/-- **The family of Kummer classes of `a ∈ k^×`** at the levels `N : ℕ+` (chosen roots; the
classes do not depend on the choice). -/
def kumFam (a : kˣ) : ∀ N : ℕ+, Cls aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N :=
  fun N => QuotientGroup.mk (resAug aug PYdd (kummerCocycleK (N : ℕ) a (root N a) (hroot N a)))

/-- `kumFam` computed with any choice of roots. -/
lemma kumFam_eq (a : kˣ) (N : ℕ+) (α : (kbar k Ω)ˣ)
    (hα : α ^ (N : ℕ) = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a) :
    kumFam aug PYdd root hroot a N =
      QuotientGroup.mk (resAug aug PYdd (kummerCocycleK (N : ℕ) a α hα)) :=
  mk_eq_of_cohomologous (cohomologous_resAug aug PYdd
    (kummerCocycleK_cohomologous (N : ℕ) a _ _ _ _))

/-- **The Kummer map `k^× →* ∏_N Cls_N`**. -/
def kumHom : kˣ →* ∀ N : ℕ+, Cls aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N where
  toFun := kumFam aug PYdd root hroot
  map_one' := by
    funext N
    rw [kumFam_eq aug PYdd root hroot 1 N 1 (by rw [one_pow, map_one]), kummerCocycleK_one,
      map_one]
    rfl
  map_mul' a b := by
    funext N
    rw [Pi.mul_apply, kumFam_eq aug PYdd root hroot (a * b) N (root N a * root N b)
      (by rw [mul_pow, hroot, hroot, map_mul]), kummerCocycleK_mul (N : ℕ) a b _ _ (hroot N a)
      (hroot N b), map_mul]
    rfl

lemma kumHom_apply (a : kˣ) (N : ℕ+) :
    kumHom aug PYdd root hroot a N =
      QuotientGroup.mk (resAug aug PYdd (kummerCocycleK (N : ℕ) a (root N a) (hroot N a))) :=
  rfl

/-- **The Kummer classes are compatible in `N`**: `kumHom a ∈ lim_N Cls_N` (WP-B1's
`transition_kummerCocycleK` and root-independence). -/
theorem kumHom_mem_limSub (a : kˣ) :
    kumHom aug PYdd root hroot a ∈
      limSub (clsTr aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ))
        (fun h => Mu.transition h) transition_psiMu') := by
  intro m n h
  rw [kumHom_apply, kumHom_apply, clsTr_mk]
  have e : (fun g => Mu.transition h (resAug aug PYdd
      (kummerCocycleK (n : ℕ) a (root n a) (hroot n a)) g)) =
      resAug aug PYdd (MonoidHom.compLeft (Mu.transition h) (Gk k Ω)
        (kummerCocycleK (n : ℕ) a (root n a) (hroot n a))) := rfl
  rw [e, transition_kummerCocycleK h a (root n a) (hroot n a)]
  exact mk_eq_of_cohomologous (cohomologous_resAug aug PYdd
    (kummerCocycleK_cohomologous (m : ℕ) a _ _ _ _))

include hroot in
/-- **The Kummer classes vanish at geometric elements**: for `g ∈ Π_Ÿ` with `aug g = 1`, the
evaluation of `kumHom a` at `g` (`geomEval`) is trivial (the Kummer cocycles factor through
`aug`). -/
theorem geomEval_kumHom (a : kˣ) (N : ℕ+) (g : PYdd) (hg : aug (g : PX) = 1) :
    geomEval g hg (kumHom aug PYdd root hroot a N) = 1 := by
  rw [kumHom_apply, geomEval_mk]
  change kummerCocycleK (N : ℕ) a (root N a) (hroot N a) (aug (g : PX)) = 1
  rw [hg]
  exact kummerCocycleK_apply_one _ a _ _

variable (O : ValuationSubring k)
  (S : ∀ N : ℕ+, Submonoid (PYdd → Mu (N : ℕ) Ω))
  (hS : ∀ (N : ℕ+) (κ : Gk k Ω → Mu (N : ℕ) Ω), κ ∈ unitKummerGens k Ω (N : ℕ) O →
    resAug aug PYdd κ ∈ S N)

include hS in
/-- **The Kummer classes of units lie in `lim_N S_N`**, for a system of monoids `S N` containing
the restricted unit Kummer cocycles (e.g. the theta monoids). -/
theorem kumHom_mem_infPsi {a : kˣ} (ha : (a : k) ∈ O ∧ ((a⁻¹ : kˣ) : k) ∈ O) :
    kumHom aug PYdd root hroot a ∈
      infPsi (fun h => Mu.transition h) transition_psiMu' S :=
  (mem_limMonoid _).2 ⟨kumHom_mem_limSub aug PYdd root hroot a, fun N =>
    ⟨_, hS N _ ⟨a, ha, root N a, hroot N a, rfl⟩, rfl⟩⟩

include hS in
/-- **The Kummer classes of units are units of `lim_N S_N`** (the inverse is `kumHom a⁻¹`). -/
theorem kumHom_mem_unitsOf {a : kˣ} (ha : (a : k) ∈ O ∧ ((a⁻¹ : kˣ) : k) ∈ O) :
    kumHom aug PYdd root hroot a ∈
      unitsOf (infPsi (fun h => Mu.transition h) transition_psiMu' S) := by
  refine ⟨kumHom_mem_infPsi aug PYdd root hroot O S hS ha, ?_⟩
  rw [← map_inv]
  exact kumHom_mem_infPsi aug PYdd root hroot O S hS ⟨by simpa using ha.2, by simpa using ha.1⟩

include hS in
/-- **The Kummer classes of roots of unity of `k` are torsion elements of `lim_N S_N`**. -/
theorem kumHom_mem_torsionOf {a : kˣ} (ha : (a : k) ∈ O ∧ ((a⁻¹ : kˣ) : k) ∈ O) {M : ℕ}
    (hM : 0 < M) (haM : a ^ M = 1) :
    kumHom aug PYdd root hroot a ∈
      torsionOf (infPsi (fun h => Mu.transition h) transition_psiMu' S) :=
  ⟨kumHom_mem_infPsi aug PYdd root hroot O S hS ha,
    isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, by rw [← map_pow, haM, map_one]⟩⟩

/-- **The units `O^×`** of a valuation subring `O ⊆ k`, as a subgroup of `k^×`. -/
def unitsSub : Subgroup kˣ where
  carrier := {a | (a : k) ∈ O ∧ ((a⁻¹ : kˣ) : k) ∈ O}
  mul_mem' ha hb := ⟨by rw [Units.val_mul]; exact O.mul_mem _ _ ha.1 hb.1, by
    rw [mul_inv, Units.val_mul]; exact O.mul_mem _ _ ha.2 hb.2⟩
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' ha := ⟨ha.2, by simpa using ha.1⟩

end Lim

end Iut.Multiradial.MonoTheta
