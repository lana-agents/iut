/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.KummerInj
import Iut.Util.SkipPremiseIndex

/-!
# Kummer classes at the open subgroups `J_L = aug⁻¹(G_L)`, generically (MR30 Phase I, WP-GAPJ)

Generic part of the direct limit over `J` in IUT III, Thm. 3.11 (iii)(c) (see
`Kummer/Thm311iiicLim.lean` for the genuine objects and the paper quotes). Setting (as in
`MonoTheta/KummerLim.lean`): a field `k ⊆ k̄ = kbar k Ω ⊆ Ω` (`Ω` algebraically closed), a group
`Π_X` with `aug : Π_X → G_k = Gal(k̄/k)`, a subgroup `Π_Ÿ ⊆ Π_X`.

For an intermediate field `k ⊆ L ⊆ Ω` integral over `k` this file forms:

* `fixL L ⊆ G_k`: the automorphisms of `k̄` fixing `L` pointwise (`G_L`), and the isomorphism
  `resLEquiv L : fixL L ≃* G_L = Gal(k̄_L/L)` (`k̄_L = kbar L Ω` has the same elements as `k̄`);
* `JL L = aug⁻¹(fixL L) ⊆ Π_X`, the augmentation `augL L : J_L → G_L` and `Π_Ÿ ∩ J_L`
  (`PYddL L`), i.e. the setting of `KummerLim.lean` for the field `L` and the group `J_L`;
* the restriction maps of classes `Π_Ÿ → μ_N` (modulo coboundaries) from `Π_X` to `J_L` and from
  `J_L` to `J_{L'}` (`L ⊆ L'`), generically `clsMapOf`;
* `kumL L : L^× → ∏_N Cls_L N`, the Kummer map of `L` on `Π_Ÿ ∩ J_L` (`kumHom` of
  `KummerLim.lean` for `L`), and its compatibility with the restriction maps.

Everything is defined from `aug`, `Π_Ÿ`, `L` and chosen roots (classes independent of them).
-/

noncomputable section

open KummerTheory KummerTheory.Curve

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN

universe u

/-! ### `G_L ⊆ G_k` and `G_L = Gal(k̄_L/L)` -/

section Res

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (L : IntermediateField k Ω)
  [Algebra.IsIntegral k L]

/-- `k̄_L = k̄` as sets, for `L` integral over `k`. -/
lemma mem_kbarL_iff (x : Ω) : x ∈ kbar L Ω ↔ x ∈ kbar k Ω :=
  ⟨fun h => isIntegral_trans (R := k) (A := L) x h, fun h => IsIntegral.tower_top (A := L) h⟩

/-- The identification `k̄_L = k̄` (same elements of `Ω`). -/
def kbarLEquiv : kbar L Ω ≃+* kbar k Ω where
  toFun x := ⟨x, (mem_kbarL_iff L x).1 x.2⟩
  invFun x := ⟨x, (mem_kbarL_iff L x).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma coe_kbarLEquiv (x : kbar L Ω) : ((kbarLEquiv L x : kbar k Ω) : Ω) = x := rfl

@[simp] lemma coe_kbarLEquiv_symm (x : kbar k Ω) :
    (((kbarLEquiv L).symm x : kbar L Ω) : Ω) = x := rfl

/-- **`G_L ⊆ G_k`**: the automorphisms of `k̄` fixing `L` pointwise. -/
def fixL : Subgroup (Gk k Ω) where
  carrier := {σ | ∀ x : kbar k Ω, (x : Ω) ∈ L → σ x = x}
  mul_mem' {σ τ} hσ hτ x hx := by
    change σ (τ x) = x
    rw [hτ x hx, hσ x hx]
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ x hx := by
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    exact (hσ x hx).symm

omit [Algebra.IsIntegral k L] in
lemma mem_fixL {σ : Gk k Ω} : σ ∈ fixL L ↔ ∀ x : kbar k Ω, (x : Ω) ∈ L → σ x = x := Iff.rfl

/-- `fixL` is antitone in `L`. -/
lemma fixL_anti {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L]
    [Algebra.IsIntegral k L'] (h : L ≤ L') : fixL L' ≤ fixL L :=
  fun _ hσ x hx => hσ x (h hx)

/-- `σ ∈ G_L ⊆ G_k` as an `L`-automorphism of `k̄_L`. -/
def resLFun (σ : fixL L) : Gk L Ω :=
  AlgEquiv.ofRingEquiv (f := ((kbarLEquiv L).trans (σ : Gk k Ω).toRingEquiv).trans
    (kbarLEquiv L).symm) (fun l => Subtype.ext (by
      change (((σ : Gk k Ω) ⟨(l : Ω), _⟩ : kbar k Ω) : Ω) = (l : Ω)
      rw [σ.2 ⟨(l : Ω), _⟩ l.2]))

@[simp] lemma coe_resLFun (σ : fixL L) (x : kbar L Ω) :
    ((resLFun L σ x : kbar L Ω) : Ω) = ((σ : Gk k Ω) (kbarLEquiv L x) : Ω) := rfl

/-- `τ ∈ Gal(k̄_L/L)` as an element of `G_L ⊆ G_k`. -/
def liftLFun (τ : Gk L Ω) : fixL L :=
  ⟨AlgEquiv.ofRingEquiv (f := ((kbarLEquiv L).symm.trans τ.toRingEquiv).trans (kbarLEquiv L))
    (fun c => Subtype.ext (by
      change ((τ ⟨algebraMap k Ω c, _⟩ : kbar L Ω) : Ω) = algebraMap k Ω c
      have e : (⟨algebraMap k Ω c, (mem_kbarL_iff L _).2 (algebraMap k (kbar k Ω) c).2⟩ :
          kbar L Ω) = algebraMap L (kbar L Ω) (algebraMap k L c) := Subtype.ext rfl
      rw [e, AlgEquiv.commutes]
      rfl)),
    fun x hx => Subtype.ext (by
      change ((τ ⟨(x : Ω), _⟩ : kbar L Ω) : Ω) = x
      have e : (⟨(x : Ω), (mem_kbarL_iff L _).2 x.2⟩ : kbar L Ω) =
          algebraMap L (kbar L Ω) ⟨x, hx⟩ := Subtype.ext rfl
      rw [e, AlgEquiv.commutes]
      rfl)⟩

/-- **`G_L ≃* Gal(k̄_L/L)`** (restriction to `L`-automorphisms of `k̄_L = k̄`). -/
def resLEquiv : fixL L ≃* Gk L Ω where
  toFun := resLFun L
  invFun := liftLFun L
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma coe_resLEquiv (σ : fixL L) (x : kbar L Ω) :
    ((resLEquiv L σ x : kbar L Ω) : Ω) = ((σ : Gk k Ω) (kbarLEquiv L x) : Ω) := rfl

end Res

/-! ### Values in `Ω` of the cyclotomic character and of the Kummer cocycles -/

section Values

variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] (N : ℕ) [NeZero N]

/-- The cyclotomic character `psiMu` computed in `Ω`: `σ(ζ)` for `ζ ∈ μ_N ⊆ k̄`. -/
lemma coe_val_psiMu (σ : Gk F Ω) (ζ : Mu N Ω) (y : kbar F Ω)
    (hy : (y : Ω) = ((Mu.val ζ : Ωˣ) : Ω)) :
    ((Mu.val (psiMu N σ ζ) : Ωˣ) : Ω) = (σ y : Ω) := by
  set ζ' := (muEquiv (k := F) (Ω := Ω) N).symm ζ
  have e1 : muEquiv (k := F) N ζ' = ζ := MulEquiv.apply_symm_apply _ ζ
  have e2 : ((Mu.val ζ' : (kbar F Ω)ˣ) : kbar F Ω) = y := by
    apply Subtype.ext
    rw [hy, ← e1]
    rfl
  rw [psiMu_apply]
  change ((σ ((Mu.val ζ' : (kbar F Ω)ˣ) : kbar F Ω) : kbar F Ω) : Ω) = _
  rw [e2]

omit [NeZero N] in
set_option synthInstance.maxHeartbeats 400000 in
-- the action of `G_F` on `(k̄)ˣ` goes through the intermediate-field instances of `k̄ ⊆ Ω`
/-- The Kummer cocycle computed in `Ω`: `σ(α)/α`. -/
lemma coe_val_kummerCocycleK (a : Fˣ) (α : (kbar F Ω)ˣ)
    (h : α ^ N = Units.map (algebraMap F (kbar F Ω) : F →* kbar F Ω) a) (σ : Gk F Ω) :
    ((Mu.val (kummerCocycleK N a α h σ) : Ωˣ) : Ω) =
      (σ (α : kbar F Ω) : Ω) / ((α : kbar F Ω) : Ω) := by
  change ((((σ • α / α : (kbar F Ω)ˣ)) : kbar F Ω) : Ω) = _
  rw [Units.val_div_eq_div_val, IntermediateField.coe_div]
  rfl

end Values

/-! ### Restriction of classes along a morphism of settings -/

section ClsMap

variable {PX G PX' G' : Type u} [Group PX] [Group G] [Group PX'] [Group G'] {aug : PX →* G}
  {PYdd : Subgroup PX} {aug' : PX' →* G'} {PYdd' : Subgroup PX'}
  {μ : ℕ+ → Type u} [∀ N, CommGroup (μ N)] {ψ : ∀ N, G →* MulAut (μ N)}
  {ψ' : ∀ N, G' →* MulAut (μ N)} (i : PYdd' → PYdd)
  (hi : ∀ (N : ℕ+) (g : PYdd') (ζ : μ N), ψ' N (aug' (g : PX')) ζ = ψ N (aug (i g : PX)) ζ)

/-- Restriction of functions `Π_Ÿ → μ_N` along `i : Π'_Ÿ → Π_Ÿ`. -/
def resCocOf (N : ℕ+) : (PYdd → μ N) →* (PYdd' → μ N) where
  toFun f := f ∘ i
  map_one' := rfl
  map_mul' _ _ := rfl

include hi in
lemma resCocOf_cobHom (N : ℕ+) (ζ : μ N) :
    resCocOf i N (cobHom aug PYdd ψ N ζ) = cobHom aug' PYdd' ψ' N ζ := by
  funext g
  change ζ * (ψ N (aug (i g : PX)) ζ)⁻¹ = ζ * (ψ' N (aug' (g : PX')) ζ)⁻¹
  rw [hi]

/-- **Restriction of classes** along a morphism of settings `i` compatible with the actions
(coboundaries restrict to coboundaries). -/
def clsMapOf (N : ℕ+) : Cls aug PYdd ψ N →* Cls aug' PYdd' ψ' N :=
  QuotientGroup.map _ _ (resCocOf i N) (by
    rintro _ ⟨ζ, rfl⟩
    exact ⟨ζ, (resCocOf_cobHom i hi N ζ).symm⟩)

lemma clsMapOf_mk (N : ℕ+) (f : PYdd → μ N) :
    clsMapOf i hi N (QuotientGroup.mk f) = (QuotientGroup.mk (f ∘ i) : Cls aug' PYdd' ψ' N) :=
  rfl

/-- Restriction commutes with evaluation at geometric elements. -/
lemma geomEval_clsMapOf (N : ℕ+) (g : PYdd') (hg : aug' (g : PX') = 1)
    (hg' : aug (i g : PX) = 1) (x : Cls aug PYdd ψ N) :
    geomEval g hg (clsMapOf i hi N x) = geomEval (i g) hg' x := by
  induction x using QuotientGroup.induction_on with
  | H f => rfl

/-- `clsMapOf` on all levels `N` at once. -/
def clsMapPi : (∀ N, Cls aug PYdd ψ N) →* ∀ N, Cls aug' PYdd' ψ' N :=
  MonoidHom.pi fun N => (clsMapOf i hi N).comp (Pi.evalMonoidHom _ N)

lemma clsMapPi_apply (x : ∀ N, Cls aug PYdd ψ N) (N : ℕ+) :
    clsMapPi i hi x N = clsMapOf i hi N (x N) := rfl

end ClsMap

/-! ### The level `J_L = aug⁻¹(G_L)` -/

section Level

variable {k Ω PX : Type u} [Field k] [Field Ω] [Algebra k Ω] [Group PX] (aug : PX →* Gk k Ω)
  (PYdd : Subgroup PX) (L : IntermediateField k Ω) [Algebra.IsIntegral k L]

/-- **`J_L = aug⁻¹(G_L) ⊆ Π_X`**. -/
def JL : Subgroup PX := (fixL L).comap aug

/-- **The augmentation `J_L → G_L = Gal(k̄_L/L)`** (`aug` followed by `resLEquiv`). -/
def augL : JL aug L →* Gk L Ω :=
  (resLEquiv L).toMonoidHom.comp
    ((aug.comp (JL aug L).subtype).codRestrict (fixL L) fun g => g.2)

@[simp] lemma coe_augL (g : JL aug L) (x : kbar L Ω) :
    ((augL aug L g x : kbar L Ω) : Ω) = (aug (g : PX) (kbarLEquiv L x) : Ω) := rfl

/-- **`Π_Ÿ ∩ J_L`**, as a subgroup of `J_L`. -/
def PYddL : Subgroup (JL aug L) := PYdd.comap (JL aug L).subtype

/-- The inclusion `Π_Ÿ ∩ J_L → Π_Ÿ`. -/
def inclL : PYddL aug PYdd L → PYdd := fun g => ⟨((g : JL aug L) : PX), g.2⟩

/-- Classes at the level `J_L`: functions `Π_Ÿ ∩ J_L → μ_N` modulo coboundaries, with the
cyclotomic action of `G_L`. -/
abbrev ClsL (N : ℕ+) : Type u :=
  Cls (augL aug L) (PYddL aug PYdd L) (fun N : ℕ+ => psiMu (k := L) (Ω := Ω) (N : ℕ)) N

/-- `psiMu` of `G_L` is the restriction of `psiMu` of `G_k`. -/
lemma psiMu_resLEquiv (N : ℕ) [NeZero N] (σ : fixL L) (ζ : Mu N Ω) :
    psiMu (k := L) N (resLEquiv L σ) ζ = psiMu (k := k) N (σ : Gk k Ω) ζ := by
  have hζ : ((Mu.val ζ : Ωˣ) : Ω) ∈ kbar k Ω := by
    refine IsIntegral.of_pow (NeZero.pos N) ?_
    rw [← Units.val_pow_eq_pow_val, Mu.val_pow_n, Units.val_one]
    exact isIntegral_one
  apply Mu.ext
  apply Units.ext
  rw [coe_val_psiMu N _ ζ ((kbarLEquiv L).symm ⟨_, hζ⟩) rfl,
    coe_val_psiMu N _ ζ ⟨_, hζ⟩ rfl]
  rfl

lemma psiMu_augL (N : ℕ) [NeZero N] (g : JL aug L) (ζ : Mu N Ω) :
    psiMu (k := L) N (augL aug L g) ζ = psiMu (k := k) N (aug (g : PX)) ζ :=
  psiMu_resLEquiv L N _ ζ

/-- **Restriction of classes from `Π_X` to `J_L`** (all levels `N`). -/
def resL : (∀ N, Cls aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N) →*
    ∀ N, ClsL aug PYdd L N :=
  clsMapPi (inclL aug PYdd L) fun N g ζ => psiMu_augL aug L (N : ℕ) (g : JL aug L) ζ

/-- `J_{L'} ⊆ J_L` for `L ⊆ L'`. -/
lemma JL_anti {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L] [Algebra.IsIntegral k L']
    (h : L ≤ L') : JL aug L' ≤ JL aug L :=
  fun _ hg => fixL_anti h hg

/-- The inclusion `Π_Ÿ ∩ J_{L'} → Π_Ÿ ∩ J_L` for `L ⊆ L'`. -/
def inclLL {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L] [Algebra.IsIntegral k L']
    (h : L ≤ L') : PYddL aug PYdd L' → PYddL aug PYdd L :=
  fun g => ⟨⟨((g : JL aug L') : PX), JL_anti aug h (g : JL aug L').2⟩, g.2⟩

/-- **The transition `J_L ⊇ J_{L'}`** on classes (`L ⊆ L'`; restriction). -/
def resLL {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L] [Algebra.IsIntegral k L']
    (h : L ≤ L') : (∀ N, ClsL aug PYdd L N) →* ∀ N, ClsL aug PYdd L' N :=
  clsMapPi (inclLL aug PYdd h) fun N g ζ => by
    rw [psiMu_augL, psiMu_augL]
    rfl

lemma resLL_self (x : ∀ N, ClsL aug PYdd L N) : resLL aug PYdd (le_refl L) x = x := by
  funext N
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (x N)
  simp only [resLL, clsMapPi_apply, ← hf]
  rfl

lemma resLL_resLL {L L' L'' : IntermediateField k Ω} [Algebra.IsIntegral k L]
    [Algebra.IsIntegral k L'] [Algebra.IsIntegral k L''] (h : L ≤ L') (h' : L' ≤ L'')
    (x : ∀ N, ClsL aug PYdd L N) :
    resLL aug PYdd h' (resLL aug PYdd h x) = resLL aug PYdd (h.trans h') x := by
  funext N
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (x N)
  simp only [resLL, clsMapPi_apply, ← hf]
  rfl

lemma resLL_resL {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L]
    [Algebra.IsIntegral k L'] (h : L ≤ L')
    (x : ∀ N, Cls aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N) :
    resLL aug PYdd h (resL aug PYdd L x) = resL aug PYdd L' x := by
  funext N
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (x N)
  simp only [resLL, resL, clsMapPi_apply, ← hf]
  rfl

end Level

end Iut.Multiradial.MonoTheta
