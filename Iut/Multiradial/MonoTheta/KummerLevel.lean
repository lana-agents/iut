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
Further, for `O ⊆ k` a valuation subring and `θ ∈ ∏_N Cls_N` a family of classes on `Π_Ÿ`:

* `unitsL O L` (`O^×_L`): the units `a` of `L` with `a`, `a⁻¹` integral over `O` (inside `Ω`);
* `envL`: `∞Ψ_env(J_L) = kum_L(O^×_L) · (θ|_{J_L})^ℕ` (`Env.LimN.envOf`, the construction of
  `Kummer.infPsiEnv` at `J = Π_X`, now at `J_L`), its torsion, the transition maps `torsLL`;
* `FinExt k Ω` (the finite `L/k` in `Ω`, directed), `TorsLim`: Mathlib's `DirectLimit` of the
  torsion subgroups `∞Ψ^μ_env(J_L)` along restriction.

## Results, and how they hold

* **Proved:** `resLEquiv` is an isomorphism; restriction commutes with the Kummer maps
  (`resL_kumHom`, `resLL_kumL`: both cocycles are `g ↦ aug(g)(α)/α` for the same root `α`);
  `resLL_self`, `resLL_resLL` (directed system); under `GeomNontriv θ` (no positive power of `θ`
  vanishes at all geometric elements) no positive power of `θ|_{J_L}` is a unit Kummer class
  (`resL_theta_pow_notMem`: geometric elements lie in every `J_L`); `kumL_injective` for `k`
  finite over `ℚ_p`, `L/k` finite, `aug(Π_Ÿ)` of finite index (`finiteIndex_map_augL`:
  `aug(Π_Ÿ ∩ J_L) = aug(Π_Ÿ) ∩ G_L`, then WP-KUMINJ's `kumHom_injective` for `L`);
  **`torsionOf_envL`**: `∞Ψ^μ_env(J_L) = kum_L(μ(L))`; the transitions preserve `∞Ψ_env` and its
  torsion; **`limMuEquiv`** / `limMuSpec`: `lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)`, the class of `kum_L ζ`
  going to `ζ` (every root of unity lies in the finite extension `k(ζ)`).
* **By construction / definition:** `θ` at `J_L` is the restriction of `θ`; `torsEquivL`,
  `limToMu` are formal given the proved statements.
* Not here: the comparison with general open subgroups `J` (only the `J_L = aug⁻¹(G_L)`), the
  limit of the whole monoids or of their `×μ`-parts.
-/

noncomputable section

open KummerTheory KummerTheory.Curve

namespace Iut.EtaleTheta.Env.LimN

variable {A Γ : Type*} [CommGroup A] [CommGroup Γ]

/-- **The torsion of an injective image is the image of the torsion** (**proved**): for
`φ : A →* Γ` injective and a subgroup `U ≤ A`, `(φ U)^μ = φ(U^μ)`. -/
theorem torsionOf_map_of_injective (φ : A →* Γ) (hφ : Function.Injective φ) (U : Subgroup A) :
    torsionOf (U.map φ).toSubmonoid = (torsionOf U.toSubmonoid).map φ := by
  ext c
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hc⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    rw [← orderOf_pos_iff, ← orderOf_injective φ hφ a]
    exact orderOf_pos_iff.2 hc
  · rintro ⟨a, ⟨ha, hfin⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, MonoidHom.isOfFinOrder φ hfin⟩

end Iut.EtaleTheta.Env.LimN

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

variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] (N : ℕ)

/-- The cyclotomic character `psiMu` computed in `Ω`: `σ(ζ)` for `ζ ∈ μ_N ⊆ k̄`. -/
lemma coe_val_psiMu [NeZero N] (σ : Gk F Ω) (ζ : Mu N Ω) (y : kbar F Ω)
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

/-! ### The Kummer map of `L` on `Π_Ÿ ∩ J_L`, units, theta classes -/

section KumL

variable {k Ω PX : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Group PX]
  (aug : PX →* Gk k Ω) (PYdd : Subgroup PX) (L : IntermediateField k Ω) [Algebra.IsIntegral k L]

/-- Chosen `N`-th roots in `k̄_L` of the elements of `L^×` (the classes do not depend on them). -/
def rootL (N : ℕ+) (a : Lˣ) : (kbar L Ω)ˣ := (exists_root_kbar (k := L) (Ω := Ω) N a).choose

omit [Algebra.IsIntegral k L] in
lemma rootL_pow (N : ℕ+) (a : Lˣ) :
    rootL L N a ^ (N : ℕ) = Units.map (algebraMap L (kbar L Ω) : L →* kbar L Ω) a :=
  (exists_root_kbar (k := L) (Ω := Ω) N a).choose_spec

/-- **The Kummer map of `L` on `Π_Ÿ ∩ J_L`**, `L^× → ∏_N Cls_L N` (`kumHom` of `KummerLim.lean`
for the field `L`, the group `J_L` and `augL`). -/
def kumL : Lˣ →* ∀ N, ClsL aug PYdd L N :=
  kumHom (augL aug L) (PYddL aug PYdd L) (rootL L) (rootL_pow L)

/-- **The restriction of the Kummer class of `a ∈ k^×` to `J_L` is the Kummer class of `a ∈ L^×`**
(**proved**: both cocycles are `g ↦ aug(g)(α)/α` for the same root `α ∈ k̄ = k̄_L`). -/
theorem resL_kumHom (root : ℕ+ → kˣ → (kbar k Ω)ˣ)
    (hroot : ∀ (N : ℕ+) (a : kˣ),
      root N a ^ (N : ℕ) = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a) (a : kˣ) :
    resL aug PYdd L (kumHom aug PYdd root hroot a) =
      kumL aug PYdd L (Units.map (algebraMap k L : k →* L) a) := by
  funext N
  let α' : (kbar L Ω)ˣ := Units.map ((kbarLEquiv L).symm : kbar k Ω →* kbar L Ω) (root N a)
  have hα' : α' ^ (N : ℕ) = Units.map (algebraMap L (kbar L Ω) : L →* kbar L Ω)
      (Units.map (algebraMap k L : k →* L) a) := by
    have e := congrArg (fun u : (kbar k Ω)ˣ => ((u : kbar k Ω) : Ω)) (hroot N a)
    apply Units.ext
    apply Subtype.ext
    simp only [Units.val_pow_eq_pow_val, IntermediateField.coe_pow, Units.coe_map,
      MonoidHom.coe_coe] at e ⊢
    exact e
  rw [resL, clsMapPi_apply, kumHom_apply, clsMapOf_mk, kumL,
    show kumHom (augL aug L) (PYddL aug PYdd L) (rootL L) (rootL_pow L)
      (Units.map (algebraMap k L : k →* L) a) N = kumFam (augL aug L) (PYddL aug PYdd L)
      (rootL L) (rootL_pow L) (Units.map (algebraMap k L : k →* L) a) N from rfl,
    kumFam_eq _ _ _ _ _ N α' hα']
  congr 1

/-- **Transitions of Kummer classes**: for `L ⊆ L'`, the restriction to `J_{L'}` of the Kummer
class of `a ∈ L^×` is the Kummer class of `a ∈ L'^×` (**proved**, as `resL_kumHom`). -/
theorem resLL_kumL {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L]
    [Algebra.IsIntegral k L'] (h : L ≤ L') (a : Lˣ) :
    resLL aug PYdd h (kumL aug PYdd L a) =
      kumL aug PYdd L' (Units.map (IntermediateField.inclusion h : L →* L') a) := by
  funext N
  let α' : (kbar L' Ω)ˣ := Units.map
    ((((kbarLEquiv L).trans (kbarLEquiv L').symm : kbar L Ω ≃+* kbar L' Ω)) :
      kbar L Ω →* kbar L' Ω) (rootL L N a)
  have hα' : α' ^ (N : ℕ) = Units.map (algebraMap L' (kbar L' Ω) : L' →* kbar L' Ω)
      (Units.map (IntermediateField.inclusion h : L →* L') a) := by
    have e := congrArg (fun u : (kbar L Ω)ˣ => ((u : kbar L Ω) : Ω)) (rootL_pow L N a)
    apply Units.ext
    apply Subtype.ext
    simp only [Units.val_pow_eq_pow_val, IntermediateField.coe_pow, Units.coe_map,
      MonoidHom.coe_coe] at e ⊢
    exact e
  rw [show kumL aug PYdd L' (Units.map (IntermediateField.inclusion h : L →* L') a) N =
      kumFam (augL aug L') (PYddL aug PYdd L') (rootL L') (rootL_pow L')
      (Units.map (IntermediateField.inclusion h : L →* L') a) N from rfl,
    kumFam_eq _ _ _ _ _ N α' hα', resLL, clsMapPi_apply, kumL, kumHom_apply, clsMapOf_mk]
  congr 1

end KumL


/-! ### The units `O^×_L`, the theta classes at `J_L` and `∞Ψ_env(J_L)` -/

section Units

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (O : ValuationSubring k)

variable (Ω) in
/-- `O ⊆ k`, as a subring of `Ω`. -/
def intΩ : Subring Ω := O.toSubring.map (algebraMap k Ω)

variable (L : IntermediateField k Ω)

/-- **`O^×_L`**: the units `a` of `L` such that `a` and `a⁻¹` are integral over `O` (the units of
the integral closure of `O` in `L`; for `k` a `p`-adic field and `O` its valuation ring this is
the unit group of the valuation ring of `L`, an identification which is **not** formalised). -/
def unitsL : Subgroup Lˣ where
  carrier := {a | IsIntegral (intΩ Ω O) ((a : L) : Ω) ∧
    IsIntegral (intΩ Ω O) (((a⁻¹ : Lˣ) : L) : Ω)}
  mul_mem' {a b} ha hb := ⟨by
      rw [Units.val_mul, IntermediateField.coe_mul]
      exact ha.1.mul hb.1, by
      rw [mul_inv, Units.val_mul, IntermediateField.coe_mul]
      exact ha.2.mul hb.2⟩
  one_mem' := ⟨by
      rw [Units.val_one, IntermediateField.coe_one]
      exact isIntegral_one, by
      rw [inv_one, Units.val_one, IntermediateField.coe_one]
      exact isIntegral_one⟩
  inv_mem' {a} ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

/-- Roots of unity of `L` lie in `O^×_L`. -/
lemma torsion_le_unitsL : CommGroup.torsion Lˣ ≤ unitsL O L := fun a ha => by
  obtain ⟨n, hn, han⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 ha)
  have hint : ∀ b : Lˣ, b ^ n = 1 → IsIntegral (intΩ Ω O) ((b : L) : Ω) := fun b hb =>
    IsIntegral.of_pow hn (by
      rw [← IntermediateField.coe_pow, ← Units.val_pow_eq_pow_val, hb, Units.val_one,
        IntermediateField.coe_one]
      exact isIntegral_one)
  exact ⟨hint a han, hint a⁻¹ (by rw [inv_pow, han, inv_one])⟩

/-- **The torsion of `O^×_L` is `μ(L)`**. -/
lemma torsionOf_unitsL : torsionOf (unitsL O L).toSubmonoid = CommGroup.torsion Lˣ := by
  ext a
  exact ⟨fun ha => (CommGroup.mem_torsion _).2 ha.2,
    fun ha => ⟨torsion_le_unitsL O L ha, (CommGroup.mem_torsion _).1 ha⟩⟩

variable (Ω) in
lemma isIntegral_intΩ {x : k} (hx : x ∈ O) : IsIntegral (intΩ Ω O) (algebraMap k Ω x) := by
  have hmem : algebraMap k Ω x ∈ intΩ Ω O := ⟨x, hx, rfl⟩
  exact isIntegral_algebraMap (R := intΩ Ω O) (A := Ω) (x := ⟨_, hmem⟩)

/-- `O^×_k ⊆ O^×_L`. -/
lemma map_unitsSub_le :
    (unitsSub O).map (Units.map (algebraMap k L : k →* L)) ≤ unitsL O L := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨isIntegral_intΩ Ω O ha.1, ?_⟩
  rw [← map_inv]
  exact isIntegral_intΩ Ω O ha.2

/-- `O^×_L ⊆ O^×_{L'}` for `L ⊆ L'`. -/
lemma map_unitsL_le {L L' : IntermediateField k Ω} (h : L ≤ L') :
    (unitsL O L).map (Units.map (IntermediateField.inclusion h : L →* L')) ≤ unitsL O L' := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨ha.1, ?_⟩
  rw [← map_inv]
  exact ha.2

end Units

section Env

variable {k Ω PX : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Group PX]
  (aug : PX →* Gk k Ω) (PYdd : Subgroup PX) (O : ValuationSubring k)
  (θ : ∀ N, Cls aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N)

/-- **Geometric nontriviality** of a family of classes `θ` (generic form of
`Kummer.ThetaGeomNontriv`): for every `n > 0` some `θ_N` has a value of order not dividing `n`
at a geometric element. -/
def GeomNontriv : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (N : ℕ+) (g : PYdd) (hg : aug (g : PX) = 1), geomEval g hg (θ N) ^ n ≠ 1

omit [IsAlgClosed Ω] in
/-- `GeomNontriv` for a family of classes of functions `η_N`: it suffices that for every `n > 0`
some `η_N` has a value of order not dividing `n` at a geometric element (**by definition** of
`geomEval`). -/
lemma geomNontriv_mk (η : ∀ N : ℕ+, PYdd → Mu (N : ℕ) Ω)
    (hη : ∀ n : ℕ, 0 < n → ∃ (N : ℕ+) (g : PYdd), aug (g : PX) = 1 ∧ η N g ^ n ≠ 1) :
    GeomNontriv aug PYdd (fun N => (QuotientGroup.mk (η N) :
      Cls aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N)) := fun n hn =>
  let ⟨N, g, hg, hne⟩ := hη n hn
  ⟨N, g, hg, hne⟩

variable (L : IntermediateField k Ω) [Algebra.IsIntegral k L]

/-- **`M^×_TM` at `J_L`**: the Kummer classes of `O^×_L` on `Π_Ÿ ∩ J_L`. -/
def unitKumL : Subgroup (∀ N, ClsL aug PYdd L N) := (unitsL O L).map (kumL aug PYdd L)

/-- **`∞Ψ_env` at `J_L`** (class level): the submonoid generated by `M^×_TM(J_L)` and the
restriction of `θ` to `J_L` (`Env.LimN.envOf`; same construction as `Kummer.infPsiEnv` at
`J = Π_v`). -/
def envL : Submonoid (∀ N, ClsL aug PYdd L N) :=
  envOf (unitKumL aug PYdd O L) (resL aug PYdd L θ)

omit [IsAlgClosed Ω] in
/-- A geometric element of `Π_Ÿ` lies in `Π_Ÿ ∩ J_L`. -/
def geomL (g : PYdd) (hg : aug (g : PX) = 1) : PYddL aug PYdd L :=
  ⟨⟨(g : PX), show aug (g : PX) ∈ fixL L by rw [hg]; exact one_mem _⟩, g.2⟩

omit [IsAlgClosed Ω] in
lemma augL_geomL (g : PYdd) (hg : aug (g : PX) = 1) :
    augL aug L ((geomL aug PYdd L g hg : PYddL aug PYdd L) : JL aug L) = 1 := by
  have e : (aug.comp (JL aug L).subtype).codRestrict (fixL L) (fun g => g.2)
      ((geomL aug PYdd L g hg : PYddL aug PYdd L) : JL aug L) = 1 := Subtype.ext hg
  change (resLEquiv L).toMonoidHom _ = 1
  rw [e, map_one]

/-- **No positive power of `θ|_{J_L}` is a unit Kummer class of `L`** (**proved** from
`GeomNontriv θ`; geometric elements lie in every `J_L`, the Kummer classes vanish there). -/
theorem resL_theta_pow_notMem (hθ : GeomNontriv aug PYdd θ) :
    ∀ n : ℕ, 0 < n → resL aug PYdd L θ ^ n ∉ unitKumL aug PYdd O L := by
  intro n hn
  obtain ⟨N, g, hg, hne⟩ := hθ n hn
  refine pow_notMem_of_hom ((geomEval (geomL aug PYdd L g hg) (augL_geomL aug PYdd L g hg)).comp
    (Pi.evalMonoidHom (fun N => ClsL aug PYdd L N) N)) ?_ ?_
  · rintro _ ⟨a, -, rfl⟩
    exact geomEval_kumHom (augL aug L) (PYddL aug PYdd L) (rootL L) (rootL_pow L) a N
      (geomL aug PYdd L g hg) (augL_geomL aug PYdd L g hg)
  · change geomEval (geomL aug PYdd L g hg) (augL_geomL aug PYdd L g hg)
      (resL aug PYdd L θ N) ^ n ≠ 1
    rwa [resL, clsMapPi_apply, geomEval_clsMapOf _ _ N _ _ hg]

omit [IsAlgClosed Ω] in
/-- **Injectivity of the Kummer map of `L`**: `aug(Π_Ÿ ∩ J_L)` has finite index in `G_L` if
`aug(Π_Ÿ)` has finite index in `G_k` (group theory: it is `aug(Π_Ÿ) ∩ G_L`). -/
theorem finiteIndex_map_augL [(PYdd.map aug).FiniteIndex] :
    ((PYddL aug PYdd L).map (augL aug L)).FiniteIndex := by
  have e : (PYddL aug PYdd L).map (augL aug L) =
      ((PYdd.map aug).subgroupOf (fixL L)).map
        ((resLEquiv L : fixL L ≃* Gk L Ω) : fixL L →* Gk L Ω) := by
    ext τ
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨aug (g : PX), (g : JL aug L).2⟩, ⟨(g : PX), hg, rfl⟩, rfl⟩
    · rintro ⟨σ, ⟨x, hx, hxσ⟩, rfl⟩
      refine ⟨⟨x, show aug x ∈ fixL L by rw [hxσ]; exact σ.2⟩, hx, ?_⟩
      change resLEquiv L _ = resLEquiv L σ
      congr 1
      exact Subtype.ext hxσ
  rw [e]
  constructor
  rw [Subgroup.index_map_equiv]
  exact Subgroup.FiniteIndex.index_ne_zero

/-- **The Kummer map of `L` on `Π_Ÿ ∩ J_L` is injective** (**proved**, WP-KUMINJ's
`kumHom_injective` for the field `L`), if `k` is finite over `ℚ_p`, `L` finite over `k`, and
`aug(Π_Ÿ)` has finite index in `G_k`. -/
theorem kumL_injective (p : ℕ) [Fact p.Prime] [CharZero k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [FiniteDimensional k L] [(PYdd.map aug).FiniteIndex] :
    Function.Injective (kumL aug PYdd L) := by
  letI : Algebra ℚ_[p] L := ((algebraMap k L).comp (algebraMap ℚ_[p] k)).toAlgebra
  haveI : IsScalarTower ℚ_[p] k L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional ℚ_[p] L := Module.Finite.trans k L
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  haveI := finiteIndex_map_augL aug PYdd L
  exact kumHom_injective (augL aug L) (PYddL aug PYdd L) (rootL L) (rootL_pow L) p

/-- **The torsion of `∞Ψ_env(J_L)` is the image of `μ(L)`** (**proved**): `θ` adds no torsion
(`resL_theta_pow_notMem`, generic `torsionOf_envOf`), and the Kummer map of `L` is injective
(`kumL_injective`), so the torsion of `kum_L(O^×_L)` is `kum_L(μ(L))`. -/
theorem torsionOf_envL (hθ : GeomNontriv aug PYdd θ) (p : ℕ) [Fact p.Prime] [CharZero k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [FiniteDimensional k L]
    [(PYdd.map aug).FiniteIndex] :
    torsionOf (envL aug PYdd O θ L) = (CommGroup.torsion Lˣ).map (kumL aug PYdd L) := by
  rw [envL, torsionOf_envOf (resL_theta_pow_notMem aug PYdd O θ L hθ), unitKumL,
    torsionOf_map_of_injective _ (kumL_injective aug PYdd L p), torsionOf_unitsL]

/-! #### Transitions -/

/-- `resLL` maps `M^×_TM(J_L)` into `M^×_TM(J_{L'})`. -/
lemma map_unitKumL_le {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L]
    [Algebra.IsIntegral k L'] (h : L ≤ L') :
    (unitKumL aug PYdd O L).map (resLL aug PYdd h) ≤ unitKumL aug PYdd O L' := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact ⟨_, map_unitsL_le O h ⟨a, ha, rfl⟩, (resLL_kumL aug PYdd h a).symm⟩

/-- **The transitions preserve `∞Ψ_env`**: `resLL` maps `∞Ψ_env(J_L)` into `∞Ψ_env(J_{L'})`. -/
lemma resLL_mem_envL {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L]
    [Algebra.IsIntegral k L'] (h : L ≤ L') {c : ∀ N, ClsL aug PYdd L N}
    (hc : c ∈ envL aug PYdd O θ L) : resLL aug PYdd h c ∈ envL aug PYdd O θ L' := by
  obtain ⟨u, hu, n, rfl⟩ := mem_envOf.1 hc
  rw [map_mul, map_pow, resLL_resL]
  exact mem_envOf.2 ⟨_, map_unitKumL_le aug PYdd O h ⟨u, hu, rfl⟩, n, rfl⟩

lemma resLL_mem_torsionOf {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L]
    [Algebra.IsIntegral k L'] (h : L ≤ L') {c : ∀ N, ClsL aug PYdd L N}
    (hc : c ∈ torsionOf (envL aug PYdd O θ L)) :
    resLL aug PYdd h c ∈ torsionOf (envL aug PYdd O θ L') :=
  ⟨resLL_mem_envL aug PYdd O θ h hc.1, MonoidHom.isOfFinOrder _ hc.2⟩

/-- **The transition maps of the torsion** `∞Ψ^μ_env(J_L) → ∞Ψ^μ_env(J_{L'})`. -/
def torsLL {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L]
    [Algebra.IsIntegral k L'] (h : L ≤ L') :
    torsionOf (envL aug PYdd O θ L) →* torsionOf (envL aug PYdd O θ L') :=
  ((resLL aug PYdd h).comp (torsionOf (envL aug PYdd O θ L)).subtype).codRestrict _
    fun x => resLL_mem_torsionOf aug PYdd O θ h x.2

/-- The restriction from `Π_X` maps the base `∞Ψ_env = envOf (kum(O^×_k)) θ` into `∞Ψ_env(J_L)`. -/
lemma resL_mem_envL (root : ℕ+ → kˣ → (kbar k Ω)ˣ)
    (hroot : ∀ (N : ℕ+) (a : kˣ),
      root N a ^ (N : ℕ) = Units.map (algebraMap k (kbar k Ω) : k →* kbar k Ω) a)
    {c : ∀ N, Cls aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N}
    (hc : c ∈ envOf ((unitsSub O).map (kumHom aug PYdd root hroot)) θ) :
    resL aug PYdd L c ∈ envL aug PYdd O θ L := by
  obtain ⟨u, ⟨a, ha, rfl⟩, n, rfl⟩ := mem_envOf.1 hc
  rw [map_mul, map_pow, resL_kumHom]
  exact mem_envOf.2 ⟨_, ⟨_, map_unitsSub_le O L ⟨a, ha, rfl⟩, rfl⟩, n, rfl⟩

end Env

/-! ### The direct limit over the finite extensions `L/k` (the `J_L`) -/

section Lim

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]

/-- **The index set**: the finite extensions `L/k` inside `Ω`, ordered by inclusion
(`L ≤ L'` iff `J_{L'} ⊆ J_L`). -/
def FinExt : Type u := {L : IntermediateField k Ω // FiniteDimensional k L}

instance : PartialOrder (FinExt k Ω) := Subtype.partialOrder _

instance (L : FinExt k Ω) : FiniteDimensional k L.1 := L.2

instance (L : FinExt k Ω) : Algebra.IsIntegral k L.1 := Algebra.IsIntegral.of_finite k L.1

instance : IsDirectedOrder (FinExt k Ω) :=
  ⟨fun L L' => ⟨⟨L.1 ⊔ L'.1, inferInstance⟩, le_sup_left (a := L.1), le_sup_right (b := L'.1)⟩⟩

instance : Nonempty (FinExt k Ω) := ⟨⟨⊥, inferInstance⟩⟩

variable {k Ω} [IsAlgClosed Ω] {PX : Type u} [Group PX] (aug : PX →* Gk k Ω)
  (PYdd : Subgroup PX) (O : ValuationSubring k)
  (θ : ∀ N, Cls aug PYdd (fun N : ℕ+ => psiMu (k := k) (Ω := Ω) (N : ℕ)) N)

/-- `∞Ψ^μ_env(J_L)`, indexed by `FinExt`. -/
abbrev TorsL (L : FinExt k Ω) : Type u := torsionOf (envL aug PYdd O θ L.1)

/-- The transition maps `∞Ψ^μ_env(J_L) → ∞Ψ^μ_env(J_{L'})` (restriction), indexed by `FinExt`. -/
def torsFE (L L' : FinExt k Ω) (h : L ≤ L') : TorsL aug PYdd O θ L →* TorsL aug PYdd O θ L' :=
  torsLL aug PYdd O θ (L := L.1) (L' := L'.1) h

instance : DirectedSystem (TorsL aug PYdd O θ) (fun L L' h => torsFE aug PYdd O θ L L' h) where
  map_self L x := Subtype.ext (resLL_self aug PYdd L.1 x.1)
  map_map {L'' L' L} h h' x := Subtype.ext
    (resLL_resLL aug PYdd (L := L.1) (L' := L'.1) (L'' := L''.1) h h' x.1)

/-- **`lim_{J} ∞Ψ^μ_env(J)`**: the direct limit (Mathlib's `DirectLimit`) of the torsion
subgroups `∞Ψ^μ_env(J_L)` along the restriction maps, over the finite `L/k` in `Ω`. -/
abbrev TorsLim : Type u := DirectLimit (TorsL aug PYdd O θ) (torsFE aug PYdd O θ)

/-- The class of `x ∈ ∞Ψ^μ_env(J_L)` in the direct limit. -/
def limMk (L : FinExt k Ω) (x : TorsL aug PYdd O θ L) : TorsLim aug PYdd O θ := ⟦⟨L, x⟩⟧

/-- The inclusion `μ(L) → μ(Ω)`. -/
def muIncl (L : IntermediateField k Ω) : CommGroup.torsion Lˣ →* CommGroup.torsion Ωˣ :=
  ((Units.map (L.val : L →* Ω)).comp (CommGroup.torsion Lˣ).subtype).codRestrict _ fun x =>
    (CommGroup.mem_torsion _).2
      (MonoidHom.isOfFinOrder (Units.map (L.val : L →* Ω)) ((CommGroup.mem_torsion (x : Lˣ)).1 x.2))

omit [IsAlgClosed Ω] in
lemma muIncl_injective (L : IntermediateField k Ω) : Function.Injective (muIncl L) :=
  fun _ _ hxy => Subtype.ext (Units.ext (Subtype.ext (congrArg (fun z : CommGroup.torsion Ωˣ =>
    ((z : Ωˣ) : Ω)) hxy)))

variable (hθ : GeomNontriv aug PYdd θ) (p : ℕ) [Fact p.Prime] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [(PYdd.map aug).FiniteIndex]

/-- **`μ(L) ≃* ∞Ψ^μ_env(J_L)`**, `ζ ↦ kum_L(ζ)` (from `torsionOf_envL`, `kumL_injective`). -/
def torsEquivL (L : FinExt k Ω) : CommGroup.torsion L.1ˣ ≃* TorsL aug PYdd O θ L :=
  ((CommGroup.torsion L.1ˣ).equivMapOfInjective (kumL aug PYdd L.1)
      (kumL_injective aug PYdd L.1 p)).trans
    (MulEquiv.subgroupCongr (torsionOf_envL aug PYdd O θ L.1 hθ p).symm)

lemma coe_torsEquivL (L : FinExt k Ω) (ζ : CommGroup.torsion L.1ˣ) :
    (torsEquivL aug PYdd O θ hθ p L ζ : ∀ N, ClsL aug PYdd L.1 N) = kumL aug PYdd L.1 ζ :=
  rfl

/-- The inclusion `μ(L) ⊆ μ(L')`. -/
def muLL {L L' : IntermediateField k Ω} (h : L ≤ L') :
    CommGroup.torsion Lˣ →* CommGroup.torsion L'ˣ :=
  ((Units.map (IntermediateField.inclusion h : L →* L')).comp
    (CommGroup.torsion Lˣ).subtype).codRestrict _ fun x =>
    (CommGroup.mem_torsion _).2 (MonoidHom.isOfFinOrder
      (Units.map (IntermediateField.inclusion h : L →* L'))
      ((CommGroup.mem_torsion (x : Lˣ)).1 x.2))

/-- **The Kummer isomorphisms are compatible with the transitions**: restriction
`∞Ψ^μ_env(J_L) → ∞Ψ^μ_env(J_{L'})` corresponds to the inclusion `μ(L) ⊆ μ(L')`
(**proved**, `resLL_kumL`). -/
theorem torsFE_torsEquivL (L L' : FinExt k Ω) (h : L ≤ L') (ζ : CommGroup.torsion L.1ˣ) :
    torsFE aug PYdd O θ L L' h (torsEquivL aug PYdd O θ hθ p L ζ) =
      torsEquivL aug PYdd O θ hθ p L' (muLL (L := L.1) (L' := L'.1) h ζ) :=
  Subtype.ext (resLL_kumL aug PYdd (L := L.1) (L' := L'.1) h ζ)

/-- The level-`L` map `∞Ψ^μ_env(J_L) → μ(Ω)` (inverse Kummer isomorphism, then `μ(L) ⊆ μ(Ω)`). -/
def torsToMu (L : FinExt k Ω) : TorsL aug PYdd O θ L →* CommGroup.torsion Ωˣ :=
  (muIncl L.1).comp (torsEquivL aug PYdd O θ hθ p L).symm.toMonoidHom

lemma torsToMu_compat (L L' : FinExt k Ω) (h : L ≤ L') (x : TorsL aug PYdd O θ L) :
    torsToMu aug PYdd O θ hθ p L x =
      torsToMu aug PYdd O θ hθ p L' (torsFE aug PYdd O θ L L' h x) := by
  obtain ⟨ζ, rfl⟩ := (torsEquivL aug PYdd O θ hθ p L).surjective x
  rw [torsFE_torsEquivL]
  simp only [torsToMu, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  rfl

/-- **The map `lim_J ∞Ψ^μ_env(J) → μ(Ω)`** induced by the level maps `torsToMu`. -/
def limToMu : TorsLim aug PYdd O θ →* CommGroup.torsion Ωˣ where
  toFun := DirectLimit.lift _ (fun L => (torsToMu aug PYdd O θ hθ p L ·))
    (torsToMu_compat aug PYdd O θ hθ p)
  map_one' := DirectLimit.lift_one _ _
  map_mul' := DirectLimit.lift_mul _ _

lemma limToMu_mk (L : FinExt k Ω) (x : TorsL aug PYdd O θ L) :
    limToMu aug PYdd O θ hθ p ⟦⟨L, x⟩⟧ = torsToMu aug PYdd O θ hθ p L x :=
  rfl

theorem limToMu_injective : Function.Injective (limToMu aug PYdd O θ hθ p) := by
  have hL : ∀ L, Function.Injective (torsToMu aug PYdd O θ hθ p L) := fun L =>
    (muIncl_injective L.1).comp (torsEquivL aug PYdd O θ hθ p L).symm.injective
  exact DirectLimit.lift_injective (torsFE aug PYdd O θ)
    (fun L => (torsToMu aug PYdd O θ hθ p L ·)) (torsToMu_compat aug PYdd O θ hθ p) hL

/-- **Every root of unity of `Ω` lies in a finite extension `L = k(ζ)` of `k`**, so it is
reached at some level `J_L` (**proved**). -/
theorem limToMu_surjective : Function.Surjective (limToMu aug PYdd O θ hθ p) := by
  intro ζ
  obtain ⟨n, hn, hζn⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 ζ.2)
  have hint : IsIntegral k ((ζ : Ωˣ) : Ω) := IsIntegral.of_pow hn (by
    rw [← Units.val_pow_eq_pow_val, hζn, Units.val_one]
    exact isIntegral_one)
  let L : FinExt k Ω :=
    ⟨IntermediateField.adjoin k {((ζ : Ωˣ) : Ω)}, IntermediateField.adjoin.finiteDimensional hint⟩
  have hmem : ((ζ : Ωˣ) : Ω) ∈ L.1 := IntermediateField.mem_adjoin_simple_self k _
  let z : L.1ˣ := Units.mk0 ⟨_, hmem⟩ (fun h0 => (ζ : Ωˣ).ne_zero (congrArg Subtype.val h0))
  have hz : z ∈ CommGroup.torsion L.1ˣ := (CommGroup.mem_torsion _).2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Units.ext (Subtype.ext (by
      rw [Units.val_pow_eq_pow_val, IntermediateField.coe_pow]
      change ((ζ : Ωˣ) : Ω) ^ n = 1
      rw [← Units.val_pow_eq_pow_val, hζn, Units.val_one]))⟩)
  refine ⟨⟦⟨L, torsEquivL aug PYdd O θ hθ p L ⟨z, hz⟩⟩⟧, ?_⟩
  rw [limToMu_mk]
  simp only [torsToMu, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  exact Subtype.ext (Units.ext rfl)

/-- **(bv) for the direct limit**: `lim_J ∞Ψ^μ_env(J) ≃* μ(Ω)` (all roots of unity), the class of
`kum_L(ζ)` at the level `J_L` going to `ζ`. -/
def limMuEquiv : TorsLim aug PYdd O θ ≃* CommGroup.torsion Ωˣ :=
  MulEquiv.ofBijective (limToMu aug PYdd O θ hθ p)
    ⟨limToMu_injective aug PYdd O θ hθ p, limToMu_surjective aug PYdd O θ hθ p⟩

lemma limMuEquiv_mk (L : FinExt k Ω) (x : TorsL aug PYdd O θ L) (ζ : CommGroup.torsion L.1ˣ)
    (hx : (x : ∀ N, ClsL aug PYdd L.1 N) = kumL aug PYdd L.1 ζ) :
    limMuEquiv aug PYdd O θ hθ p (limMk aug PYdd O θ L x) = muIncl L.1 ζ := by
  have e : x = torsEquivL aug PYdd O θ hθ p L ζ := Subtype.ext hx
  change limToMu aug PYdd O θ hθ p ⟦⟨L, x⟩⟧ = _
  rw [limToMu_mk, e]
  simp only [torsToMu, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]

omit [Fact p.Prime] [CharZero k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [(PYdd.map aug).FiniteIndex] in
/-- **(bv) for the direct limit, as a statement**: there is an isomorphism
`lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)` sending the class of `x ∈ ∞Ψ^μ_env(J_L)` with `x = kum_L ζ` to `ζ`
(this property determines it). Proved by `limMuSpec`. -/
def LimMuSpec : Prop :=
  ∃ e : TorsLim aug PYdd O θ ≃* CommGroup.torsion Ωˣ,
    ∀ (L : FinExt k Ω) (x : TorsL aug PYdd O θ L) (ζ : CommGroup.torsion L.1ˣ),
      (x : ∀ N, ClsL aug PYdd L.1 N) = kumL aug PYdd L.1 ζ →
        e (limMk aug PYdd O θ L x) = muIncl L.1 ζ

include hθ p in
/-- **`LimMuSpec`** (**proved**, `limMuEquiv`, `limMuEquiv_mk`). -/
theorem limMuSpec : LimMuSpec aug PYdd O θ :=
  ⟨limMuEquiv aug PYdd O θ hθ p, fun L x ζ hx => limMuEquiv_mk aug PYdd O θ hθ p L x ζ hx⟩

end Lim

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
