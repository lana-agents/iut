/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.LocalCoreSelfComm
import Iut.Multiradial.PrimeStrip.PiToGGood

/-!
# `DeltaCharacteristicEt` at every `v` ([AbsAnab] Lemmas 1.1.4 (ii), 1.3.8)

`DeltaCharacteristicEt D v` (`LocalOpenBridge.lean`) asks that every automorphism of the
profinite `π₁(X̲_v)` preserve `Δ = ker piConstX`. At `v ∉ V^bad` it follows from MR13's debt
`DeltaCharacteristic D v`; at `v ∈ V^bad` it was a separate debt. This file proves it **at every
`v`** from two named inputs about ranks of continuous homomorphisms to `ℚ_ℓ`, which are the
arithmetic inputs of Mochizuki's proof.

For a topological group `U` and a prime `ℓ` let `homRank ℓ U = dim_{ℚ_ℓ} Hom_cont(U, ℚ_ℓ)`
(`contHom`, `homRank`; `homRank_congr`: an invariant of topological groups). This is the
dimension of `U^{ab} ⊗ ℚ_ℓ` used in [AbsAnab] §1.1.

* **The group theory, proved** (`map_eq_one_iff_of_homRank`, [AbsAnab] Lemma 1.1.4 (ii) and
  the deduction of Lemma 1.3.8): let `φ : P ↠ G` be a continuous surjection from a profinite
  group to a Hausdorff group, `p ≠ ℓ` primes and `n > 0`. Assume
  - (G) every open `U ≤ G` has `homRank p U = homRank ℓ U + [G : U] · n`, and
  - (P) every open `H ≤ P` has `homRank p H - homRank ℓ H = homRank p φ(H) - homRank ℓ φ(H)`.

  Then every automorphism of `P` preserves `ker φ`. Indeed `δ(H) = homRank p H - homRank ℓ H`
  equals `[G : φ(H)] · n`, so an open `H` contains `ker φ` iff `δ(H) = [P : H] · n`
  (`ker_le_iff_index_map`; `[P : H] = [G : φ(H)] · [H ker φ : H]`). This condition is invariant
  under automorphisms, and `ker φ` is closed, so it is the intersection of the open subgroups
  containing it (`ProfiniteGrp.closedSubgroup_eq_sInf_open`).
* **Two named inputs** (both in `scripts/debts.txt`):
  - `GkHomRankPadic p k k̄` (generic; at `v`: `GkHomRankAt D v`): for `k` finite over `ℚ_p` and
    an open subgroup `U = G_{k'}` of `G_k`, `homRank p U = [k' : ℚ_p] + 1` (with
    `[k' : ℚ_p] = [G_k : U] · [k : ℚ_p]`) and `homRank ℓ U = 1` for `ℓ ≠ p`. This is local class
    field theory: `G_{k'}^{ab} ≅ (k'^×)^∧ ≅ \hat{ℤ} × μ(k') × ℤ_p^{[k' : ℚ_p]}` (Artin
    reciprocity and the structure of `O_{k'}^×`; Serre, *Local Fields*, and Neukirch, *Algebraic
    Number Theory*, II (5.7)). This is [AbsAnab] Proposition 1.2.1 (i), (ii) and the input
    "`dim_{ℚ_p}` versus `dim_{ℚ_l}`" of Lemma 1.1.4 (ii).
  - `DeltaHomRankEt D v`: for every open `H ≤ π₁(X̲_v)` and prime `ℓ ≠ p_v`, condition (P)
    above with `φ = piConstX`. Its content: Tate duality, `H²(G_{k'}, ℚ_ℓ) = 0`, makes
    `0 → Hom(G_{k'}, ℚ_ℓ) → Hom(H, ℚ_ℓ) → Hom(Δ_H, ℚ_ℓ)^{G_{k'}} → 0` exact. By [AbsAnab]
    Lemma 1.1.5 (the hypothesis (∗) of Lemma 1.1.4 for hyperbolic curves over `p`-adic
    fields: weights of the Tate modules of semi-abelian varieties, Faltings–Chai degeneration) the
    invariant parts have the same dimension for `ℓ` and `p`. The difference is needed: at
    `v ∈ V^bad` the Tate-curve covers give `Δ`-homomorphisms to both `ℚ_p` and `ℚ_ℓ` that are
    `G`-invariant, so `homRank p H ≠ homRank p φ(H)` in general.

**`deltaCharacteristicEt_of_homRank`**: `GkHomRankAt D v` and `DeltaHomRankEt D v` give
`DeltaCharacteristicEt D v`, at every `v` (in particular at `v ∈ V^bad`).
`fieldLiftEtAlg_of_autPreservesNFPoints_hj_homRank` is the field statement at `v` with this
replacing the input `DeltaCharacteristicEt`.

**Not done here:** the two inputs. This is a reduction to the arithmetic inputs of the published
proof (local class field theory; [AbsAnab] Lemma 1.1.5 with Tate duality). The group-theoretic
part of Lemma 1.3.8 is proved, not moved. The debt `DeltaCharacteristicEt` is not removed from
the ledger: its consumers still take it, and at `v ∉ V^bad` it also follows from
`DeltaCharacteristic`.
-/

open CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp Belyi Belyi.Anabelian
  Pi1.Orbifold AffOrbicurve Topology Iut.Anabelian Iut.Reconstruction
  Iut.Reconstruction.HemiGenuine Iut.Reconstruction.HemiGen Pi1.Profinite

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

/-! ### `Hom_cont(U, ℚ_ℓ)` and its dimension -/

section HomRank

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **`Hom_cont(U, ℚ_ℓ)`**: the continuous homomorphisms from `U` to the additive group `ℚ_ℓ`, a
`ℚ_ℓ`-subspace of `U → ℚ_ℓ`. -/
def contHom (U : Type*) [Group U] [TopologicalSpace U] : Submodule ℚ_[ℓ] (U → ℚ_[ℓ]) where
  carrier := {f | Continuous f ∧ ∀ x y, f (x * y) = f x + f y}
  add_mem' := by
    intro f g hf hg
    rw [Set.mem_setOf_eq] at hf hg ⊢
    refine ⟨hf.1.add hg.1, fun x y => ?_⟩
    simp only [Pi.add_apply, hf.2 x y, hg.2 x y]
    ring
  zero_mem' := by
    rw [Set.mem_setOf_eq]
    exact ⟨continuous_const, fun _ _ => by simp⟩
  smul_mem' := by
    intro c f hf
    rw [Set.mem_setOf_eq] at hf ⊢
    refine ⟨hf.1.const_smul c, fun x y => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf.2 x y]
    ring

variable {ℓ} in
lemma mem_contHom {U : Type*} [Group U] [TopologicalSpace U] {f : U → ℚ_[ℓ]} :
    f ∈ contHom ℓ U ↔ Continuous f ∧ ∀ x y, f (x * y) = f x + f y :=
  Iff.rfl

/-- **`homRank ℓ U = dim_{ℚ_ℓ} Hom_cont(U, ℚ_ℓ)`** (`= dim_{ℚ_ℓ} U^{ab} ⊗ ℚ_ℓ` for topologically
finitely generated profinite `U`; `0` if infinite). -/
def homRank (U : Type*) [Group U] [TopologicalSpace U] : ℕ :=
  Module.finrank ℚ_[ℓ] (contHom ℓ U)

/-- Precomposition with a continuous homomorphism `e : U → V`. -/
def contHomComap {U V : Type*} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]
    (e : U →* V) (he : Continuous e) : contHom ℓ V →ₗ[ℚ_[ℓ]] contHom ℓ U where
  toFun f := ⟨f.1 ∘ e, mem_contHom.2 ⟨(mem_contHom.1 f.2).1.comp he, fun x y => by
    simp only [Function.comp_apply, map_mul]
    exact (mem_contHom.1 f.2).2 _ _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **`homRank` is an invariant of topological groups.** -/
theorem homRank_congr {U V : Type*} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]
    (e : U ≃* V) (he : Continuous e) (he' : Continuous e.symm) : homRank ℓ U = homRank ℓ V := by
  refine (LinearEquiv.ofLinear (contHomComap ℓ e.symm.toMonoidHom he')
    (contHomComap ℓ e.toMonoidHom he) ?_ ?_).finrank_eq
  · refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    change f.1 (e (e.symm x)) = f.1 x
    rw [MulEquiv.apply_symm_apply]
  · refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    change f.1 (e.symm (e x)) = f.1 x
    rw [MulEquiv.symm_apply_apply]

end HomRank

/-! ### The group theory: [AbsAnab] Lemma 1.1.4 (ii) and Lemma 1.3.8 -/

section IndexMap

variable {P G : Type*} [Group P] [Group G] (φ : P →* G) (hs : Function.Surjective φ)

include hs in
/-- For `H` of finite index, `ker φ ⊆ H` iff `[G : φ(H)] = [P : H]`. -/
theorem ker_le_iff_index_map (H : Subgroup P) [H.FiniteIndex] :
    φ.ker ≤ H ↔ (H.map φ).index = H.index := by
  have h1 : (H.map φ).index = (H ⊔ φ.ker).index := by
    rw [← Subgroup.comap_map_eq, Subgroup.index_comap_of_surjective _ hs]
  have h2 := Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ φ.ker)
  have h0 : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  constructor
  · intro hk
    rw [h1, sup_eq_left.2 hk]
  · intro he
    rw [h1] at he
    rw [he, mul_eq_right₀ h0, Subgroup.relIndex_eq_one] at h2
    exact le_sup_right.trans h2

end IndexMap

section Comap

variable {P : Type*} [Group P] [TopologicalSpace P]

/-- The automorphism `α` of `P` restricted to `α⁻¹(H) ≃ H`. -/
def comapEquiv (α : P ≃ₜ* P) (H : Subgroup P) : H.comap (α : P →* P) ≃* H where
  toFun x := ⟨α x, x.2⟩
  invFun y := ⟨α.symm y, by
    change α (α.symm y) ∈ H
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (α.symm_apply_apply x)
  right_inv y := Subtype.ext (α.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul α (x : P) y)

lemma homRank_comap (ℓ : ℕ) [Fact ℓ.Prime] (α : P ≃ₜ* P) (H : Subgroup P) :
    homRank ℓ (H.comap (α : P →* P)) = homRank ℓ H :=
  homRank_congr ℓ (comapEquiv α H)
    (continuous_induced_rng.2 (α.continuous.comp continuous_subtype_val))
    (continuous_induced_rng.2 (α.symm.continuous.comp continuous_subtype_val))

end Comap

section Char

variable {P G : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (φ : P →* G) (hφ : Continuous φ) (hs : Function.Surjective φ)

variable (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (n : ℕ)

include hφ hs in
/-- `homRank p H = homRank ℓ H + [G : φ(H)] · n` for open `H`, from (G) and (P). -/
lemma homRank_eq_of_open
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → homRank p U = homRank ℓ U + U.index * n)
    (hP : ∀ H : Subgroup P, IsOpen (H : Set P) →
      homRank p H + homRank ℓ (H.map φ) = homRank ℓ H + homRank p (H.map φ))
    (H : Subgroup P) (hH : IsOpen (H : Set P)) :
    homRank p H = homRank ℓ H + (H.map φ).index * n := by
  have h1 := hP H hH
  have h2 := hG _ (isOpen_map_of_compactSpace φ hφ hs H hH)
  omega

include hφ hs in
/-- **An automorphism maps every open subgroup containing `ker φ` to one containing `ker φ`.** -/
theorem ker_le_comap_of_homRank (hn : 0 < n)
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → homRank p U = homRank ℓ U + U.index * n)
    (hP : ∀ H : Subgroup P, IsOpen (H : Set P) →
      homRank p H + homRank ℓ (H.map φ) = homRank ℓ H + homRank p (H.map φ))
    (α : P ≃ₜ* P) (H : Subgroup P) (hH : IsOpen (H : Set P)) (hk : φ.ker ≤ H) :
    φ.ker ≤ H.comap (α : P →* P) := by
  have hK : IsOpen ((H.comap (α : P →* P) : Subgroup P) : Set P) := hH.preimage α.continuous
  haveI : Finite (P ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : Finite (P ⧸ H.comap (α : P →* P)) := Subgroup.quotient_finite_of_isOpen _ hK
  haveI : (H.comap (α : P →* P)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hidx : (H.comap (α : P →* P)).index = H.index :=
    Subgroup.index_comap_of_surjective H α.surjective
  have eH := homRank_eq_of_open φ hφ hs p ℓ n hG hP H hH
  have eK := homRank_eq_of_open φ hφ hs p ℓ n hG hP _ hK
  have rp := homRank_comap p α H
  have rl := homRank_comap ℓ α H
  have hmul : ((H.comap (α : P →* P)).map φ).index * n = (H.map φ).index * n := by omega
  have hmap := Nat.eq_of_mul_eq_mul_right hn hmul
  rw [ker_le_iff_index_map φ hs (H.comap (α : P →* P)), hmap, hidx]
  exact (ker_le_iff_index_map φ hs H).1 hk

include hφ hs in
/-- **[AbsAnab] Lemma 1.1.4 (ii) + Lemma 1.3.8, group-theoretic part**: given (G) and (P), every
automorphism of the profinite group `P` preserves `ker φ`. -/
theorem map_eq_one_iff_of_homRank [TotallyDisconnectedSpace P] (hn : 0 < n)
    (hG : ∀ U : Subgroup G, IsOpen (U : Set G) → homRank p U = homRank ℓ U + U.index * n)
    (hP : ∀ H : Subgroup P, IsOpen (H : Set P) →
      homRank p H + homRank ℓ (H.map φ) = homRank ℓ H + homRank p (H.map φ))
    (α : P ≃ₜ* P) (g : P) : φ (α g) = 1 ↔ φ g = 1 := by
  have hcl : IsClosed ((φ.ker : Subgroup P) : Set P) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage hφ
  have key : ∀ (β : P ≃ₜ* P) (x : P), φ x = 1 → φ (β x) = 1 := by
    intro β x hx
    by_contra hne
    have hsInf := ProfiniteGrp.closedSubgroup_eq_sInf_open
      ({ toSubgroup := φ.ker, isClosed' := hcl } : ClosedSubgroup P)
    have hmem : β x ∉ (({ toSubgroup := φ.ker, isClosed' := hcl } : ClosedSubgroup P) :
        Subgroup P) := hne
    rw [hsInf, Subgroup.mem_sInf] at hmem
    have hex : ∃ N : Subgroup P, (IsOpen (N : Set P) ∧ φ.ker ≤ N) ∧ β x ∉ N := by
      by_contra hcon
      apply hmem
      intro N hN
      by_contra hxN
      exact hcon ⟨N, hN, hxN⟩
    obtain ⟨N, ⟨hNo, hkN⟩, hxN⟩ := hex
    exact hxN (ker_le_comap_of_homRank φ hφ hs p ℓ n hn hG hP β N hNo hkN hx)
  refine ⟨fun h => ?_, key α g⟩
  have := key α.symm (α g) h
  rwa [ContinuousMulEquiv.symm_apply_apply] at this

end Char

/-! ### The named inputs -/

/-- **Local class field theory: `dim Hom_cont(G_{k'}, ℚ_ℓ)` (named debt)**. For `k` finite over
`ℚ_p`, an algebraic closure `k̄` and an open subgroup `U = Gal(k̄ / k')` of `G_k`:
`homRank p U = [k' : ℚ_p] + 1 = [G_k : U] · [k : ℚ_p] + 1` and `homRank ℓ U = 1` for primes
`ℓ ≠ p` (`G_{k'}^{ab} ≅ \hat{ℤ} × μ(k') × ℤ_p^{[k' : ℚ_p]}`; [AbsAnab] Proposition 1.2.1). -/
def GkHomRankPadic (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (kb : Type*) [Field kb] [Algebra k kb] [IsAlgClosure k kb] :
    Prop :=
  ∀ U : Subgroup (kb ≃ₐ[k] kb), IsOpen (U : Set (kb ≃ₐ[k] kb)) →
    homRank p U = U.index * Module.finrank ℚ_[p] k + 1 ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → homRank ℓ U = 1

section Generic

variable {k : Type} [Field k] [CharZero k] (X : Orbicurve k) (p : ℕ) [Fact p.Prime]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

/-- **[AbsAnab] Lemma 1.3.8 for `π₁(X)`, `X` a model orbicurve over a `p`-adic field `k`**, from
`GkHomRankPadic` for `Gal(k̄ / k)` and the rank condition (P) for `piConstX X`. -/
theorem piConstX_map_eq_one_iff_of_homRank (hG : GkHomRankPadic p k (kbar X))
    (hP : ∀ H : Subgroup X.genuinePi1, IsOpen (H : Set X.genuinePi1) →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p →
        homRank p H + homRank ℓ (H.map (piConstX X)) =
          homRank ℓ H + homRank p (H.map (piConstX X)))
    (α : X.genuinePi1 ≃ₜ* X.genuinePi1) (g : X.genuinePi1) :
    piConstX X (α g) = 1 ↔ piConstX X g = 1 := by
  obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hne : ℓ ≠ p := by omega
  have hn : 0 < Module.finrank ℚ_[p] k := Module.finrank_pos
  have hG' : ∀ U : Subgroup (kbar X ≃ₐ[k] kbar X), IsOpen (U : Set (kbar X ≃ₐ[k] kbar X)) →
      homRank p U = homRank ℓ U + U.index * Module.finrank ℚ_[p] k := by
    intro U hU
    obtain ⟨h1, h2⟩ := hG U hU
    have h3 := h2 ℓ hne
    omega
  exact map_eq_one_iff_of_homRank (piConstX X) (continuous_piConstX X) (piConstX_surjective X)
    p ℓ _ hn hG' (fun H hH => hP H hH ℓ hne) α g

end Generic

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **`GkHomRankPadic` for `G_v = Gal(k̄ / K_v)`** (named debt, an instance of the generic
local class field theory statement). -/
abbrev GkHomRankAt : Prop :=
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  GkHomRankPadic (pv D v) (Kv D v) (kbar (Xv D v))

/-- **[AbsAnab] Lemma 1.1.5 for `π₁(X̲_v)` (named debt)**: for an open subgroup `H` of
`π₁(X̲_v)` with image `G_H` in `G_v` and a prime `ℓ ≠ p_v`,
`homRank p H - homRank p G_H = homRank ℓ H - homRank ℓ G_H` (both sides are
`dim Hom(Δ_H, -)^{G_H}`, by Tate duality `H²(G_H, ℚ_ℓ) = 0`; equal by the weight argument of
[AbsAnab] Lemma 1.1.5, the hypothesis (∗) of Lemma 1.1.4). -/
def DeltaHomRankEt : Prop :=
  ∀ H : Subgroup (Xv D v).genuinePi1, IsOpen (H : Set (Xv D v).genuinePi1) →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ pv D v →
      homRank (pv D v) H + homRank ℓ (H.map (piConstX (Xv D v))) =
        homRank ℓ H + homRank (pv D v) (H.map (piConstX (Xv D v)))

/-- **`DeltaCharacteristicEt D v` at every `v`** (in particular at `v ∈ V^bad`) from local class
field theory (`GkHomRankAt`) and [AbsAnab] Lemma 1.1.5 (`DeltaHomRankEt`), by the
group-theoretic part `map_eq_one_iff_of_homRank` of [AbsAnab] Lemmas 1.1.4 (ii), 1.3.8
(`piConstX_map_eq_one_iff_of_homRank`). -/
theorem deltaCharacteristicEt_of_homRank (hG : GkHomRankAt D v) (hP : DeltaHomRankEt D v) :
    DeltaCharacteristicEt D v := by
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  exact piConstX_map_eq_one_iff_of_homRank (Xv D v) (pv D v) hG hP

/-- **The field statement at `v` with `DeltaCharacteristicEt` replaced by its arithmetic inputs**
(`fieldLiftEtAlg_of_autPreservesNFPoints_hj`, `deltaCharacteristicEt_of_homRank`); valid at every
`v`, in particular at `v ∈ V^bad`. -/
theorem fieldLiftEtAlg_of_autPreservesNFPoints_hj_homRank (hG : GkHomRankAt D v)
    (hP : DeltaHomRankEt D v)
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))
    (hA : AutPreservesNFPointsAt D v) (hB : LocalNFStageConjAt D v) : FieldLiftEtAlg D v :=
  fieldLiftEtAlg_of_autPreservesNFPoints_hj D v (deltaCharacteristicEt_of_homRank D v hG hP)
    hDGCp hj hA hB

end AtV

end PrimeStrip

end Multiradial

end Iut
