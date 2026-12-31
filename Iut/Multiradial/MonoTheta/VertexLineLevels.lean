/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.VertexAbOpen
import Iut.Util.SkipPremiseIndex

/-!
# `VertexLineOpenV` from finite levels (MR30 Phase I, WP-VLO)

WP-VAO (`MonoTheta/VertexAbOpen.lean`) reduced `VertexAbOpenV` to the line statement
`VertexLineOpenV` (generic `CoverVertexLineOpen η PY`): for some base point `V'` and change of
base point `η`, some `p ∈ vertexGal η` generates with `[Δ_X^Θ, Δ_X^Θ]` a closed subgroup that is
relatively open in `lineSub Π^tp_Y̲` (the closure of the image of `Δ^tp_Y̲` with the commutators).

**WP-VLO does not prove `VertexLineOpenV` outright.** It proves that the profinite statement
follows from the published two-generation of `Δ_X` (`DeltaXTwoGenEtV`) and a statement about
**finite levels** (`LineLevelsV`, generic `CoverLineLevels`), and in fact in the stronger form
`lineSub Π^tp_Y̲ ≤ closure(⟨p⟩ · [Δ_X^Θ, Δ_X^Θ])` (so the relative openness is trivial).

* **Group theory** (`mem_topologicalClosure_of_levels`, **proved**, any compact group `Q` whose
  open subgroups form a basis at `1`): if `Q` has two topological generators and for cofinal
  levels `n` there are characters `ρ : Q → A` with open kernel, `n`-torsion values, at least `n²`
  values and `ρ(y) ∈ ⟨ρ(p)⟩`, then `y ∈ closure(⟨p⟩ · [Q, Q])`. (A two-generated abelian group
  of exponent dividing `n` has at most `n²` elements, `index_le_sq_of_closure_pair`; so such `ρ`
  is injective on `Q^{ab}/n`, and every open subgroup containing `⟨p⟩ · [Q, Q]` contains
  `Ker ρ` and hence `y`.)
* **Open subgroups at `1` in `Δ_U`** (`exists_openSubgroup_deltaPi`, **proved** from the Krull
  topology: fixing groups of finite subextensions, pushed to `Π_U = H ⧸ ⟨⟨S⟩⟩` by the open
  quotient map and pulled back to `Δ_U`).
* **Reduction** (`coverVertexLineOpen_of_levels`, **proved**): two topological generators of
  `Δ_X` and `CoverLineLevels η PY A` imply `CoverVertexLineOpen η PY`, with `p` the image of the
  chosen element `h` of the geometric decomposition group of `V'`. At `v ∈ V^bad`:
  `vertexLineOpenV_of_levels` (from `DeltaXTwoGenEtV` and `LineLevelsV`), and the chain
  `thetaCommTempV_of_levels`, `etThCor219Cyc_thetaClassV_of_levels`.

## The named statement `LineLevelsV` and its status

`CoverLineLevels η PY A`: some `h ∈ geomDecomp O V'` such that for every `m > 0` there are
`n > 0`, `m ∣ n`, and a homomorphism `ρ : Δ_X → A` with open kernel, values killed by `n`, at
least `n²` values, and `ρ(b̄) ∈ ⟨ρ(p̃)⟩` for every `b ∈ Δ^tp_X̲ ∩ PY` (`b̄` its image in `Δ_X`,
`p̃ = c⁻¹ h c` moved to `Δ_X`, `c = transportPi η`). `LineLevelsV hv` is its instance at
`X̲_v → X_v`, `PY = Π^tp_Y̲`, `A = E_v(Ω_v)`.

**NO published source in this form; expected true, unverified, POSSIBLY FALSE as formalised.**
Expected instance (not formalised): `ρ_n(σ) = σ(P_n) − P_n` for a point `P_n ∈ E_v(Ω_v)` with
`n P_n` the generic point (the cocycle of MR14's `cocycle`, `EtaleTheta/MulByNTorsion.lean`, which
is a homomorphism on the geometric part of `H_X`). The ingredients, with their status:

* values killed by `n` and a homomorphism on geometric elements: proved for MR14's model of
  `Ω` (`nsmul_cocycle`, `cocycle_mul`), not transported to `Ω_v = Genuine.Ω E_v` here;
* open kernel and factorisation through `Π_X` (inertia at points of `X = E ∖ {O}` fixes `P_n`):
  `[n]` is finite étale, [Silverman, AEC] Cor. III.5.4 and Thm. III.4.10(c) (not in
  `references/`); not formalised for `Ω_v`;
* at least `n²` values: the geometric Galois group of `[n]` is all of `E[n]`, of order `n²`
  ([Silverman, AEC] Thm. III.4.10(c) and Cor. III.6.4(b), not in `references/`); not formalised;
* `ρ_n(Δ^tp_Y̲) ⊆ ⟨ρ_n(p̃)⟩`: **unpublished in this form.** Expected from the Tate
  uniformisation: `[n]` factors as `E_q → E_{q^n}` (`u ↦ uⁿ`, kernel the line `μ_n`) followed by
  `E_{q^n} → E_q` (`u ↦ u`, kernel `q^ℤ/q^{nℤ}`); MR14's **proved** `zM`
  (`EtaleTheta/TemperedNGonInput.lean`: `Π^tp_Y` fixes the level `K(E_{q^n})`, `n = 2(j+1)`) puts
  `ρ_n(Δ^tp_Y̲)` into the line `μ_n ⊆ E[n]`, and for `V'` over the Gauss point `|u| = 1` the
  residue extension `k(ū^{1/n})/k(ū)` has degree `n`, so some `p̃` has `ρ_n(p̃)` generating `μ_n`
  for all `n` at once (compactness of the decomposition group). None of this (the factorisation,
  the identification of `ρ_n` on the image of `zM`, a base point over the Gauss point) is
  formalised. Model caveat as for `VertexLineOpenV` (tfg's `Π^tp`; `Vv D v` is an arbitrary
  `Classical.choose`, whence `V'` and `η`).

**Inputs actually used.** The group theory uses only the compact group `Δ_X` with its topology
(the basis of open subgroups), two topological generators and the characters `ρ`;
`CoverLineLevels` depends on the tempered side only through the images of `Δ^tp_X̲ ∩ PY` in
`Δ_X`, and on `V'`, `η` only through `p̃`. The reduction is not a proof of any statement of
[EtTh] or IUT.
-/

open scoped commutatorElement Topology

open CategoryTheory TemperedFundamentalGroups TemperedFundamentalGroups.Kummer Pi1.Orbifold
  AffOrbicurve KummerTheory KummerTheory.Curve

noncomputable section

universe u

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip

/-! ### Group theory -/

section GroupTheory


variable {Q : Type*} [Group Q]

/-- **Index bound for two-generated abelian quotients of exponent dividing `n`** (proved; group
theory). If `N ⊇ [Q, Q]` is normal, `q ^ n ∈ N` for all `q` and `a, b` generate `Q` modulo `N`,
then `[Q : N] ≤ n²`: `Q ⧸ N` is commutative, every element is `ā^i b̄^j` with `0 ≤ i, j < n`. -/
theorem index_le_sq_of_closure_pair (N : Subgroup Q) [N.Normal] (hC : commutator Q ≤ N)
    (a b : Q) (n : ℕ) (hn : 0 < n) (hpow : ∀ q : Q, q ^ n ∈ N)
    (htop : Subgroup.closure {a, b} ⊔ N = ⊤) : N.index ≤ n ^ 2 := by
  have hcomm : ∀ u v : Q ⧸ N, u * v = v * u := by
    intro u v
    induction u using QuotientGroup.induction_on with | H x => ?_
    induction v using QuotientGroup.induction_on with | H z => ?_
    have h1 : ((⁅x, z⁆ : Q) : Q ⧸ N) = 1 :=
      (QuotientGroup.eq_one_iff _).2
        (hC (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top z)))
    rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, QuotientGroup.mk_inv] at h1
    have h2 := congrArg (· * ((z : Q ⧸ N) * (x : Q ⧸ N))) h1
    simp only [one_mul] at h2
    rw [← h2]
    group
  letI G : CommGroup (Q ⧸ N) := { (inferInstance : Group (Q ⧸ N)) with mul_comm := hcomm }
  set α : Q ⧸ N := (a : Q ⧸ N)
  set β : Q ⧸ N := (b : Q ⧸ N)
  have hαn : α ^ (n : ℤ) = 1 := by
    rw [zpow_natCast]
    exact (QuotientGroup.eq_one_iff _).2 (by simpa using hpow a)
  have hβn : β ^ (n : ℤ) = 1 := by
    rw [zpow_natCast]
    exact (QuotientGroup.eq_one_iff _).2 (by simpa using hpow b)
  have hall : ∀ u : Q ⧸ N, ∃ i j : ℤ, u = α ^ i * β ^ j := by
    let M : Subgroup (Q ⧸ N) :=
      { carrier := {u | ∃ i j : ℤ, u = α ^ i * β ^ j}
        one_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
          refine ⟨i + k, j + l, ?_⟩
          rw [zpow_add, zpow_add]
          exact mul_mul_mul_comm _ _ _ _
        inv_mem' := by
          rintro _ ⟨i, j, rfl⟩
          exact ⟨-i, -j, by rw [mul_inv, zpow_neg, zpow_neg]⟩ }
    have hle : (⊤ : Subgroup Q) ≤ M.comap (QuotientGroup.mk' N) := by
      rw [← htop]
      refine sup_le ((Subgroup.closure_le _).2 ?_) ?_
      · rintro x (rfl | rfl)
        · exact ⟨1, 0, by simp [α]⟩
        · exact ⟨0, 1, by simp [β]⟩
      · intro x hx
        exact ⟨0, 0, by simpa using (QuotientGroup.eq_one_iff x).2 hx⟩
    intro u
    induction u using QuotientGroup.induction_on with | H x => exact hle (Subgroup.mem_top x)
  have hred : ∀ (γ : Q ⧸ N) (i : ℤ), γ ^ (n : ℤ) = 1 → ∃ k : Fin n, γ ^ i = γ ^ (k : ℕ) := by
    intro γ i hγ
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    refine ⟨⟨(i % n).toNat, ?_⟩, ?_⟩
    · have := Int.emod_lt_of_pos i hn'
      have h0 := Int.emod_nonneg i hn'.ne'
      omega
    · rw [zpow_eq_zpow_emod i hγ, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i hn'.ne')]
  have hsurj : Function.Surjective fun ij : Fin n × Fin n => α ^ (ij.1 : ℕ) * β ^ (ij.2 : ℕ) := by
    intro u
    obtain ⟨i, j, rfl⟩ := hall u
    obtain ⟨k, hk⟩ := hred α i hαn
    obtain ⟨l, hl⟩ := hred β j hβn
    exact ⟨(k, l), by rw [hk, hl]⟩
  rw [Subgroup.index, sq]
  have := Nat.card_le_card_of_surjective _ hsurj
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] using this


/-- **A dense subgroup and an open subgroup generate everything** (proved; topology): the join is
an open, hence closed, subgroup containing a dense set. -/
theorem closure_pair_sup_eq_top [TopologicalSpace Q] [IsTopologicalGroup Q] {a b : Q}
    (hab : Dense (Subgroup.closure {a, b} : Set Q)) (U : Subgroup Q) (hU : IsOpen (U : Set Q)) :
    Subgroup.closure {a, b} ⊔ U = ⊤ := by
  have ho : IsOpen ((Subgroup.closure {a, b} ⊔ U : Subgroup Q) : Set Q) :=
    Subgroup.isOpen_mono le_sup_right hU
  have hc := Subgroup.isClosed_of_isOpen _ ho
  rw [eq_top_iff]
  intro x _
  have : x ∈ closure (Subgroup.closure {a, b} : Set Q) := hab x
  exact (closure_minimal (fun y hy => Subgroup.mem_sup_left hy) hc) this

/-- **The line from finite levels** (proved; group theory and topology). Let `Q` be a compact
group in which open subgroups form a basis of neighbourhoods of `1`, topologically generated by two
elements `a, b`. Let `p, y ∈ Q` and suppose that for every `m > 0` there are `n > 0` with `m ∣ n`
and a homomorphism `ρ : Q → A` (`A` commutative) with open kernel, values killed by `n`, at least
`n²` values, and `ρ(y) ∈ ⟨ρ(p)⟩`. Then `y` lies in the closure of `⟨p⟩ · [Q, Q]`.

Proof: it suffices that `y ∈ W` for every open subgroup `W ⊇ ⟨p⟩ · [Q, Q]` (then
`y ∈ (U ⊔ ⟨p⟩[Q, Q]) = U · ⟨p⟩[Q, Q]` for small open `U`). Take `m = [Q : W]` and `ρ` at a level
`n` with `m ∣ n`. `N₀ = W ∩ Ker ρ` is open, contains `[Q, Q]` and all `n`-th powers, so
`[Q : N₀] ≤ n²` (`index_le_sq_of_closure_pair`, with `closure_pair_sup_eq_top`), while
`[Q : Ker ρ] = #ρ(Q) ≥ n²`; hence `Ker ρ ≤ W`. Writing `ρ(y) = ρ(p)^j`, `y p^{-j} ∈ Ker ρ ≤ W`
and `p ∈ W`, so `y ∈ W`. -/
theorem mem_topologicalClosure_of_levels [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q]
    (hbasis : ∀ U ∈ 𝓝 (1 : Q), ∃ H : Subgroup Q, IsOpen (H : Set Q) ∧ (H : Set Q) ⊆ U)
    {a b : Q} (hab : Dense (Subgroup.closure {a, b} : Set Q)) {A : Type*} [AddCommGroup A]
    (p y : Q)
    (hlev : ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ ∃ ρ : Q →* Multiplicative A,
      IsOpen (ρ.ker : Set Q) ∧ (∀ q, n • Multiplicative.toAdd (ρ q) = 0) ∧
      n ^ 2 ≤ Nat.card ρ.range ∧ ρ y ∈ Subgroup.zpowers (ρ p)) :
    y ∈ (Subgroup.zpowers p ⊔ commutator Q).topologicalClosure := by
  set S := Subgroup.zpowers p ⊔ commutator Q with hS
  have hCS : commutator Q ≤ S := le_sup_right
  haveI : S.Normal := normal_of_commutator_le hCS
  -- every open subgroup containing `S` contains `y`
  have key : ∀ W : Subgroup Q, IsOpen (W : Set Q) → S ≤ W → y ∈ W := by
    intro W hWo hSW
    have hCW : commutator Q ≤ W := hCS.trans hSW
    haveI : W.Normal := normal_of_commutator_le hCW
    haveI : Finite (Q ⧸ W) := Subgroup.quotient_finite_of_isOpen W hWo
    have hm : 0 < W.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    obtain ⟨n, hn, hmn, ρ, hρo, hρn, hρc, hρy⟩ := hlev W.index hm
    set N0 := W ⊓ ρ.ker with hN0
    have hCK : commutator Q ≤ ρ.ker := Abelianization.commutator_subset_ker ρ
    haveI : N0.Normal := Subgroup.normal_inf_normal W ρ.ker
    have hpow : ∀ q : Q, q ^ n ∈ N0 := by
      intro q
      refine ⟨?_, ?_⟩
      · obtain ⟨k, hk⟩ := hmn
        rw [hk, pow_mul]
        exact Subgroup.pow_mem _ (Subgroup.pow_index_mem W q) k
      · change q ^ n ∈ ρ.ker
        rw [MonoidHom.mem_ker, map_pow]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow]
        exact hρn q
    have htop := closure_pair_sup_eq_top hab N0 (hWo.inter hρo)
    have hle := index_le_sq_of_closure_pair N0 (le_inf hCW hCK) a b n hn hpow htop
    have hK : ρ.ker.index = Nat.card ρ.range := Subgroup.index_ker ρ
    have hrel := Subgroup.relIndex_mul_index (inf_le_right : N0 ≤ ρ.ker)
    have hKpos : 0 < ρ.ker.index := by
      rw [hK]
      exact lt_of_lt_of_le (by positivity) hρc
    have h1 : N0.relIndex ρ.ker = 1 := by
      have h3 : N0.relIndex ρ.ker * ρ.ker.index ≤ 1 * ρ.ker.index := by
        rw [hrel, one_mul, hK]
        exact hle.trans hρc
      have := Nat.le_of_mul_le_mul_right h3 hKpos
      have h0 : N0.relIndex ρ.ker ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hrel
        haveI := Subgroup.quotient_finite_of_isOpen N0 (hWo.inter hρo)
        exact Subgroup.index_ne_zero_of_finite (H := N0) hrel.symm
      omega
    have hKW : ρ.ker ≤ W := (Subgroup.relIndex_eq_one.1 h1).trans inf_le_left
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hρy
    have hyp : y * p ^ (-j) ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_zpow, ← hj, zpow_neg, mul_inv_cancel]
    have hp : p ∈ W := hSW (Subgroup.mem_sup_left (Subgroup.mem_zpowers p))
    have := W.mul_mem (hKW hyp) (W.zpow_mem hp j)
    simpa using this
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff_nhds]
  intro t ht
  have h1 : (fun u : Q => u * y) ⁻¹' t ∈ 𝓝 (1 : Q) := by
    apply (continuous_mul_const y).continuousAt.preimage_mem_nhds
    simpa using ht
  obtain ⟨H, hHo, hHt⟩ := hbasis _ h1
  have hyW := key (H ⊔ S) (Subgroup.isOpen_mono le_sup_left hHo) le_sup_right
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hyW
  obtain ⟨h, hh, s, hs, rfl⟩ := hyW
  refine ⟨s, ?_, hs⟩
  have := hHt (H.inv_mem hh)
  simpa [mul_assoc] using this

/-- **Finite-level data for `p` and a set `Y`** (a `Prop` definition): for every `m > 0` some
level `n > 0` with `m ∣ n` and a homomorphism `ρ : Q → A` with open kernel, values killed by `n`,
at least `n²` values and `ρ(Y) ⊆ ⟨ρ(p)⟩`. -/
def LevelsData (Q : Type*) [Group Q] [TopologicalSpace Q] (A : Type*) [AddCommGroup A] (p : Q)
    (Y : Set Q) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ m ∣ n ∧ ∃ ρ : Q →* Multiplicative A,
    IsOpen (ρ.ker : Set Q) ∧ (∀ q, n • Multiplicative.toAdd (ρ q) = 0) ∧
    n ^ 2 ≤ Nat.card ρ.range ∧ ∀ y ∈ Y, ρ y ∈ Subgroup.zpowers (ρ p)

/-- **The line from finite levels, pushed to a quotient** (proved): under the hypotheses of
`mem_topologicalClosure_of_levels` for all `y ∈ Y`, the image of `Y` under a continuous
homomorphism `f : Q → Q'` lies in the closure of `⟨f p⟩ · [Q', Q']`. -/
theorem map_le_topologicalClosure_of_levels [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q]
    (hbasis : ∀ U ∈ 𝓝 (1 : Q), ∃ H : Subgroup Q, IsOpen (H : Set Q) ∧ (H : Set Q) ⊆ U)
    {a b : Q} (hab : Dense (Subgroup.closure {a, b} : Set Q)) {A : Type*} [AddCommGroup A]
    {p : Q} {Y : Set Q} (hY : LevelsData Q A p Y) {Q' : Type*} [Group Q'] [TopologicalSpace Q']
    [IsTopologicalGroup Q']
    (f : Q →* Q') (hf : Continuous f) {y : Q} (hy : y ∈ Y) :
    f y ∈ (Subgroup.zpowers (f p) ⊔ commutator Q').topologicalClosure := by
  have hle : Subgroup.zpowers p ⊔ commutator Q ≤
      (Subgroup.zpowers (f p) ⊔ commutator Q').topologicalClosure.comap f := by
    refine sup_le ((Subgroup.zpowers_le).2 ?_) ?_
    · exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
    · rw [commutator_def, Subgroup.commutator_le]
      intro x _ z _
      change f ⁅x, z⁆ ∈ (Subgroup.zpowers (f p) ⊔ commutator Q').topologicalClosure
      rw [map_commutatorElement]
      exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
  have hcl := Subgroup.topologicalClosure_minimal _ hle
    ((Subgroup.isClosed_topologicalClosure _).preimage hf)
  refine hcl (mem_topologicalClosure_of_levels hbasis hab (A := A) p y fun m hm => ?_)
  obtain ⟨n, hn, hmn, ρ, h1, h2, h3, h4⟩ := hY m hm
  exact ⟨n, hn, hmn, ρ, h1, h2, h3, h4 y hy⟩

end GroupTheory

/-! ### Open subgroups of `Δ_U` -/

section OpenSub

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]

set_option synthInstance.maxHeartbeats 400000 in
-- the topologies of `H`, `Π` and `Δ` are slow to synthesize
/-- **Open subgroups form a basis at `1` in `Δ_U`** (proved): a neighbourhood of `1` contains the
preimage in `Δ_U` of the image in `Π_U = H ⧸ ⟨⟨S⟩⟩` of `H ∩ Gal(Ω/E)` for a finite subextension
`E` (Krull topology, `krullTopology_mem_nhds_one_iff`), an open subgroup (the quotient map is
open). -/
theorem exists_openSubgroup_deltaPi (D : GaloisData k t) (U : Set (deltaPi D))
    (hU : U ∈ 𝓝 (1 : deltaPi D)) :
    ∃ H : Subgroup (deltaPi D), IsOpen (H : Set (deltaPi D)) ∧ (H : Set (deltaPi D)) ⊆ U := by
  obtain ⟨U1, hU1, hU1U⟩ := mem_nhds_subtype _ _ _ |>.1 hU
  have h2 : (QuotientGroup.mk : D.H → Pi D) ⁻¹' U1 ∈ 𝓝 (1 : D.H) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds hU1
  obtain ⟨U2, hU2, hU2U⟩ := mem_nhds_subtype _ _ _ |>.1 h2
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff (K₀ k t) Ω U2).1 hU2
  let H1 : Subgroup D.H := E.fixingSubgroup.comap D.H.subtype
  have hH1 : IsOpen (H1 : Set D.H) :=
    (IntermediateField.fixingSubgroup_isOpen E).preimage continuous_subtype_val
  let H2 : Subgroup (Pi D) := H1.map (QuotientGroup.mk' _)
  have hH2 : IsOpen (H2 : Set (Pi D)) := by
    rw [Subgroup.coe_map]
    exact QuotientGroup.isOpenMap_coe _ hH1
  refine ⟨H2.comap (deltaPi D).subtype, hH2.preimage continuous_subtype_val, ?_⟩
  rintro x ⟨h, hh, hx⟩
  apply hU1U
  change (deltaPi D).subtype x ∈ U1
  rw [← hx]
  exact hU2U (hEU hh)

end OpenSub

/-! ### Generic statements -/

section Generic

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  {D₁ D₂ : GaloisData k t} (hH : D₁.H ≤ D₂.H) (hHL : D₁.HL ≤ D₂.HL)
  (O : ValuationSubring k) {V : ValuationSubring Ω} (hV : V.comap (algebraMap k Ω) = O)
  {V' : ValuationSubring Ω} (hV' : V'.comap (algebraMap k Ω) = O)
  (η : tempFibre O D₁.R D₁.A V hV ≅ tempFibre O D₁.R D₁.A V' hV')

/-- **The statement `CoverLineLevels η PY A`** (a `Prop` definition, not proved here): some `h`
in the geometric decomposition group of `V'` such that at cofinal levels `n` some homomorphism
`ρ : Δ_X → A` with open kernel, values killed by `n` and at least `n²` values maps the image of
every `b ∈ Δ^tp_X̲ ∩ PY` into the cyclic group generated by `ρ(p̃)`, `p̃` the image of `h` moved
along `η`. Expected instance and status: module docstring. -/
def CoverLineLevels (PY : Subgroup (TempPi D₁ O V hV)) (A : Type*) [AddCommGroup A] : Prop :=
  ∃ h : geomDecomp D₁ V', LevelsData (deltaPi D₂) A
    (coverDeltaMap hH hHL (vertexDelta O hV hV' η h))
    ((PY.comap (augT D₁ O V hV).ker.subtype).map
      ((coverDeltaMap hH hHL).comp (tempToDelta O V hV)) : Set (deltaPi D₂))

set_option synthInstance.maxHeartbeats 400000 in
-- the topologies of `Δ` and `Δ_X^Θ` are slow to synthesize
/-- **`CoverVertexLineOpen η PY` from two generators of `Δ_X` and `CoverLineLevels η PY A`**
(proved). With `p = vertexHom η h`: every image `b̄` of `b ∈ Δ^tp_X̲ ∩ PY` lies in the closure of
`⟨p̃⟩ · [Δ_X, Δ_X]` (`mem_topologicalClosure_of_levels`, `exists_openSubgroup_deltaPi`,
`compactSpace_deltaPi`); its image under the continuous `Δ_X ↠ Δ_X^Θ` lies in the closure `P` of
`⟨p⟩ · [Δ_X^Θ, Δ_X^Θ]` (`map_le_topologicalClosure_of_levels`). So `lineSub PY ≤ P`, and the
preimage of `P` in `lineSub PY` is everything, in particular open. -/
theorem coverVertexLineOpen_of_levels
    (h2 : ∃ a b : deltaPi D₂, Dense (Subgroup.closure {a, b} : Set (deltaPi D₂)))
    (PY : Subgroup (TempPi D₁ O V hV)) {A : Type*} [AddCommGroup A]
    (h : CoverLineLevels hH hHL O hV hV' η PY A) :
    CoverVertexLineOpen hH hHL O hV hV' η PY := by
  haveI : CompactSpace (deltaPi D₂) := compactSpace_deltaPi D₂
  obtain ⟨a, b, hab⟩ := h2
  obtain ⟨g, hg⟩ := h
  have hcont : Continuous (toDeltaTheta D₂) := QuotientGroup.continuous_mk
  have hmap := fun {y} (hy : y ∈ _) => map_le_topologicalClosure_of_levels
    (exists_openSubgroup_deltaPi D₂) hab hg (toDeltaTheta D₂) hcont hy
  have hline : lineSub hH hHL O hV PY ≤ (Subgroup.zpowers (vertexHom hH hHL O hV hV' η g) ⊔
      commutator (deltaTheta D₂)).topologicalClosure := by
    refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_)
      (Subgroup.isClosed_topologicalClosure _)
    · rintro _ ⟨bb, hb, rfl⟩
      exact hmap ⟨bb, hb, rfl⟩
    · exact le_sup_right.trans (Subgroup.le_topologicalClosure _)
  refine ⟨vertexHom hH hHL O hV hV' η g, ⟨g, rfl⟩, ?_⟩
  have hu : (lineSub hH hHL O hV PY).subtype ⁻¹' ((Subgroup.zpowers
      (vertexHom hH hHL O hV hV' η g) ⊔ commutator (deltaTheta D₂)).topologicalClosure :
        Set (deltaTheta D₂)) = Set.univ :=
    Set.eq_univ_of_forall fun x => hline x.2
  rw [hu]
  exact isOpen_univ

end Generic

/-! ### At `v ∈ V^bad` -/

section Genuine

open NumberField

attribute [local instance] Classical.propDecidable

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-- The points of the elliptic curve `E_v` of `X_v` over `Ω_v` (the value group of the expected
characters of `LineLevelsV`: the `[n]`-division cocycles land in `E_v[n]`). -/
abbrev EvPt (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E)) : Type :=
  WeierstrassCurve.Affine.Point ((Xv D v).E.toAffine.baseChange (OmV D v))

/-- **Named statement `LineLevelsV`** (NO published source in this form; expected true,
unverified, POSSIBLY FALSE as formalised): for some base point `V'` of `Ω_v` over `O_v` and some
`η : F_{Vv} ≅ F_{V'}`, `CoverLineLevels η Π^tp_Y̲ E_v(Ω_v)` at `X̲_v → X_v`. Expected instance (the
`[n]`-division cocycles), the published ingredients and the unpublished one (the image of
`Δ^tp_Y̲` in the line generated by a decomposition element at the Gauss point): module
docstring. -/
def LineLevelsV (hv : v ∈ D.VBad) : Prop :=
  ∃ (V' : ValuationSubring (OmV D v))
    (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v))
    (η : tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Vv D v)
      (Vv_comap D v) ≅ tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A V'
        hV'),
    CoverLineLevels (DGv_H_le (D := D) (v := v)) DGv_HL_le
      (canonicalValuationSubring (Kv D v)) (Vv_comap D v) hV' η (piYTemp hv) (EvPt D v)

variable {hv : v ∈ D.VBad}

/-- **`VertexLineOpenV` from `DeltaXTwoGenEtV` and `LineLevelsV`** (proved; a reduction, not a
proof of `VertexLineOpenV` outright): `coverVertexLineOpen_of_levels` with the two generators of
`twoGen_deltaX_of_etale`. Inputs: `DeltaXTwoGenEtV` (published modulo a non-formalised
identification) and `LineLevelsV` (no published source, possibly false as formalised). -/
theorem vertexLineOpenV_of_levels (h2 : DeltaXTwoGenEtV D v) (h : LineLevelsV hv) :
    VertexLineOpenV hv := by
  obtain ⟨V', hV', η, h⟩ := h
  exact ⟨V', hV', η, coverVertexLineOpen_of_levels _ _ _ _ _ η (twoGen_deltaX_of_etale D v h2) _ h⟩

/-- **`ThetaCommTempV` from `LineLevelsV`** (proved; a reduction, not a proof of [EtTh]
Prop. 2.12(i)): `thetaCommTempV_of_lineOpen` with `vertexLineOpenV_of_levels`. Inputs:
`NikolovSegalLCSClosed` (published), `DeltaXTwoGenEtV` (published modulo a non-formalised
identification), `PivCountable`, `PivGalSurj` (Phase I debts of `Π_v`) and `LineLevelsV` (no
published source, possibly false as formalised). -/
theorem thetaCommTempV_of_levels (hNS : NikolovSegalLCSClosed.{0}) (h2 : DeltaXTwoGenEtV D v)
    (hc : PivCountable D v) (hs : PivGalSurj D v) (h : LineLevelsV hv) :
    ThetaCommTempV D v :=
  thetaCommTempV_of_lineOpen hNS h2 hc hs (vertexLineOpenV_of_levels h2 h)

/-- **`EtThCor219Cyc` at the theta class, with `ThetaCommTempV` from `LineLevelsV`** (a
reduction, not a proof of [EtTh] Cor. 2.19(i)): `etThCor219Cyc_thetaClassV_of_lineOpen` with
`vertexLineOpenV_of_levels`. Remaining inputs: `ThetaYddCompatV` (proved by `thetaYddCompatV`),
`TempSlimPiX` (published), `PivCountable`, `PivGalSurj`, `NikolovSegalLCSClosed`,
`DeltaXTwoGenEtV` and `LineLevelsV` (no published source, possibly false as formalised). -/
theorem etThCor219Cyc_thetaClassV_of_levels {N : ℕ} [NeZero N] (h : ThetaYddCompatV hv)
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v))
    (hc : PivCountable D v) (hs : PivGalSurj D v) (hNS : NikolovSegalLCSClosed.{0})
    (h2 : DeltaXTwoGenEtV D v) (hL : LineLevelsV hv) :
    EtThCor219Cyc hv N (thetaClassV hv N h) :=
  etThCor219Cyc_thetaClassV_of_lineOpen h hPX hc hs hNS h2 (vertexLineOpenV_of_levels h2 hL)

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
