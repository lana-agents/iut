/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.IsmField
import Iut.Multiradial.LogShell.PacketIntegral

/-!
# The action of the (Ind2)-group on the tensor packets (MR30 WP-RAW3)

IUT III, Theorem 3.11 (i): "(Ind2) for each `v_ℚ ∈ V^non_ℚ` (respectively, `v_ℚ ∈ V^arc_ℚ`), the
indeterminacies induced by the action of independent copies of `Ism` [cf. Proposition 1.2, (vi)]
(respectively, […]) on each of the direct summands of the `j+1` factors appearing in the tensor
product used to define `I^ℚ(S±_{j+1}; n,◦D⊢_{v_ℚ})` [cf. (a) above; Proposition 3.2, (ii)]"
(`references/iut3.txt`). The data (a) are regarded "as equipped with the procession-normalized
mono-analytic log-volumes of Proposition 3.9, (ii)" up to (Ind1), (Ind2); Proposition 3.9 (ii)
says these log-volumes "are compatible with the log-volumes obtained in (i), relative to the
natural poly-isomorphisms of Proposition 3.2, (i)". The invariance of the log-volumes under the
copies of `Ism` is not stated as a separate assertion in the paper; it is what makes the data (a)
with their log-volumes well defined up to (Ind2), and it is what is proved here.

`LogShell.Ind2At P` (`LogShell/Packet.lean`) has one copy of `Ism(P_{j,t,v})` (`IsmOn`, permutations
of the log-shell `𝓘(P_{j,t,v}) ⊆ k∼(P_{j,t,v})`) for every component `P_{j,t}` of every capsule
and every `v ∈ V^non`. Until now it acted only on these log-shells. This file lets it act on the
tensor packets `I^ℚ(P_j)_p = TensorPacket P j p` of WP-A3, whose factors are `K_v` read through the
Kummer identification `unitsQ(G_v) ≅ K_v` (`kvAct`).

## Construction

* `kvIsm v β`, **`factorIsm v β`**: `β ∈ Ism(G_v)` acting `ℚ_p`-linearly on the factor `K_v`
  (`ismKummer` of `LogShell/IsmField.lean` at `ψ = gvEquivKv`: the same Kummer identification as
  `kvAct`). It preserves the log-shell `𝓘_v` (`factorIsm_mem_iff`) and is equivariant for the
  action of `Aut(G_v)` (`factorIsm_conj`).
* `readIsm e φ` (generic: `readIsmG`): an element of `Ism(G_v)` that represents `φ ∈ IsmOn X`
  read through the identification `e : X ≌ B(G_v)⁰` (`mem_IsmOn_iff`; chosen, but its action on
  `𝓘(G_v)` is determined by `φ` and `e`, `readIsmG_agree`, so `factorIsm` of it does not depend on
  the choice, `factorIsm_congr`: `ismKummer` only depends on the action on `𝓘(G)`).
* **`ismPacket β`**: on the class `[(e, x)]`, `[(e, (⊗_t ⊕_{v ∣ p} factorIsm v (readIsm e_{t,v}
  β_{j,t,v})) x)]` (`ismAuts`; `Packet.autMap` of `LogShell/PacketAut.lean`). Well defined
  because a change of `e` by `σ ∈ ∏ Aut(G_v)` changes `readIsm` by conjugation with `σ`
  (`readIsmG_frame`) and `factorIsm` is equivariant (`factorIsm_conj`), `ismAuts_frameCompat`.
  **It depends on `β` only through the copies at the places `v ∣ p` of the components `P_{j,t}`,
  `t ≤ j`, of the capsule `j`, and on the packet element.**

Lean note: lemmas about `factorIsm` are proved by explicit `Eq.trans`/`congrArg` chains; `rw`
with them times out at the concrete `G_v` (unification against the structurally identical
`factorAct`, and of instances of `Ind2At P`).

## Results (proved for the genuine packets)

* `MulAction (Ind2At P) (TensorPacket P j p)`;
* **`TensorPacket.map_ismPacket`**: the transport along isomorphisms of processions is
  equivariant, `f_*(β · s) = (Ind2At.map f β) · f_*(s)`;
* **`smul_packetIntegral`**: `Ism` preserves the integral structure `I(P_j)_p` (the copies of
  `Ism` preserve the log-shells, IUT III, Proposition 1.2 (vi), hence `⊗_t ⊕_v 𝓘_v`);
* **`packetVol_smul`**: the log-volume of every region in every summand is invariant under the
  copies of `Ism` acting on the genuine packets (the (Ind2)-invariance discussed above).

**Not done here.** The `ℤ/2`-copies at `V^arc` (`IsmFull`) do not act on the archimedean packets
(`arcIntegralF` is in model coordinates and has no volumes).
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.LocalConstruct
open scoped TensorProduct Pointwise

/-! ### Reading through an identification (generic) -/

/-- **Reading through an identification is injective** (rigidity of the functors `σ_*` and the
triviality of the inner action), for any identification `e`. -/
theorem Shell.mk_injective_of {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] {S : Type} {A : AutAction G S} {X : Type} [Category.{0} X] (hb : HasONSBasis G)
    (hc : IsONSComplete G) (hA : A.InnerTrivial) (e : X ≌ OrbitObj G) :
    Function.Injective (Shell.mk (A := A) e) := by
  intro x y h
  obtain ⟨σ, ⟨i⟩, hx⟩ := (Shell.mk_eq_mk (A := A)).1 h
  obtain ⟨γ, hγ⟩ := conj_of_isoFunctor_iso hb hc _ σ
    (isoFunctorRefl ≪≫ e.counitIso.symm ≪≫ Functor.isoWhiskerLeft e.inverse i ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
      Functor.leftUnitor _)
  change y = A.act σ x at hx
  rw [hx, hA σ γ (fun g => hγ g)]

/-- A change of identification by `σ` changes the datum by `σ`. -/
theorem Shell.mk_eq_mk_act {G : Type} [Group G] [TopologicalSpace G] {S : Type}
    {A : AutAction G S} {X : Type} [Category.{0} X] {e e' : X ≌ OrbitObj G} {σ : G ≃ₜ* G}
    (hi : Nonempty (e'.functor ≅ e.functor ⋙ OrbitObj.isoFunctor σ)) (z : S) :
    (Shell.mk e z : Shell A X) = Shell.mk e' (A.act σ z) :=
  Shell.mk_eq_mk_of_rel ⟨σ, hi, rfl⟩

/-- `Shell.map c [(e, x)] = [(c⁻¹ ⋙ e, x)]` for the chosen representative of `c`. -/
theorem Shell.map_mk_out {G : Type} [Group G] [TopologicalSpace G] {S : Type}
    {A : AutAction G S} {X Y : Type} [Category.{0} X] [Category.{0} Y] (c : CatIsom X Y)
    (e : X ≌ OrbitObj G) (x : S) :
    Shell.map c (Shell.mk e x : Shell A X) = Shell.mk (c.out.symm.trans e) x := by
  conv_lhs => rw [← Quotient.out_eq c]
  rfl

/-! ### Elements of `Ism(G)` read through an identification (generic) -/

section ReadGeneric

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type} [Category.{0} X]

/-- The conjugate `σ ∘ β ∘ σ⁻¹ ∈ Ism(G)` of `β ∈ Ism(G)` by `σ ∈ Aut(G)` (`ismMap`). -/
noncomputable def ismConj (σ : G ≃ₜ* G) (β : IsmG G) : IsmG G := ⟨ismMap σ β, ismMap_mem σ β.2⟩

/-- **Two elements of `Ism(G)` agree on the log-shell `𝓘(G) = monoShell' G`.** -/
def IsmAgree (β β' : IsmG G) : Prop :=
  ∀ y ∈ monoShell' G, ismTildeG (β : OxMuG G ≃* OxMuG G) y = ismTildeG (β' : OxMuG G ≃* OxMuG G) y

/-- **An element of `Ism(G)` representing a permutation `φ` of `𝓘(X)` through `e : X ≌ B(G)⁰`**
(chosen; only its action on `𝓘(G)` is used, and that is determined by `φ` and `e`,
`readIsmG_agree`). -/
noncomputable def readIsmG (e : X ≌ OrbitObj G) (φ : Equiv.Perm (Shell (logShellAct' G) X))
    (h : ∃ β : IsmG G, ∀ x, φ (Shell.mk e x) = Shell.mk e (ismSmul β x)) : IsmG G :=
  Classical.choose h

theorem readIsmG_spec {e : X ≌ OrbitObj G} {φ : Equiv.Perm (Shell (logShellAct' G) X)}
    (h : ∃ β : IsmG G, ∀ x, φ (Shell.mk e x) = Shell.mk e (ismSmul β x)) (x : monoShell' G) :
    φ (Shell.mk e x) = Shell.mk e (ismSmul (readIsmG e φ h) x) :=
  Classical.choose_spec h x

/-- **The action of `readIsmG e φ` on `𝓘(G)` is determined by `φ` and `e`.** -/
theorem readIsmG_agree {e : X ≌ OrbitObj G}
    (hinj : Function.Injective (Shell.mk (A := logShellAct' G) e))
    {φ : Equiv.Perm (Shell (logShellAct' G) X)}
    (h : ∃ β : IsmG G, ∀ x, φ (Shell.mk e x) = Shell.mk e (ismSmul β x)) {β : IsmG G}
    (hβ : ∀ x, φ (Shell.mk e x) = Shell.mk e (ismSmul β x)) : IsmAgree (readIsmG e φ h) β :=
  fun y hy => congrArg Subtype.val (hinj ((readIsmG_spec h ⟨y, hy⟩).symm.trans (hβ ⟨y, hy⟩)))

/-- **Changing the identification by `σ` conjugates the reading by `σ`.** -/
theorem readIsmG_frame {e e' : X ≌ OrbitObj G} {σ : G ≃ₜ* G}
    (hinj : Function.Injective (Shell.mk (A := logShellAct' G) e'))
    (hi : Nonempty (e'.functor ≅ e.functor ⋙ OrbitObj.isoFunctor σ))
    (φ : Equiv.Perm (Shell (logShellAct' G) X))
    (h : ∃ β : IsmG G, ∀ x, φ (Shell.mk e x) = Shell.mk e (ismSmul β x))
    (h' : ∃ β : IsmG G, ∀ x, φ (Shell.mk e' x) = Shell.mk e' (ismSmul β x)) :
    IsmAgree (readIsmG e' φ h') (ismConj σ (readIsmG e φ h)) := by
  refine readIsmG_agree hinj h' fun x => ?_
  have h1 : (Shell.mk e' x : Shell (logShellAct' G) X) =
      Shell.mk e ((logShellAct' G).act σ.symm x) := by
    rw [Shell.mk_eq_mk_act (A := logShellAct' G) hi, AutAction.act_act_symm]
  rw [h1, readIsmG_spec h, Shell.mk_eq_mk_act (A := logShellAct' G) hi]
  congr 1
  apply Subtype.ext
  change tildeMap σ (ismTildeG (readIsmG e φ h : OxMuG G ≃* OxMuG G) (tildeMap σ.symm x)) =
    ismTildeG (ismMap σ (readIsmG e φ h)) x
  exact tildeMap_ismTildeG σ _ x

theorem readIsmG_one {e : X ≌ OrbitObj G}
    (hinj : Function.Injective (Shell.mk (A := logShellAct' G) e))
    (h : ∃ β : IsmG G, ∀ x, (1 : Equiv.Perm (Shell (logShellAct' G) X)) (Shell.mk e x) =
      Shell.mk e (ismSmul β x)) :
    IsmAgree (readIsmG e 1 h) 1 :=
  readIsmG_agree hinj h fun x => by
    change Shell.mk e x = Shell.mk e ((1 : IsmG G) • x)
    rw [one_smul]

theorem readIsmG_mul {e : X ≌ OrbitObj G}
    (hinj : Function.Injective (Shell.mk (A := logShellAct' G) e))
    {φ φ' : Equiv.Perm (Shell (logShellAct' G) X)}
    (h : ∃ β : IsmG G, ∀ x, φ (Shell.mk e x) = Shell.mk e (ismSmul β x))
    (h' : ∃ β : IsmG G, ∀ x, φ' (Shell.mk e x) = Shell.mk e (ismSmul β x))
    (h'' : ∃ β : IsmG G, ∀ x, (φ * φ') (Shell.mk e x) = Shell.mk e (ismSmul β x)) :
    IsmAgree (readIsmG e (φ * φ') h'') (readIsmG e φ h * readIsmG e φ' h') :=
  readIsmG_agree hinj h'' fun x => by
    change φ (φ' (Shell.mk e x)) = Shell.mk e ((readIsmG e φ h * readIsmG e φ' h') • x)
    rw [readIsmG_spec h', readIsmG_spec h, mul_smul]
    rfl

/-- **The reading of a transported permutation through the transported identification** is the
reading of the permutation. -/
theorem readIsmG_transport {Y : Type} [Category.{0} Y] (c : CatIsom X Y) (e : X ≌ OrbitObj G)
    (hinj : Function.Injective (Shell.mk (A := logShellAct' G) (c.out.symm.trans e)))
    (φ : Equiv.Perm (Shell (logShellAct' G) X)) (φ' : Equiv.Perm (Shell (logShellAct' G) Y))
    (hφ' : ∀ x, φ' x = Shell.map c (φ (Shell.map c.symm x)))
    (h : ∃ β : IsmG G, ∀ x, φ (Shell.mk e x) = Shell.mk e (ismSmul β x))
    (h' : ∃ β : IsmG G, ∀ x, φ' (Shell.mk (c.out.symm.trans e) x) =
      Shell.mk (c.out.symm.trans e) (ismSmul β x)) :
    IsmAgree (readIsmG (c.out.symm.trans e) φ' h') (readIsmG e φ h) :=
  readIsmG_agree hinj h' fun x => by
    rw [hφ', ← Shell.map_mk_out c e x, Shell.map_symm_map, readIsmG_spec h, Shell.map_mk_out]

end ReadGeneric

section KummerGeneric

variable {p : ℕ} [hp : Fact p.Prime]
variable {k : Type} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [CompleteSpace k] [CharZero k]
variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] k Ω]
  [IsAlgClosed Ω] [IsGalois k Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- `ismKummer_conj` with the conjugate written as `ismConj σ β`. -/
theorem ismKummer_ismConj (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (σ : G ≃ₜ* G) (β : IsmG G) (x : k) :
    kummerAct p ψ σ (ismKummer p ψ β (kummerAct p ψ σ.symm x)) = ismKummer p ψ (ismConj σ β) x :=
  ismKummer_conj ψ σ β x

/-- `ismKummer_congr` with the hypothesis written as `IsmAgree β β'`. -/
theorem ismKummer_congr' (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) {β β' : IsmG G} (h : IsmAgree β β') (x : k) :
    ismKummer p ψ β x = ismKummer p ψ β' x :=
  ismKummer_congr ψ h x

end KummerGeneric

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv isAlgebraic_padicAlg LogLink.algKv

/-! ### `Ism(G_v)` on the factors `K_v` -/

/-- The place `v̲ ∈ V^non` below `v ∈ Vp D p`, **as a definition** (`= v.1`). Used for the
elements of `Ism(G_v)` at `v ∣ p`: kernel checks of `IsmG (Gv D v.1)` with `v.1` the subtype
projection (whose predicate is a large term) take very long, those with `vplace v` do not. -/
def vplace {D : InitialThetaData.{0}} {p : Nat.Primes} (v : Vp D p) : Vnon D := v.1

theorem vplace_spec {D : InitialThetaData.{0}} {p : Nat.Primes} (v : Vp D p) :
    residueChar (D.V.sectFin (vplace v)) = (p : ℕ) := v.2

section Factor

variable {D : InitialThetaData.{0}}

/-- **The action of `β ∈ Ism(G_v)` on `K_v`** through the Kummer identification
`𝒪^×(G_v) ⊗ ℚ ≅ K_v` (the identification of `kvAct`). -/
noncomputable def kvIsm (v : Vnon D) (β : IsmG (Gv D v)) : Kv D v ≃+ Kv D v :=
  ismKummer (pv D v) (LogLink.gvEquivKv v) β

theorem kvIsm_mem_logShell_iff (v : Vnon D) (β : IsmG (Gv D v)) (x : Kv D v) :
    kvIsm v β x ∈ Iut.logShell (Kv D v) (pv D v) ↔ x ∈ Iut.logShell (Kv D v) (pv D v) :=
  ismKummer_mem_logShell_iff (p := pv D v) (ψ := LogLink.gvEquivKv v) β x

set_option maxRecDepth 20000 in
theorem kvIsm_conj (v : Vnon D) (σ : Gv D v ≃ₜ* Gv D v) (β : IsmG (Gv D v)) (x : Kv D v) :
    kvAct v σ (kvIsm v β (kvAct v σ.symm x)) = kvIsm v (ismConj σ β) x :=
  ismKummer_conj (p := pv D v) (ψ := LogLink.gvEquivKv v) σ β x

theorem kvIsm_mul (v : Vnon D) (β β' : IsmG (Gv D v)) (x : Kv D v) :
    kvIsm v (β * β') x = kvIsm v β (kvIsm v β' x) :=
  ismKummer_mul (p := pv D v) (ψ := LogLink.gvEquivKv v) β β' x

theorem kvIsm_one (v : Vnon D) (x : Kv D v) : kvIsm v 1 x = x :=
  ismKummer_one (p := pv D v) (ψ := LogLink.gvEquivKv v) x

theorem kvIsm_congr (v : Vnon D) {β β' : IsmG (Gv D v)} (h : IsmAgree β β') (x : Kv D v) :
    kvIsm v β x = kvIsm v β' x :=
  ismKummer_congr (p := pv D v) (ψ := LogLink.gvEquivKv v) h x

variable {p : Nat.Primes}

/-- **The action of `β ∈ Ism(G_v)` on `K_v` is `ℚ_p`-linear.** -/
noncomputable def kvIsmLin (v : Vp D p) (β : IsmG (Gv D (vplace v))) :
    letI := padicAlgebra (p := p) (vplace_spec v)
    Kv D (vplace v) ≃ₗ[ℚ_[p]] Kv D (vplace v) :=
  letI := padicAlgebra (p := p) (vplace_spec v)
  ismKummerLin (p := pv D (vplace v)) (q := p) (continuous_padicEmb (vplace_spec v))
    (norm_natCast_lt_one_completion (vplace_spec v)) (norm_pv_lt_one (vplace v))
    (LogLink.gvEquivKv (vplace v)) β

theorem kvIsmLin_apply (v : Vp D p) (β : IsmG (Gv D (vplace v))) (x : Kv D (vplace v)) :
    kvIsmLin v β x = kvIsm (vplace v) β x :=
  letI := padicAlgebra (p := p) (vplace_spec v)
  ismKummerLin_apply (p := pv D (vplace v)) (q := p) (continuous_padicEmb (vplace_spec v))
    (norm_natCast_lt_one_completion (vplace_spec v)) (norm_pv_lt_one (vplace v))
    (LogLink.gvEquivKv (vplace v)) β x

/-- **The action of `β ∈ Ism(G_v)` on the factor `K_v` of the concrete packets.** -/
noncomputable def factorIsm (v : Vp D p) (β : IsmG (Gv D (vplace v))) :
    Factor D.Kt p (placeOf v.1) ≃ₗ[ℚ_[p]] Factor D.Kt p (placeOf v.1) :=
  letI := padicAlgebra (p := p) v.2
  ((factorEquiv v).symm.trans (kvIsmLin v β)).trans (factorEquiv v)

theorem factorMk_factorEquiv_symm (v : Vp D p) (y : Factor D.Kt p (placeOf v.1)) :
    factorMk p (placeOf v.1) ((factorEquiv v).symm y) = y :=
  (factorEquiv_apply v _).symm.trans ((factorEquiv v).apply_symm_apply y)

/-- `factorIsm v β = factorEquiv ∘ kvIsmLin v β ∘ factorEquiv⁻¹` (unfolding; stated so that the
kernel does not have to unfold `kvIsmLin` against `kvIsm`, which hangs). -/
theorem factorIsm_eq (v : Vp D p) (β : IsmG (Gv D (vplace v))) (y : Factor D.Kt p (placeOf v.1)) :
    factorIsm v β y = factorEquiv v (kvIsmLin v β ((factorEquiv v).symm y)) := by
  unfold factorIsm
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  rfl

theorem factorIsm_apply (v : Vp D p) (β : IsmG (Gv D (vplace v)))
    (y : Factor D.Kt p (placeOf v.1)) :
    factorIsm v β y = factorMk p (placeOf v.1) (kvIsm (vplace v) β ((factorEquiv v).symm y)) :=
  (factorIsm_eq v β y).trans ((factorEquiv_apply v _).trans
    (congrArg (factorMk p (placeOf v.1)) (kvIsmLin_apply v β _)))

theorem factorAct_apply' (v : Vp D p) (σ : Gv D v.1 ≃ₜ* Gv D v.1)
    (y : Factor D.Kt p (placeOf v.1)) :
    factorAct v σ y = factorMk p (placeOf v.1) (kvAct v.1 σ ((factorEquiv v).symm y)) := by
  conv_lhs => rw [← factorMk_factorEquiv_symm v y]
  exact factorAct_factorMk v σ _

theorem factorEquiv_symm_factorMk (v : Vp D p) (x : Kv D v.1) :
    (factorEquiv v).symm (factorMk p (placeOf v.1) x) = x := by
  rw [← factorEquiv_apply, LinearEquiv.symm_apply_apply]

theorem factorAct_symm_factorAct (v : Vp D p) (σ : Gv D v.1 ≃ₜ* Gv D v.1)
    (y : Factor D.Kt p (placeOf v.1)) : factorAct v σ.symm (factorAct v σ y) = y :=
  (factorFamily D p).act_symm_act v σ y

theorem mem_factorLogShell_iff' (v : Vp D p) (y : Factor D.Kt p (placeOf v.1)) :
    y ∈ factorLogShell p (placeOf v.1) ↔
      (factorEquiv v).symm y ∈ Iut.logShell (Kv D v.1) (pv D v.1) := by
  have hinj := factorMk_injective p _ (isOver_placeOf v)
  have hp : (p : ℕ) = pv D v.1 := v.2.symm
  conv_lhs => rw [← (factorEquiv v).apply_symm_apply y, factorEquiv_apply]
  rw [factorLogShell, hinj.mem_set_image]
  exact Iff.of_eq (congrArg (fun q : ℕ => (factorEquiv v).symm y ∈ Iut.logShell (Kv D v.1) q) hp)

theorem factorEquiv_symm_factorIsm (v : Vp D p) (β : IsmG (Gv D (vplace v)))
    (y : Factor D.Kt p (placeOf v.1)) :
    (factorEquiv v).symm (factorIsm v β y) = kvIsm (vplace v) β ((factorEquiv v).symm y) :=
  (congrArg (factorEquiv v).symm (factorIsm_apply v β y)).trans (factorEquiv_symm_factorMk v _)

theorem factorEquiv_symm_factorAct (v : Vp D p) (σ : Gv D v.1 ≃ₜ* Gv D v.1)
    (y : Factor D.Kt p (placeOf v.1)) :
    (factorEquiv v).symm (factorAct v σ y) = kvAct v.1 σ ((factorEquiv v).symm y) :=
  (congrArg (factorEquiv v).symm (factorAct_apply' v σ y)).trans (factorEquiv_symm_factorMk v _)

/-- **The action on the factor preserves the factor log-shell `𝓘_v`** (IUT III,
Proposition 1.2 (vi), through `ismKummer_mem_logShell_iff`). -/
theorem factorIsm_mem_iff (v : Vp D p) (β : IsmG (Gv D (vplace v)))
    (y : Factor D.Kt p (placeOf v.1)) :
    factorIsm v β y ∈ factorLogShell p (placeOf v.1) ↔ y ∈ factorLogShell p (placeOf v.1) :=
  (mem_factorLogShell_iff' v _).trans
    ((Iff.of_eq (congrArg (· ∈ Iut.logShell (Kv D v.1) (pv D v.1))
      (factorEquiv_symm_factorIsm v β y))).trans
      ((kvIsm_mem_logShell_iff (vplace v) β _).trans (mem_factorLogShell_iff' v y).symm))

set_option maxRecDepth 20000 in
/-- **Equivariance on the factor**: `σ ∘ β ∘ σ⁻¹ = ismConj σ β`. -/
theorem factorIsm_conj (v : Vp D p) (σ : Gv D (vplace v) ≃ₜ* Gv D (vplace v))
    (β : IsmG (Gv D (vplace v)))
    (y : Factor D.Kt p (placeOf v.1)) :
    factorAct v σ (factorIsm v β (factorAct v σ.symm y)) = factorIsm v (ismConj σ β) y :=
  (factorAct_apply' v σ _).trans
    ((congrArg (factorMk p (placeOf v.1))
      ((congrArg (kvAct v.1 σ) ((factorEquiv_symm_factorIsm v β _).trans
        (congrArg (kvIsm (vplace v) β) (factorEquiv_symm_factorAct v σ.symm y)))).trans
        (kvIsm_conj (vplace v) σ β _))).trans (factorIsm_apply v _ y).symm)

/-- Composition on the factor, for an element acting on `K_v` as the composite. -/
theorem factorIsm_trans (v : Vp D p) (β β' β'' : IsmG (Gv D (vplace v)))
    (h : ∀ x, kvIsm (vplace v) β'' x = kvIsm (vplace v) β (kvIsm (vplace v) β' x))
    (y : Factor D.Kt p (placeOf v.1)) :
    factorIsm v β'' y = factorIsm v β (factorIsm v β' y) :=
  (factorIsm_apply v β'' y).trans
    ((congrArg (factorMk p (placeOf v.1)) ((h _).trans
      (congrArg (kvIsm (vplace v) β) (factorEquiv_symm_factorIsm v β' y).symm))).trans
      (factorIsm_apply v β _).symm)

theorem factorIsm_mul (v : Vp D p) (β β' : IsmG (Gv D (vplace v)))
    (y : Factor D.Kt p (placeOf v.1)) :
    factorIsm v (β * β') y = factorIsm v β (factorIsm v β' y) :=
  factorIsm_trans v β β' (β * β') (kvIsm_mul (vplace v) β β') y

theorem factorIsm_one (v : Vp D p) (y : Factor D.Kt p (placeOf v.1)) : factorIsm v 1 y = y :=
  (factorIsm_apply v 1 y).trans
    ((congrArg (factorMk p (placeOf v.1)) (kvIsm_one (vplace v) _)).trans
      (factorMk_factorEquiv_symm v y))

theorem factorIsm_congr (v : Vp D p) {β β' : IsmG (Gv D (vplace v))} (h : IsmAgree β β')
    (y : Factor D.Kt p (placeOf v.1)) : factorIsm v β y = factorIsm v β' y :=
  (factorIsm_apply v β y).trans
    ((congrArg (factorMk p (placeOf v.1)) (kvIsm_congr (vplace v) h _)).trans
      (factorIsm_apply v β' y).symm)

end Factor

/-! ### Reading `IsmOn` through an identification -/

section Read

variable {D : InitialThetaData.{0}} {v : Vnon D} {X : DVdashComp D v}

/-- **Reading through an identification `e : X ≌ B(G_v)⁰` is injective on the log-shell.** -/
theorem logShellV'_mk_injective (e : X.C ≌ OrbitObj (Gv D v)) :
    Function.Injective (Shell.mk (A := logShellAct' (Gv D v)) e) :=
  Shell.mk_injective_of hasONSBasis_of_profinite Theater.isONSComplete_of_compact
    logShellAct'_innerTrivial e

/-- **An element of `Ism(G_v)` representing `φ ∈ IsmOn X` through `e`** (exists by
`mem_IsmOn_iff`; chosen). Only its action on `𝓘(G_v)` is used, and that is determined by `φ`
and `e` (`readIsmG_agree`). -/
noncomputable def readIsm (e : X.C ≌ OrbitObj (Gv D v)) (φ : IsmOn X) : IsmG (Gv D v) :=
  readIsmG e (φ : Equiv.Perm (LogShellV' X)) ((mem_IsmOn_iff e).1 φ.2)

/-- **Changing the identification by `σ` conjugates the reading by `σ`.** -/
theorem readIsm_frame {e e' : X.C ≌ OrbitObj (Gv D v)} {σ : Gv D v ≃ₜ* Gv D v}
    (hi : Nonempty (e'.functor ≅ e.functor ⋙ OrbitObj.isoFunctor σ)) (φ : IsmOn X) :
    IsmAgree (readIsm e' φ) (ismConj σ (readIsm e φ)) :=
  readIsmG_frame (logShellV'_mk_injective e') hi _ _ _

theorem readIsm_one (e : X.C ≌ OrbitObj (Gv D v)) : IsmAgree (readIsm e 1) 1 :=
  readIsmG_one (logShellV'_mk_injective e) _

theorem readIsm_mul (e : X.C ≌ OrbitObj (Gv D v)) (φ φ' : IsmOn X) :
    IsmAgree (readIsm e (φ * φ')) (readIsm e φ * readIsm e φ') :=
  readIsmG_mul (logShellV'_mk_injective e) _ _ _

/-- **The reading of the transported `Ism` through the transported identification** is the
reading of `φ` through `e`. -/
theorem readIsm_ismOnMap {Y : DVdashComp D v} (c : CatIsom X.C Y.C) (e : X.C ≌ OrbitObj (Gv D v))
    (φ : IsmOn X) : IsmAgree (readIsm (c.out.symm.trans e) (ismOnMap c φ)) (readIsm e φ) :=
  readIsmG_transport c e (logShellV'_mk_injective _) _ _ (fun x => coe_ismOnMap_apply c φ x) _ _

/-- **The factor automorphisms read through two identifications differing by `σ` are conjugate
by the action of `σ` on the factor** (`readIsm_frame`, `factorIsm_conj`). -/
theorem factorIsm_readIsm_frame {p : Nat.Primes} (w : Vp D p) {Z : DVdashComp D (vplace w)}
    {e e' : Z.C ≌ OrbitObj (Gv D (vplace w))} {σ : Gv D (vplace w) ≃ₜ* Gv D (vplace w)}
    (hi : Nonempty (e'.functor ≅ e.functor ⋙ OrbitObj.isoFunctor σ)) (φ : IsmOn Z)
    (y : Factor D.Kt p (placeOf w.1)) :
    factorIsm w (readIsm e' φ) (factorAct w σ y) = factorAct w σ (factorIsm w (readIsm e φ) y) :=
  (factorIsm_congr w (readIsm_frame hi φ) _).trans ((factorIsm_conj w σ (readIsm e φ) _).symm.trans
    (congrArg (fun z => factorAct w σ (factorIsm w (readIsm e φ) z))
      (factorAct_symm_factorAct w σ y)))

end Read

/-! ### The action on the tensor packets -/

section Packets

variable {D : InitialThetaData.{0}} {P : Input D} {j : Fin (lstar D + 1)} {p : Nat.Primes}

/-- The copy at `P_{j,t,v}` of an element of the (Ind2)-group. -/
noncomputable def ind2Copy (β : Ind2At P) (j : Fin (lstar D + 1)) (t : Fin (j + 1)) (v : Vnon D) :
    IsmOn ((P.obj j t).non.comp v) :=
  (β j t).1 v

theorem ind2Copy_one (j : Fin (lstar D + 1)) (t : Fin (j + 1)) (v : Vnon D) :
    ind2Copy (1 : Ind2At P) j t v = 1 := rfl

theorem ind2Copy_mul (β γ : Ind2At P) (j : Fin (lstar D + 1)) (t : Fin (j + 1)) (v : Vnon D) :
    ind2Copy (β * γ) j t v = ind2Copy β j t v * ind2Copy γ j t v := rfl

theorem ind2Copy_map {Q : Input D} (f : P ⟶ Q) (β : Ind2At P) (j : Fin (lstar D + 1))
    (s : Fin (j + 1)) (v : Vp D p) :
    ind2Copy (Ind2At.map f β) j s (vplace v) =
      ismOnMap (isoAtClass f j p s v)
        (ind2Copy β j ((Procession.Hom.perm f j).symm s) (vplace v)) :=
  rfl

/-- **The family of factor automorphisms of `β ∈ Ind2At P`, read through identifications `e`**:
at the label `t` and the place `v ∣ p`, the copy `β_{j,t,v} ∈ IsmOn(P_{j,t,v})` read through
`e_{t,v}` and acting on `K_v` (`factorIsm`). -/
noncomputable def ismAuts (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p))
    (β : Ind2At P) : FactorAuts D j p :=
  fun t v => factorIsm v (readIsm (v := vplace v) (e t v) (ind2Copy β j t (vplace v)))

theorem ismAuts_apply (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p))
    (β : Ind2At P) (t : Fin (j + 1)) (v : Vp D p) (y : Factor D.Kt p (placeOf v.1)) :
    ismAuts e β t v y =
      factorIsm v (readIsm (v := vplace v) (e t v) (ind2Copy β j t (vplace v))) y := rfl

theorem factorFamily_act (v : Vp D p) (σ : Gv D v.1 ≃ₜ* Gv D v.1)
    (y : Factor D.Kt p (placeOf v.1)) : (factorFamily D p).act v σ y = factorAct v σ y := rfl

/-- **Changing the identifications by `σ` conjugates the factor automorphisms by `σ`**
(`factorIsm_readIsm_frame`). -/
theorem ismAuts_frameCompat (β : Ind2At P) :
    Packet.FrameCompat (factorFamily D p) (capsuleCat P j p) fun e => ismAuts e β :=
  fun e e' σ hi t v y =>
    ((congrArg (ismAuts e' β t v) (factorFamily_act v (σ t v) y)).trans
      (ismAuts_apply e' β t v _)).trans
      ((factorIsm_readIsm_frame v (hi t v) (ind2Copy β j t (vplace v)) y).trans
        ((congrArg (factorAct v (σ t v)) (ismAuts_apply e β t v y)).symm.trans
          (factorFamily_act v (σ t v) _).symm))

/-- **The action of the (Ind2)-group on the tensor packet**: `[(e, x)] ↦ [(e, (⊗_t ⊕_v β_{t,v}) x)]`
with `β_{t,v}` the copy at `P_{j,t,v}` read through `e_{t,v}` and acting on `K_v`. -/
noncomputable def ismPacket (β : Ind2At P) : TensorPacket P j p → TensorPacket P j p :=
  Packet.autMap (fun e => ismAuts e β) (ismAuts_frameCompat β)

theorem ismPacket_mk (β : Ind2At P)
    (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p))
    (x : ⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) :
    ismPacket β (Packet.mk e x : TensorPacket P j p) = Packet.mk e (modelAut (ismAuts e β) x) :=
  rfl

theorem ismPacket_one (s : TensorPacket P j p) : ismPacket 1 s = s :=
  Packet.autMap_of_forall (fun e => ismAuts e 1) (ismAuts_frameCompat 1) (fun e t v y =>
    (ismAuts_apply e 1 t v y).trans
      ((congrArg (fun φ => factorIsm v (readIsm (v := vplace v) (e t v) φ) y)
        (ind2Copy_one (P := P) j t (vplace v))).trans
        ((factorIsm_congr v (readIsm_one (v := vplace v) (e t v)) y).trans (factorIsm_one v y)))) s

theorem ismPacket_mul (β γ : Ind2At P) (s : TensorPacket P j p) :
    ismPacket (β * γ) s = ismPacket β (ismPacket γ s) :=
  (Packet.autMap_autMap (fun e => ismAuts e β) (fun e => ismAuts e γ) (fun e => ismAuts e (β * γ))
    (ismAuts_frameCompat β) (ismAuts_frameCompat γ) (ismAuts_frameCompat (β * γ))
    (fun e t v y =>
      (ismAuts_apply e (β * γ) t v y).trans
        ((congrArg (fun φ => factorIsm v (readIsm (v := vplace v) (e t v) φ) y)
          (ind2Copy_mul (P := P) β γ j t (vplace v))).trans
          ((factorIsm_trans v _ _ _ (fun x =>
            (kvIsm_congr (vplace v)
              (readIsm_mul (v := vplace v) (e t v) (ind2Copy β j t (vplace v))
                (ind2Copy γ j t (vplace v))) x).trans
              (kvIsm_mul (vplace v) _ _ x)) y).trans
            ((congrArg (factorIsm v (readIsm (v := vplace v) (e t v) (ind2Copy β j t (vplace v))))
              (ismAuts_apply e γ t v y).symm).trans (ismAuts_apply e β t v _).symm)))) s).symm

/-- **The (Ind2)-group acts on the tensor packets.** -/
noncomputable instance (P : Input D) (j : Fin (lstar D + 1)) (p : Nat.Primes) :
    MulAction (Ind2At P) (TensorPacket P j p) where
  smul := ismPacket
  one_smul := ismPacket_one
  mul_smul := ismPacket_mul

theorem ind2_smul_def (β : Ind2At P) (s : TensorPacket P j p) : β • s = ismPacket β s := rfl

theorem ismAuts_mem_iff (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p))
    (β : Ind2At P) (t : Fin (j + 1)) (v : Vp D p) (y : Factor D.Kt p (placeOf v.1)) :
    ismAuts e β t v y ∈ factorLogShell p (placeOf v.1) ↔ y ∈ factorLogShell p (placeOf v.1) :=
  factorIsm_mem_iff v (readIsm (v := vplace v) (e t v) (ind2Copy β j t (vplace v))) y

section Map

variable {Q : Input D} (f : P ⟶ Q) (β : Ind2At P)
  (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p)) (s : Fin (j + 1))
  (v : Vp D p) (y : Factor D.Kt p (placeOf v.1))

theorem ismAuts_map_left :
    ismAuts (fun s v => (isoAtClass f j p s v).out.symm.trans
      (e ((Procession.Hom.perm f j).symm s) v)) (Ind2At.map f β) s v y =
    factorIsm v (readIsm (v := vplace v) ((isoAtClass f j p s v).out.symm.trans
      (e ((Procession.Hom.perm f j).symm s) v)) (ind2Copy (Ind2At.map f β) j s (vplace v))) y :=
  ismAuts_apply _ (Ind2At.map f β) s v y

theorem ismAuts_map_mid :
    factorIsm v (readIsm (v := vplace v) ((isoAtClass f j p s v).out.symm.trans
      (e ((Procession.Hom.perm f j).symm s) v)) (ind2Copy (Ind2At.map f β) j s (vplace v))) y =
    factorIsm v (readIsm (v := vplace v) (e ((Procession.Hom.perm f j).symm s) v)
      (ind2Copy β j ((Procession.Hom.perm f j).symm s) (vplace v))) y :=
  factorIsm_congr v (readIsm_ismOnMap (v := vplace v) (isoAtClass f j p s v)
    (e ((Procession.Hom.perm f j).symm s) v)
    (ind2Copy β j ((Procession.Hom.perm f j).symm s) (vplace v)) :
    IsmAgree (readIsm (v := vplace v) ((isoAtClass f j p s v).out.symm.trans
      (e ((Procession.Hom.perm f j).symm s) v)) (ind2Copy (Ind2At.map f β) j s (vplace v))) _) y

theorem ismAuts_map_right :
    factorIsm v (readIsm (v := vplace v) (e ((Procession.Hom.perm f j).symm s) v)
      (ind2Copy β j ((Procession.Hom.perm f j).symm s) (vplace v))) y =
    ismAuts e β ((Procession.Hom.perm f j).symm s) v y :=
  (ismAuts_apply e β ((Procession.Hom.perm f j).symm s) v y).symm

/-- **The factor automorphisms of the transported element, read through the transported
identifications, are the relabelled ones** (`Ind2At.map` is conjugation, `readIsm_ismOnMap`). -/
theorem ismAuts_map :
    ismAuts (fun s v => (isoAtClass f j p s v).out.symm.trans
        (e ((Procession.Hom.perm f j).symm s) v)) (Ind2At.map f β) s v y =
      ismAuts e β ((Procession.Hom.perm f j).symm s) v y :=
  Eq.trans (Eq.trans (ismAuts_map_left f β e s v y) (ismAuts_map_mid f β e s v y))
    (ismAuts_map_right f β e s v y)

end Map

/-- **The transport of the packets is (Ind2)-equivariant**: for an isomorphism `f : P ⟶ Q` of
processions, `f_*(β · s) = (Ind2At.map f β) · f_*(s)`. The copy at `P_{j,π⁻¹ s,v}` is
transported to the copy at `Q_{j,s,v}` by conjugation (`ismOnMap`), and reading it through the
transported identification gives the same element of `Ism(G_v)` on `𝓘(G_v)`
(`readIsm_ismOnMap`). -/
theorem TensorPacket.map_ismPacket {Q : Input D} (f : P ⟶ Q) (β : Ind2At P)
    (s : TensorPacket P j p) :
    TensorPacket.map f j p (β • s) = Ind2At.map f β • TensorPacket.map f j p s := by
  change Packet.mapEquiv (Procession.Hom.perm f j) (fun s v => (isoAtClass f j p s v).out)
      (ismPacket β s) = ismPacket (Ind2At.map f β)
        (Packet.mapEquiv (Procession.Hom.perm f j) (fun s v => (isoAtClass f j p s v).out) s)
  exact Packet.mapEquiv_autMap (Procession.Hom.perm f j) (fun s v => (isoAtClass f j p s v).out)
    (fun e => ismAuts e β) (ismAuts_frameCompat β) (fun e => ismAuts e (Ind2At.map f β))
    (ismAuts_frameCompat (Ind2At.map f β)) (ismAuts_map f β) s

/-! ### Invariance of the integral structures and of the log-volumes -/

/-- **The reading of the image of a region under `β`** is the image of its reading under the
factor automorphisms `ismAuts e β`. -/
theorem reading_smul_set (β : Ind2At P)
    (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p))
    (S : Set (TensorPacket P j p)) :
    Packet.reading e (β • S) = modelAut (ismAuts e β) '' Packet.reading e S := by
  rw [← Set.image_smul]
  exact Packet.reading_image_autMap _ (ismAuts_frameCompat β) e
    (TensorPacket.modelEquiv P j p e).injective
    (Packet.mk_surjective_of_frames (fun _ => orbitEquivRecon_of_profinite) e) S

/-- **`Ism` preserves the integral structure `I(P_j)_p`** (IUT III, Proposition 3.2 (ii),
Theorem 3.11 (i), (Ind2): the copies of `Ism` preserve the log-shells `𝓘_v`, hence
`⊗_t ⊕_v 𝓘_v`; `modelAut_mem_modelLattice`). -/
theorem smul_packetIntegral_subset (β : Ind2At P) :
    β • packetIntegral P j p ⊆ packetIntegral P j p := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨e, x, rfl⟩ := Packet.mk_surjective s
  exact (mk_mem_packetIntegral_iff P j p e _).2 (modelAut_mem_modelLattice (ismAuts e β)
    (fun t v y hy => (ismAuts_mem_iff e β t v y).2 hy) ((mk_mem_packetIntegral_iff P j p e x).1 hs))

theorem smul_packetIntegral (β : Ind2At P) : β • packetIntegral P j p = packetIntegral P j p := by
  refine (smul_packetIntegral_subset β).antisymm fun s hs => ?_
  refine ⟨β⁻¹ • s, smul_packetIntegral_subset β⁻¹ ⟨s, hs, rfl⟩, ?_⟩
  change β • β⁻¹ • s = s
  rw [smul_inv_smul]

/-- **The (Ind2)-invariance of the packet log-volumes** (see the module docstring for how this
relates to IUT III, Theorem 3.11 (i) and Proposition 3.9 (ii)): the
log-volume of a region of `I^ℚ(P_j)_p` in every summand `⊗_t K_{c t}` is invariant under
`β ∈ Ind2At P` (the factor automorphisms preserve the log-shells `𝓘_v`, so the summand
automorphism has modulus `1`, `componentVol_proj_modelAut`). -/
theorem packetVol_smul (β : Ind2At P) (c : Fin (j + 1) → Vp D p)
    (S : Set (TensorPacket P j p)) : packetVol P j p c (β • S) = packetVol P j p c S := by
  have h := componentVol_proj_modelAut (ismAuts (someFrames P j p) β)
    (ismAuts_mem_iff (someFrames P j p) β) c (Packet.reading (someFrames P j p) S)
  rw [← reading_smul_set] at h
  exact h

end Packets

end Iut.Multiradial.LogShell
