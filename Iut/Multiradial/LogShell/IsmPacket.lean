/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.IsmField
import Iut.Multiradial.LogShell.PacketIntegral

/-!
# The action of the (Ind2)-group on the tensor packets (MR30 WP-RAW3)

IUT III, Theorem 3.11 (i), (Ind2): "the automorphisms of the procession of `D^⊢`-prime-strips
`Prc(n,∘D^⊢_T)` […] together with the automorphisms of the `Ism`-type of each of the direct
summands of the `j+1` factors appearing in the tensor packets […] — where we regard these
automorphisms as acting […] by independent copies" (`references/iut3.txt`); IUT III,
Proposition 3.9 (i): the log-volumes of the packets are invariant under these automorphisms.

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
* `readIsm e φ`: an element of `Ism(G_v)` that represents `φ ∈ IsmOn X` read through the
  identification `e : X ≌ B(G_v)⁰` (`mem_IsmOn_iff`; chosen, but its action on `𝓘(G_v)` is
  determined by `φ` and `e`, `readIsm_eq_on`, so `factorIsm` of it does not depend on the choice).
* **`ismPacket β`**: on the class `[(e, x)]`, `[(e, (⊗_t ⊕_{v ∣ p} factorIsm v (readIsm e_{t,v}
  β_{j,t,v})) x)]` (`ismAuts`, `modelAut` of WP-RAW2). Well defined because a change of `e` by
  `σ ∈ ∏ Aut(G_v)` changes `readIsm` by conjugation with `σ` (`readIsm_frame`) and `factorIsm` is
  equivariant (`ismAuts_packetAct`). **It depends on `β` only through the copies at the places
  `v ∣ p` of the components `P_{j,t}`, `t ≤ j`, of the capsule `j`, and on the packet element.**

## Results (proved for the genuine packets)

* `MulAction (Ind2At P) (TensorPacket P j p)`;
* **`TensorPacket.map_ismPacket`**: the transport along isomorphisms of processions is
  equivariant, `f_*(β · s) = (Ind2At.map f β) · f_*(s)`;
* **`ismPacket_image_packetIntegral`**: `Ism` preserves the integral structure `I(P_j)_p`
  (IUT III, Proposition 3.2 (ii): `Ism` preserves the log-shells);
* **`packetVol_ismPacket`**: the log-volume of every region in every summand is invariant under
  `Ism` (IUT III, Proposition 3.9 (i), for the copies of `Ism` acting on the genuine packets).

**Not done here.** The `ℤ/2`-copies at `V^arc` (`IsmFull`) do not act on the archimedean packets
(`arcIntegralF` is in model coordinates and has no volumes).
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.LocalConstruct
open scoped TensorProduct Pointwise

/-! ### Injectivity of reading a shell through an identification -/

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

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv isAlgebraic_padicAlg LogLink.algKv

/-! ### `Ism(G_v)` on the factors `K_v` -/

section Factor

variable {D : InitialThetaData.{0}}

/-- **The action of `β ∈ Ism(G_v)` on `K_v`** through the Kummer identification
`𝒪^×(G_v) ⊗ ℚ ≅ K_v` (the identification of `kvAct`). -/
def kvIsm (v : Vnon D) (β : IsmG (Gv D v)) : Kv D v ≃+ Kv D v :=
  ismKummer (pv D v) (LogLink.gvEquivKv v) β

theorem kvIsm_mem_logShell_iff (v : Vnon D) (β : IsmG (Gv D v)) (x : Kv D v) :
    kvIsm v β x ∈ Iut.logShell (Kv D v) (pv D v) ↔ x ∈ Iut.logShell (Kv D v) (pv D v) :=
  ismKummer_mem_logShell_iff (p := pv D v) (ψ := LogLink.gvEquivKv v) β x

theorem kvIsm_conj (v : Vnon D) (σ : Gv D v ≃ₜ* Gv D v) (β : IsmG (Gv D v)) (x : Kv D v) :
    kvAct v σ (kvIsm v β (kvAct v σ.symm x)) = kvIsm v ⟨ismMap σ β, ismMap_mem σ β.2⟩ x :=
  ismKummer_conj (p := pv D v) (ψ := LogLink.gvEquivKv v) σ β x

theorem kvIsm_mul (v : Vnon D) (β β' : IsmG (Gv D v)) (x : Kv D v) :
    kvIsm v (β * β') x = kvIsm v β (kvIsm v β' x) :=
  ismKummer_mul (p := pv D v) (ψ := LogLink.gvEquivKv v) β β' x

theorem kvIsm_one (v : Vnon D) (x : Kv D v) : kvIsm v 1 x = x :=
  ismKummer_one (p := pv D v) (ψ := LogLink.gvEquivKv v) x

theorem kvIsm_congr (v : Vnon D) {β β' : IsmG (Gv D v)}
    (h : ∀ y ∈ monoShell' (Gv D v), ismTildeG (β : OxMuG (Gv D v) ≃* OxMuG (Gv D v)) y =
      ismTildeG (β' : OxMuG (Gv D v) ≃* OxMuG (Gv D v)) y) (x : Kv D v) :
    kvIsm v β x = kvIsm v β' x :=
  ismKummer_congr (p := pv D v) (ψ := LogLink.gvEquivKv v) h x

variable {p : Nat.Primes}

/-- **The action of `β ∈ Ism(G_v)` on `K_v` is `ℚ_p`-linear.** -/
def kvIsmLin (v : Vp D p) (β : IsmG (Gv D v.1)) :
    letI := padicAlgebra (p := p) v.2
    Kv D v.1 ≃ₗ[ℚ_[p]] Kv D v.1 :=
  letI := padicAlgebra (p := p) v.2
  ismKummerLin (p := pv D v.1) (q := p) (continuous_padicEmb v.2)
    (norm_natCast_lt_one_completion v.2) (norm_pv_lt_one v.1) (LogLink.gvEquivKv v.1) β

theorem kvIsmLin_apply (v : Vp D p) (β : IsmG (Gv D v.1)) (x : Kv D v.1) :
    kvIsmLin v β x = kvIsm v.1 β x := rfl

/-- **The action of `β ∈ Ism(G_v)` on the factor `K_v` of the concrete packets.** -/
def factorIsm (v : Vp D p) (β : IsmG (Gv D v.1)) :
    Factor D.Kt p (placeOf v.1) ≃ₗ[ℚ_[p]] Factor D.Kt p (placeOf v.1) :=
  letI := padicAlgebra (p := p) v.2
  ((factorEquiv v).symm.trans (kvIsmLin v β)).trans (factorEquiv v)

theorem factorIsm_factorMk (v : Vp D p) (β : IsmG (Gv D v.1)) (x : Kv D v.1) :
    factorIsm v β (factorMk p (placeOf v.1) x) = factorMk p (placeOf v.1) (kvIsm v.1 β x) := by
  letI := padicAlgebra (p := p) v.2
  change factorEquiv v (kvIsmLin v β ((factorEquiv v).symm (factorEquiv v x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- **The action on the factor preserves the factor log-shell `𝓘_v`.** -/
theorem factorIsm_mem_iff (v : Vp D p) (β : IsmG (Gv D v.1)) (y : Factor D.Kt p (placeOf v.1)) :
    factorIsm v β y ∈ factorLogShell p (placeOf v.1) ↔ y ∈ factorLogShell p (placeOf v.1) := by
  obtain ⟨x, rfl⟩ := factorMk_surjective p (placeOf v.1) y
  have hinj := factorMk_injective p _ (isOver_placeOf v)
  have key : ∀ z : Kv D v.1,
      factorMk p (placeOf v.1) z ∈ factorLogShell p (placeOf v.1) ↔
        z ∈ Iut.logShell (Kv D v.1) (pv D v.1) := by
    intro z
    have hp : (p : ℕ) = pv D v.1 := v.2.symm
    rw [factorLogShell, hinj.mem_set_image]
    exact Iff.of_eq (congrArg (fun q : ℕ => z ∈ Iut.logShell (Kv D v.1) q) hp)
  rw [factorIsm_factorMk, key, key, kvIsm_mem_logShell_iff]

/-- **Equivariance on the factor**: `σ ∘ β ∘ σ⁻¹ = ismMap σ β`. -/
theorem factorIsm_conj (v : Vp D p) (σ : Gv D v.1 ≃ₜ* Gv D v.1) (β : IsmG (Gv D v.1))
    (y : Factor D.Kt p (placeOf v.1)) :
    factorAct v σ (factorIsm v β (factorAct v σ.symm y)) =
      factorIsm v ⟨ismMap σ β, ismMap_mem σ β.2⟩ y := by
  obtain ⟨x, rfl⟩ := factorMk_surjective p (placeOf v.1) y
  rw [factorAct_factorMk, factorIsm_factorMk, factorAct_factorMk, factorIsm_factorMk, kvIsm_conj]

theorem factorIsm_mul (v : Vp D p) (β β' : IsmG (Gv D v.1)) (y : Factor D.Kt p (placeOf v.1)) :
    factorIsm v (β * β') y = factorIsm v β (factorIsm v β' y) := by
  obtain ⟨x, rfl⟩ := factorMk_surjective p (placeOf v.1) y
  rw [factorIsm_factorMk, factorIsm_factorMk, factorIsm_factorMk, kvIsm_mul]

theorem factorIsm_one (v : Vp D p) (y : Factor D.Kt p (placeOf v.1)) : factorIsm v 1 y = y := by
  obtain ⟨x, rfl⟩ := factorMk_surjective p (placeOf v.1) y
  rw [factorIsm_factorMk, kvIsm_one]

theorem factorIsm_congr (v : Vp D p) {β β' : IsmG (Gv D v.1)}
    (h : ∀ y ∈ monoShell' (Gv D v.1), ismTildeG (β : OxMuG (Gv D v.1) ≃* OxMuG (Gv D v.1)) y =
      ismTildeG (β' : OxMuG (Gv D v.1) ≃* OxMuG (Gv D v.1)) y)
    (y : Factor D.Kt p (placeOf v.1)) : factorIsm v β y = factorIsm v β' y := by
  obtain ⟨x, rfl⟩ := factorMk_surjective p (placeOf v.1) y
  rw [factorIsm_factorMk, factorIsm_factorMk, kvIsm_congr v.1 h]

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
and `e` (`readIsm_eq_on`). -/
def readIsm (e : X.C ≌ OrbitObj (Gv D v)) (φ : IsmOn X) : IsmG (Gv D v) :=
  Classical.choose ((mem_IsmOn_iff e).1 φ.2)

theorem readIsm_spec (e : X.C ≌ OrbitObj (Gv D v)) (φ : IsmOn X) (x : monoShell' (Gv D v)) :
    (φ : Equiv.Perm (LogShellV' X)) (Shell.mk e x) = Shell.mk e (ismSmul (readIsm e φ) x) :=
  Classical.choose_spec ((mem_IsmOn_iff e).1 φ.2) x

/-- **The action of `readIsm e φ` on `𝓘(G_v)` is determined by `φ` and `e`.** -/
theorem readIsm_eq_on {e : X.C ≌ OrbitObj (Gv D v)} {φ : IsmOn X} {β : IsmG (Gv D v)}
    (h : ∀ x, (φ : Equiv.Perm (LogShellV' X)) (Shell.mk e x) = Shell.mk e (ismSmul β x)) :
    ∀ y ∈ monoShell' (Gv D v), ismTildeG (readIsm e φ : OxMuG (Gv D v) ≃* OxMuG (Gv D v)) y =
      ismTildeG (β : OxMuG (Gv D v) ≃* OxMuG (Gv D v)) y := by
  intro y hy
  exact congrArg Subtype.val
    (logShellV'_mk_injective e ((readIsm_spec e φ ⟨y, hy⟩).symm.trans (h ⟨y, hy⟩)))

/-- **Changing the identification by `σ` conjugates the reading by `σ`.** -/
theorem readIsm_frame {e e' : X.C ≌ OrbitObj (Gv D v)} {σ : Gv D v ≃ₜ* Gv D v}
    (hi : Nonempty (e'.functor ≅ e.functor ⋙ OrbitObj.isoFunctor σ)) (φ : IsmOn X) :
    ∀ y ∈ monoShell' (Gv D v), ismTildeG (readIsm e' φ : OxMuG (Gv D v) ≃* OxMuG (Gv D v)) y =
      ismTildeG (ismMap σ (readIsm e φ)) y := by
  refine readIsm_eq_on (β := ⟨ismMap σ (readIsm e φ), ismMap_mem σ (readIsm e φ).2⟩) fun x => ?_
  have h1 : (Shell.mk e' x : LogShellV' X) =
      Shell.mk e ((logShellAct' (Gv D v)).act σ.symm x) := by
    rw [Shell.mk_eq_mk_act (A := logShellAct' (Gv D v)) hi, AutAction.act_act_symm]
  rw [h1, readIsm_spec, Shell.mk_eq_mk_act (A := logShellAct' (Gv D v)) hi]
  congr 1
  apply Subtype.ext
  change tildeMap σ (ismTildeG (readIsm e φ : OxMuG (Gv D v) ≃* OxMuG (Gv D v))
    (tildeMap σ.symm x)) = ismTildeG (ismMap σ (readIsm e φ)) x
  exact tildeMap_ismTildeG σ _ x

/-- **The reading of the transported `Ism` through the transported identification** is the
reading of `φ` through `e`. -/
theorem readIsm_ismOnMap {Y : DVdashComp D v} (c : CatIsom X.C Y.C) (e : X.C ≌ OrbitObj (Gv D v))
    (φ : IsmOn X) :
    ∀ y ∈ monoShell' (Gv D v),
      ismTildeG (readIsm (c.out.symm.trans e) (ismOnMap c φ) :
        OxMuG (Gv D v) ≃* OxMuG (Gv D v)) y =
      ismTildeG (readIsm e φ : OxMuG (Gv D v) ≃* OxMuG (Gv D v)) y := by
  refine readIsm_eq_on fun x => ?_
  rw [coe_ismOnMap_apply, ← Shell.map_mk_out (A := logShellAct' (Gv D v)) c e x,
    Shell.map_symm_map, readIsm_spec, Shell.map_mk_out]

theorem readIsm_one (e : X.C ≌ OrbitObj (Gv D v)) :
    ∀ y ∈ monoShell' (Gv D v),
      ismTildeG (readIsm e 1 : OxMuG (Gv D v) ≃* OxMuG (Gv D v)) y =
      ismTildeG ((1 : IsmG (Gv D v)) : OxMuG (Gv D v) ≃* OxMuG (Gv D v)) y :=
  readIsm_eq_on fun x => by
    change Shell.mk e x = Shell.mk e ((1 : IsmG (Gv D v)) • x)
    rw [one_smul]

theorem readIsm_mul (e : X.C ≌ OrbitObj (Gv D v)) (φ φ' : IsmOn X) :
    ∀ y ∈ monoShell' (Gv D v),
      ismTildeG (readIsm e (φ * φ') : OxMuG (Gv D v) ≃* OxMuG (Gv D v)) y =
      ismTildeG ((readIsm e φ * readIsm e φ' : IsmG (Gv D v)) :
        OxMuG (Gv D v) ≃* OxMuG (Gv D v)) y :=
  readIsm_eq_on fun x => by
    change (φ : Equiv.Perm (LogShellV' X)) ((φ' : Equiv.Perm (LogShellV' X)) (Shell.mk e x)) = _
    rw [readIsm_spec, readIsm_spec]
    change Shell.mk e (readIsm e φ • readIsm e φ' • x) = Shell.mk e ((readIsm e φ * readIsm e φ') • x)
    rw [mul_smul]

end Read

/-! ### The action on the tensor packets -/

section Packets

variable {D : InitialThetaData.{0}} {P : Input D} {j : Fin (lstar D + 1)} {p : Nat.Primes}

/-- **The family of factor automorphisms of `β ∈ Ind2At P`, read through identifications `e`**:
at the label `t` and the place `v ∣ p`, the copy `β_{j,t,v} ∈ IsmOn(P_{j,t,v})` read through
`e_{t,v}` and acting on `K_v` (`factorIsm`). -/
def ismAuts (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p))
    (β : Ind2At P) : FactorAuts D j p :=
  fun t v => factorIsm v (readIsm (e t v) ((β j t).1 v.1))

theorem modelAut_of_forall (b : FactorAuts D j p) (h : ∀ t v y, b t v y = y)
    (x : ⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) :
    modelAut b x = x := by
  have h' : (fun t : Fin (j + 1) => LinearMap.pi fun v : Vp D p =>
      (b t v).toLinearMap ∘ₗ LinearMap.proj v) = fun _ => LinearMap.id := by
    funext t
    exact LinearMap.ext fun y => funext fun v => h t v (y v)
  rw [modelAut, h', PiTensorProduct.map_id]
  rfl

theorem modelAut_modelAut (b b' : FactorAuts D j p)
    (x : ⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) :
    modelAut b (modelAut b' x) = modelAut (fun t v => (b' t v).trans (b t v)) x := by
  rw [modelAut, modelAut, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp, modelAut]
  congr 2

/-- **Changing the identifications by `σ` intertwines the factor automorphisms** with the action
of `σ`. -/
theorem ismAuts_packetAct {e e' : Packet.Frames (G := fun v : Vp D p => Gv D v.1)
      (capsuleCat P j p)} {σ : Fin (j + 1) → ∀ v : Vp D p, Gv D v.1 ≃ₜ* Gv D v.1}
    (hi : ∀ t v, Nonempty ((e' t v).functor ≅ (e t v).functor ⋙ OrbitObj.isoFunctor (σ t v)))
    (β : Ind2At P) (x : ⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) :
    modelAut (ismAuts e' β) ((factorFamily D p).packetAct σ x) =
      (factorFamily D p).packetAct σ (modelAut (ismAuts e β) x) := by
  rw [modelAut, LinAutFamily.packetAct, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    LinAutFamily.packetAct, modelAut, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  congr 2
  funext t
  refine LinearMap.ext fun y => funext fun v => ?_
  change factorIsm v (readIsm (e' t v) ((β j t).1 v.1)) (factorAct v (σ t v) (y v)) =
    factorAct v (σ t v) (factorIsm v (readIsm (e t v) ((β j t).1 v.1)) (y v))
  rw [factorIsm_congr v (readIsm_frame (hi t v) _), ← factorIsm_conj,
    show factorAct v (σ t v).symm (factorAct v (σ t v) (y v)) = y v from
      (factorFamily D p).act_symm_act v (σ t v) (y v)]

/-- **The action of the (Ind2)-group on the tensor packet**: `[(e, x)] ↦ [(e, (⊗_t ⊕_v β_{t,v}) x)]`
with `β_{t,v}` the copy at `P_{j,t,v}` read through `e_{t,v}` and acting on `K_v`. -/
def ismPacket (β : Ind2At P) : TensorPacket P j p → TensorPacket P j p :=
  Quotient.lift (s := Packet.setoid (factorFamily D p) (capsuleCat P j p))
    (fun a => Packet.mk a.1 (modelAut (ismAuts a.1 β) a.2)) fun a b ⟨σ, hi, hx⟩ =>
      Packet.mk_eq_mk.2 ⟨σ, hi, by
        change modelAut (ismAuts b.1 β) b.2 = _
        rw [hx, ismAuts_packetAct hi]⟩

theorem ismPacket_mk (β : Ind2At P)
    (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p))
    (x : ⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) :
    ismPacket β (Packet.mk e x : TensorPacket P j p) =
      Packet.mk e (modelAut (ismAuts e β) x) := rfl

theorem ismPacket_one (s : TensorPacket P j p) : ismPacket 1 s = s := by
  obtain ⟨e, x, rfl⟩ := Packet.mk_surjective s
  rw [ismPacket_mk]
  congr 1
  refine modelAut_of_forall _ (fun t v y => ?_) x
  change factorIsm v (readIsm (e t v) 1) y = y
  rw [factorIsm_congr v (readIsm_one (e t v)), factorIsm_one]

theorem ismPacket_mul (β γ : Ind2At P) (s : TensorPacket P j p) :
    ismPacket (β * γ) s = ismPacket β (ismPacket γ s) := by
  obtain ⟨e, x, rfl⟩ := Packet.mk_surjective s
  rw [ismPacket_mk, ismPacket_mk, ismPacket_mk, modelAut_modelAut]
  congr 1
  congr 1
  funext t v
  refine LinearEquiv.ext fun y => ?_
  change factorIsm v (readIsm (e t v) ((β j t).1 v.1 * (γ j t).1 v.1)) y =
    factorIsm v (readIsm (e t v) ((β j t).1 v.1)) (factorIsm v (readIsm (e t v) ((γ j t).1 v.1)) y)
  rw [factorIsm_congr v (readIsm_mul (e t v) _ _), factorIsm_mul]

/-- **The (Ind2)-group acts on the tensor packets.** -/
instance (P : Input D) (j : Fin (lstar D + 1)) (p : Nat.Primes) :
    MulAction (Ind2At P) (TensorPacket P j p) where
  smul := ismPacket
  one_smul := ismPacket_one
  mul_smul := ismPacket_mul

theorem ind2_smul_mk (β : Ind2At P)
    (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p))
    (x : ⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) :
    β • (Packet.mk e x : TensorPacket P j p) = Packet.mk e (modelAut (ismAuts e β) x) := rfl

/-- **The transport of the packets is (Ind2)-equivariant**: for an isomorphism `f : P ⟶ Q` of
processions, `f_*(β · s) = (Ind2At.map f β) · f_*(s)`. The copy at `P_{j,π⁻¹ s,v}` is
transported to the copy at `Q_{j,s,v}` by conjugation (`ismOnMap`), and reading it through the
transported identification gives the same element of `Ism(G_v)` on `𝓘(G_v)`
(`readIsm_ismOnMap`). -/
theorem TensorPacket.map_ismPacket {Q : Input D} (f : P ⟶ Q) (β : Ind2At P)
    (s : TensorPacket P j p) :
    TensorPacket.map f j p (β • s) = Ind2At.map f β • TensorPacket.map f j p s := by
  obtain ⟨e, x, rfl⟩ := Packet.mk_surjective s
  rw [ind2_smul_mk]
  change Packet.mk _ (PiTensorProduct.reindex ℚ_[p] _ (Procession.Hom.perm f j)
      (modelAut (ismAuts e β) x)) =
    Packet.mk _ (modelAut (ismAuts _ (Ind2At.map f β))
      (PiTensorProduct.reindex ℚ_[p] _ (Procession.Hom.perm f j) x))
  congr 1
  rw [modelAut, modelAut, ← PiTensorProduct.map_reindex]
  congr 2
  funext s
  refine LinearMap.ext fun y => funext fun v => ?_
  change factorIsm v (readIsm (e ((Procession.Hom.perm f j).symm s) v)
      ((β j ((Procession.Hom.perm f j).symm s)).1 v.1)) (y v) =
    factorIsm v (readIsm (((isoAtClass f j p s v).out).symm.trans
      (e ((Procession.Hom.perm f j).symm s) v))
      (ismOnMap (isoAtClass f j p s v) ((β j ((Procession.Hom.perm f j).symm s)).1 v.1))) (y v)
  rw [factorIsm_congr v (readIsm_ismOnMap _ _ _)]

/-! ### Invariance of the integral structures and of the log-volumes -/

/-- **The reading of the image of a region under `β`** is the image of its reading under the
factor automorphisms `ismAuts e β`. -/
theorem reading_smul_set (β : Ind2At P)
    (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p))
    (S : Set (TensorPacket P j p)) :
    Packet.reading e (β • S) = modelAut (ismAuts e β) '' Packet.reading e S := by
  ext y
  constructor
  · rintro ⟨s, hs, hsy⟩
    obtain ⟨x, rfl⟩ := Packet.mk_surjective_of_frames (A := factorFamily D p)
      (fun _ => orbitEquivRecon_of_profinite) e s
    refine ⟨x, hs, (TensorPacket.modelEquiv P j p e).injective ?_⟩
    exact hsy
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩

/-- **`Ism` preserves the integral structure `I(P_j)_p`** (IUT III, Proposition 3.2 (ii),
Theorem 3.11 (i), (Ind2): the copies of `Ism` preserve the log-shells `𝓘_v`, hence
`⊗_t ⊕_v 𝓘_v`; `modelAut_mem_modelLattice`). -/
theorem smul_packetIntegral_subset (β : Ind2At P) :
    β • packetIntegral P j p ⊆ packetIntegral P j p := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨e, x, rfl⟩ := Packet.mk_surjective s
  change Packet.mk e (modelAut (ismAuts e β) x) ∈ _
  rw [mk_mem_packetIntegral_iff] at hs ⊢
  exact modelAut_mem_modelLattice _ (fun t v y hy => (factorIsm_mem_iff v _ y).2 hy) hs

theorem smul_packetIntegral (β : Ind2At P) : β • packetIntegral P j p = packetIntegral P j p := by
  refine (smul_packetIntegral_subset β).antisymm fun s hs => ?_
  refine ⟨β⁻¹ • s, smul_packetIntegral_subset β⁻¹ ⟨s, hs, rfl⟩, ?_⟩
  change β • β⁻¹ • s = s
  rw [smul_inv_smul]

/-- **IUT III, Proposition 3.9 (i), for the (Ind2)-copies of `Ism` on the genuine packets**: the
log-volume of a region of `I^ℚ(P_j)_p` in every summand `⊗_t K_{c t}` is invariant under
`β ∈ Ind2At P` (the factor automorphisms preserve the log-shells `𝓘_v`, so the summand
automorphism has modulus `1`, `componentVol_proj_modelAut`). -/
theorem packetVol_smul (β : Ind2At P) (c : Fin (j + 1) → Vp D p)
    (S : Set (TensorPacket P j p)) : packetVol P j p c (β • S) = packetVol P j p c S := by
  rw [packetVol, packetVol, reading_smul_set]
  exact componentVol_proj_modelAut _ (fun t v y => factorIsm_mem_iff v _ y) c _

end Packets

end Iut.Multiradial.LogShell
