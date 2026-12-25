/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Input
import Iut.Multiradial.LogShell.Frame

/-!
# Mono-analytic log-shells of `D^⊢`-prime-strips at `V^non` (MR30 Phase I, WP-A1)

IUT III, Proposition 1.2 (ix) (and Remark 1.2.1), [AbsTopIII], Proposition 5.8 (ii): the
mono-analytic log-shell `𝓘(†D^⊢_v)` of the constituent `†D^⊢_v` of a `D^⊢`-prime-strip is
constructed from the category `†D^⊢_v` alone: `†D^⊢_v` is equivalent to `B(G_v)⁰`, the
category determines the topological group `G_v` up to inner automorphisms ([Mzk2],
Proposition 3.2), and the log-shell `𝓘(G) = (p*)⁻¹ · 𝒪^×(G) ⊆ 𝒪^×(G) ⊗ ℚ` is constructed
group-theoretically from `G` ([AbsTopIII], Proposition 5.8 (ii); `Iut.Reconstruction.monoLogShell`)
and is insensitive to inner automorphisms (they act trivially on `G^ab`).

## Main definitions

* `logShellAct G`: the action of `Aut(G)` on `𝓘(G)` through `ℚ ⊗ 𝒪^×(ψ)` (`unitsQEquiv`,
  `map_monoLogShell`); inner automorphisms act trivially (`logShellAct_innerTrivial`);
* **`LogShellV X`** for a constituent `X = †D^⊢_v`: the contracted product
  `{(e, x) | e : X ≌ B(G_v)⁰, x ∈ 𝓘(G_v)} / Aut(G_v)` of `LogShell/Frame.lean` (no choice);
* **`logShellFunctor D : DVdashStrip D ⥤ Type`**, `P ↦ ∏_{v ∈ V^non} 𝓘(P_v)`: the
  mono-analytic log-shells of a `D^⊢`-prime-strip at `V^non`, functorial in isomorphisms of
  `D^⊢`-prime-strips (IUT I, §0: classes of equivalences; `PrimeStrip.DVdashStrip.groupoid`).

## Main results

* **`tautEquiv v`**: at the tautological `D^⊢`-strip `DVdashStrip.ofThetaData D` (`D^⊢_v =
  B(G_v)⁰` itself), `LogShellV` is in canonical bijection with the group-theoretic log-shell
  `𝓘(G_v)`. Surjectivity is [Mzk2], Proposition 3.2 for the profinite `G_v`
  (`orbitEquivRecon_of_profinite`); injectivity is the rigidity of `B(G)⁰`
  (`conj_of_isoFunctor_iso`). Both are proved (no hypothesis).
* **`kummerTaut v`, `kummerTaut_injective`, `range_kummerTaut`** (Kummer identification, IUT III,
  Proposition 1.2 (viii) at the tautological strip): `LogShellV` of the tautological strip is
  mapped injectively onto the holomorphic log-shell `ι(𝓘_{K_v}) ⊆ \bar{ℚ}_p` (through
  `galoisMonoLog`, local class field theory and `log_k`; `LogLink.logLink_prop12_viii`).
* `logVolV v = monoLogVol G_v` (the log-volume of `𝓘(†D^⊢_v)`, computed from `G_v` alone, hence the
  same for every constituent) is the normalised Haar log-volume of `𝓘_{K_v}`
  (`logVolV_eq_haar`, from `LogLink.logLink_prop12_ix`).

## The `Ism`-action

`PrimeStrip.IsmV D v` is a fixed subgroup of `Aut(O^{×μ}_{\bar{ℚ}_p})`. It does not commute with the
action of `Aut(G_v)` on `𝓘(G_v)` in general, so it cannot act naturally on the log-shells of all
strips through a fixed identification. The natural action is by `Ism(†D^⊢_v)`, built from `G_v`
alone: `LogShell/Ism.lean` (`IsmOn`, on the log-shell `LogShellV'` inside `k∼`). It is identified
with `IsmV` at the tautological strip in two steps, `mem_IsmG_iff_Ism` (`LogShell/Kummer.lean`) and
`mem_Ism_iff_IsmR` (`LogShell/IsmCompare.lean`); the composite single theorem is not stated.
The comparison of `LogShellV`
(inside `𝒪^×(G) ⊗ ℚ`) with `LogShellV'` (inside `ℚ ⊗ O^{×μ}(G)`) is not formalised. Both are
identified with `ι(𝓘_{K_v})` at the tautological strip (`range_kummerTaut`,
`range_kummerTaut'`). `V^arc` is WP-A2.
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip

/-! ### The action of `Aut(G)` on `𝓘(G)` -/

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem unitsQEquiv_refl (x : unitsQ G) : unitsQEquiv (ContinuousMulEquiv.refl G) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a u =>
    change a ⊗ₜ Additive.ofMul (abUnitsEquiv (ContinuousMulEquiv.refl G) u.toMul) = _
    rw [abUnitsEquiv_refl]
    rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-- **Inner automorphisms act trivially on `𝒪^×(G)`** (it lies in `G^ab`). -/
theorem abUnitsEquiv_inner (σ : G ≃ₜ* G) (γ : G) (hσ : ∀ g, σ g = γ * g * γ⁻¹)
    (u : abUnits G) : abUnitsEquiv σ u = u := by
  apply Subtype.ext
  change abEquiv σ (u : TopologicalAbelianization G) = u
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (u : TopologicalAbelianization G)
  rw [← hg, abEquiv_mk, hσ, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    mul_right_comm, mul_inv_cancel, one_mul]

theorem unitsQEquiv_inner (σ : G ≃ₜ* G) (γ : G) (hσ : ∀ g, σ g = γ * g * γ⁻¹)
    (x : unitsQ G) : unitsQEquiv σ x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a u =>
    change a ⊗ₜ Additive.ofMul (abUnitsEquiv σ u.toMul) = _
    rw [abUnitsEquiv_inner σ γ hσ]
    rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem unitsQEquiv_mem_monoLogShell (σ : G ≃ₜ* G) {x : unitsQ G} (hx : x ∈ monoLogShell G) :
    unitsQEquiv σ x ∈ monoLogShell G := by
  rw [← map_monoLogShell σ]
  exact Set.mem_image_of_mem _ hx

variable (G) in
/-- **The action of `Aut(G)` on the mono-analytic log-shell `𝓘(G)`** ([AbsTopIII], Proposition
5.8 (ii): `𝓘(G)` is functorial in isomorphisms of topological groups). -/
def logShellAct : AutAction G (monoLogShell G) where
  act σ x := ⟨unitsQEquiv σ x, unitsQEquiv_mem_monoLogShell σ x.2⟩
  act_refl _ := Subtype.ext (unitsQEquiv_refl _)
  act_trans σ τ _ := Subtype.ext (unitsQEquiv_trans σ τ _)

/-- **`𝓘(G)` depends on `G` only up to inner automorphisms.** -/
theorem logShellAct_innerTrivial : (logShellAct G).InnerTrivial :=
  fun σ γ hσ _ => Subtype.ext (unitsQEquiv_inner σ γ hσ _)

end Group

/-! ### The log-shell of a constituent `†D^⊢_v` and of a `D^⊢`-prime-strip -/

section Strip

variable {D : InitialThetaData.{0}}

/-- **The mono-analytic log-shell `𝓘(†D^⊢_v)` of a constituent `†D^⊢_v`** (IUT III, Proposition
1.2 (ix)): the group-theoretic log-shell `𝓘(G_v)`, read on `†D^⊢_v` through its
identifications with `D^⊢_v = B(G_v)⁰` (`Shell`). -/
def LogShellV {v : Vnon D} (X : DVdashComp D v) : Type :=
  Shell (logShellAct (Gv D v)) X.C

/-- `𝓘(†D^⊢_v)` is non-empty. -/
instance {v : Vnon D} (X : DVdashComp D v) : Nonempty (LogShellV X) :=
  ⟨Shell.mk X.equiv_model.some ⟨_, ⟨1, rfl⟩⟩⟩

/-- Transport of `𝓘(†D^⊢_v)` along an isomorphism `†D^⊢_v ⥲ ‡D^⊢_v` (IUT I, §0). -/
def LogShellV.map {v : Vnon D} {X Y : DVdashComp D v} (c : CatIsom X.C Y.C) :
    LogShellV X → LogShellV Y :=
  Shell.map c

variable (D) in
/-- **A group-theoretic datum of the `G_v`, read on the `D^⊢`-prime-strips**: for data `S v` with
functorial `Aut(G_v)`-actions, `P ↦ ∏_{v ∈ V^non} Shell (A v) P_v`, a functor on the groupoid of
`D^⊢`-prime-strips (isomorphisms in the sense of IUT I, §0). -/
def stripFunctor {S : Vnon D → Type} (A : ∀ v, AutAction (Gv D v) (S v)) :
    DVdashStrip D ⥤ Type where
  obj P := ∀ v : Vnon D, Shell (A v) (P.non.comp v).C
  map {P Q} f := TypeCat.ofHom fun s v => Shell.map ((f : P.IsoClass Q).1 v) (s v)
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro s
    funext v
    exact Shell.map_refl_apply (s v)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    funext v
    exact Shell.map_trans_apply _ _ (s v)

theorem stripFunctor_map_apply {S : Vnon D → Type} (A : ∀ v, AutAction (Gv D v) (S v))
    {P Q : DVdashStrip D} (f : P ⟶ Q) (s : (stripFunctor D A).obj P) (v : Vnon D) :
    (stripFunctor D A).map f s v = Shell.map ((f : P.IsoClass Q).1 v) (s v) := rfl

variable (D) in
/-- **The mono-analytic log-shells of a `D^⊢`-prime-strip at `V^non`** (IUT III, Proposition
1.2 (ix), Theorem 3.11 (i)(a)): `P ↦ ∏_{v ∈ V^non} 𝓘(P_v)`, a functor on the groupoid of
`D^⊢`-prime-strips (isomorphisms in the sense of IUT I, §0). -/
def logShellFunctor : DVdashStrip D ⥤ Type :=
  stripFunctor D fun v => logShellAct (Gv D v)

theorem logShellFunctor_obj (P : DVdashStrip D) :
    (logShellFunctor D).obj P = ∀ v : Vnon D, LogShellV (P.non.comp v) := rfl

theorem logShellFunctor_map_apply {P Q : DVdashStrip D} (f : P ⟶ Q)
    (s : (logShellFunctor D).obj P) (v : Vnon D) :
    (logShellFunctor D).map f s v = LogShellV.map ((f : P.IsoClass Q).1 v) (s v) := rfl

end Strip

/-! ### The tautological `D^⊢`-prime-strip: `𝓘(D^⊢_v) = 𝓘(G_v)` -/

section Taut

variable {D : InitialThetaData.{0}} (v : Vnon D)

instance : T2Space (Gv D v) := krullTopology_t2

/-- **At the tautological strip, `𝓘(D^⊢_v)` is the group-theoretic `𝓘(G_v)`**: the reading
through the identity of `D^⊢_v = B(G_v)⁰` is a bijection (reconstruction, [Mzk2], Proposition
3.2, and rigidity of `B(G_v)⁰` for the profinite `G_v`). -/
def tautEquiv :
    monoLogShell (Gv D v) ≃ LogShellV ((DVdashStrip.ofThetaData D).non.comp v) :=
  Shell.modelEquiv (A := logShellAct (Gv D v)) orbitEquivRecon_of_profinite
    hasONSBasis_of_profinite Theater.isONSComplete_of_compact logShellAct_innerTrivial

theorem tautEquiv_apply (x : monoLogShell (Gv D v)) :
    tautEquiv v x = Shell.mk CategoryTheory.Equivalence.refl x := rfl

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv isAlgebraic_padicAlg

open Iut.Reconstruction.PadicSub in
attribute [local instance] finiteDimensional_Lv_rigid in
/-- **The Kummer identification of `𝓘(D^⊢_v)` with the holomorphic log-shell** (IUT III,
Proposition 1.2 (viii) at the tautological strip): `𝓘(G_v) → ℚ ⊗ 𝒪^×_{K_v} → k∼ ≅ \bar{ℚ}_p`
(local class field theory and `log_k`; `galoisMonoLog`, `LogLink.logRingEquiv`). -/
def kummerTaut (s : LogShellV ((DVdashStrip.ofThetaData D).non.comp v)) :
    PadicAlgCl (pv D v) :=
  LogLink.logRingEquiv (pv D v)
    (galoisMonoLog (p := pv D v) (ContinuousMulEquiv.refl (Gv D v))
      ((tautEquiv v).symm s : unitsQ (Gv D v)))

open Iut.Reconstruction.PadicSub in
attribute [local instance] finiteDimensional_Lv_rigid in
theorem galoisMonoLog_refl_injective :
    Function.Injective (galoisMonoLog (p := pv D v) (ContinuousMulEquiv.refl (Gv D v))) := by
  intro x y h
  have h' := (logEquivMu (pv D v) (PadicAlgCl (pv D v))).symm.injective h
  exact (monoLogEquiv (p := pv D v) (ContinuousMulEquiv.refl (Gv D v))).injective
    ((algebraMap (Lv D v) (PadicAlgCl (pv D v))).injective h')

/-- **The Kummer identification is injective.** -/
theorem kummerTaut_injective : Function.Injective (kummerTaut v) := by
  intro s t h
  apply (tautEquiv v).symm.injective
  apply Subtype.ext
  exact galoisMonoLog_refl_injective v ((LogLink.logRingEquiv (pv D v)).injective h)

open Iut.Reconstruction.PadicSub in
attribute [local instance] finiteDimensional_Lv_rigid in
/-- **The Kummer identification maps `𝓘(D^⊢_v)` onto `ι(𝓘_{K_v})`** (IUT III, Proposition 1.2
(viii); `LogLink.logLink_prop12_viii`). -/
theorem range_kummerTaut :
    Set.range (kummerTaut v) = LogLink.iotaV v '' logShell (Kv D v) (pv D v) := by
  have h := LogLink.logLink_prop12_viii v (FStrip.ofThetaData D)
  rw [← h.2, ← h.1]
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨_, ((tautEquiv v).symm s).2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨tautEquiv v ⟨x, hx⟩, by simp only [kummerTaut, Equiv.symm_apply_apply]⟩

/-- **The log-volume of `𝓘(†D^⊢_v)`** (IUT III, Proposition 1.2 (ix)): the number `monoLogVol G_v`
computed from the topological group `G_v` alone ([AbsTopIII], Proposition 5.8 (iii)); it is the
same for every constituent `†D^⊢_v`, since it only depends on the isomorphism class of `G_v`
(`monoLogVol_congr`). -/
def logVolV : ℝ := monoLogVol (Gv D v)

/-- **`logVolV v` is the normalised Haar log-volume of `𝓘_{K_v}`** (IUT III, Proposition 1.2
(ix); `LogLink.logLink_prop12_ix`). -/
theorem logVolV_eq_haar [MeasurableSpace (Kv D v)] [BorelSpace (Kv D v)]
    (μ : MeasureTheory.Measure (Kv D v)) [μ.IsAddLeftInvariant]
    (h0 : μ (Metric.closedBall 0 1) ≠ 0) (hfin : μ (Metric.closedBall 0 1) ≠ ⊤) :
    Real.log ((μ (logShell (Kv D v) (pv D v))).toReal / (μ (Metric.closedBall 0 1)).toReal) /
        Module.finrank ℚ_[pv D v] (Kv D v) = logVolV v := by
  have h := LogLink.logLink_prop12_ix v (FStrip.ofThetaData D) μ h0 hfin
  rw [LogLink.preimage_logLinkShell] at h
  exact h

end Taut

end Iut.Multiradial.LogShell
