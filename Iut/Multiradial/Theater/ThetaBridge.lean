/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Theater.ThetaPmBridge

/-!
# `D-Θ`-bridges and the `D-Θ`-bridge of a `D-Θ^±`-bridge (MR30 Phase I, WP-H2e)

IUT I, Example 4.4, Definition 4.6 (ii) and Proposition 6.7 (`references/iut1.txt` l.6374–6490,
l.6750–6775, l.10235–10262), at the level of objects and at `v ∈ V^non`.

## Contents

* `Induces.pull`, `IsIsom.pull`, **`PolyMor.pull_full`**: the transport of the full
  poly-isomorphism along equivalences is the full poly-isomorphism (generic).
* **The model `D-Θ`-bridge** `phiThetaModel D sec j v` (Example 4.4 (ii)–(iv)): at `v ∈ V^good` the
  full poly-isomorphism `D_{v_j} → D_{>,v}` (Example 4.4 (iii)); at `v ∈ V^bad` the morphisms
  `D_{v_j} ⥲ B(Π_v)⁰ → B(Π_v)⁰ ⥲ D_{>,v}` induced by `Π_v ↠ G_v → Π_v` for the sections
  `G_v → Π_v` in `sec v hv j`.
* **`DThetaBridge D sec`, a `D-Θ`-bridge** (Definition 4.6 (ii)) indexed by `J = F_ℓ^⋇`
  (`JStar D`, as in `DHT`), with the defining condition `isTheta` (isomorphisms with the model).
  **`DThetaBridge.phi_good`**: at `v ∈ V^good` every constituent of every `D-Θ`-bridge *is* the
  full poly-isomorphism (independently of the chosen isomorphisms, from `PolyMor.pull_full`).
* **Proposition 6.7** (`DPmBridge.toTheta`): from a `D-Θ^±`-bridge `†D_T → †D_≻`, the `D-Θ`-bridge
  `†D_{T^⋇} → †D_>` with `†D_{T^⋇,j} = †D_{t_j}` for a representative `t_j ∈ T` of `j ∈ |T| ∖ {0}`
  (`DPmBridge.rep`), `†D_> = †D_≻`, and constituents
  * at `v ∈ V^good`: the full poly-isomorphisms (`toTheta_phi_good`, **proved**, choice-free),
    which contain the `+`-full poly-isomorphisms of the `D-Θ^±`-bridge (`phi_subset_toTheta_good`:
    "replacing the `+`-full poly-morphisms at `V^good` by the full poly-morphisms");
  * at `v ∈ V^bad`: the transport of the model along isomorphisms chosen from `isPm`
    (`Classical.choose`). **This depends on the chosen isomorphisms and on `sec`.**

## The evaluation sections are an input (blocker (b) of WP-H2e)

The genuine evaluation sections `G_v → Π_v` at `v ∈ V^bad` (IUT I, Example 4.4 (i): sections
arising from the evaluation points, the `μ_-`-translates of the cusps, IUT II Cor 2.4,
[SemiAnbd] Thm 6.8 (iii)) are **not constructed** for the repository's `Π_v` (the tempered group of
`X̲_v`): the decomposition group of a place over a `K_v`-rational point gives a section only after
a change of base point (`PrimeStrip/PivBadH3.lean` does this for the compact lift under the
countability and Galois-surjectivity inputs there), and the evaluation points are known only in
the coordinates of MR14's Tate curve (WP-B2a, `EtaleTheta/ThetaEvalPoints.lean`), not on `X̲_v`
of `D`. Therefore the
`V^bad` part of `phiThetaModel`, `DThetaBridge` and `toTheta` is a function of an arbitrary family
`sec : SectionFamily D` of sets of continuous homomorphisms `G_v → Π_v` (not required to be
sections). **Nothing here is about the genuine evaluation sections**; the `V^good` statements do
not depend on `sec`. WP-B2c (`MonoTheta/EvalSectionV.lean`) constructs sections `evalSecV` of
`Π_v ↠ Gal(k̄/K_v)` (`k̄ ⊆ Ω_v`) from `K_v`-rational points of `X̲_v`; they are not used here because `sec`
is indexed by `G_v = Gal(Q̄_p/K_v)` and no identification of the two compatible with `piToG` is
formalised, and because the rational points are not shown to lie over the evaluation points.

## What is by construction

* `DThetaBridge.ofThetaData` (model) and `toTheta`'s `isTheta` hold by construction.
* Not proved: that `toTheta` is well defined up to a unique isomorphism, its functoriality
  (Proposition 6.7 "functorial algorithm"), and the gluing of the `D-Θ`-bridge with the
  `D-NF`-bridge of a `DHT` (Corollaries 5.6 (iii), 6.12 (ii); the capsule `†D_J` of `DHT` is
  still independent of `†D_T`). The identification of `†D_≻` with `†D_0` via `†φ^Θ±_0`
  (Proposition 6.7) is not made: `†D_>` is `†D_≻`.
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory NumberField Iut.HodgeTheater PmTorsor PrimeStrip Iut.Anabelian

/-! ### Transport of the full poly-isomorphism -/

section Full

universe u₁ v₁ u₂ v₂ u₄ v₄ u₅ v₅

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₁' : Type u₄} [Category.{v₄} C₁'] {C₂' : Type u₅} [Category.{v₅} C₂']
  {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]

/-- **Transport of an induced morphism**: if `m` is induced by `E`, its transport along `E₁`, `E₂`
is induced by `E₁ ⋙ E ⋙ E₂⁻¹`. -/
theorem Induces.pull (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) {E : C₁ ≌ C₂} {m : GalMor C₁ C₂ G₁ G₂}
    (h : Induces E m) : Induces (E₁.trans (E.trans E₂.symm)) (GalMor.pull E₁ E₂ m) := by
  obtain ⟨t, σ, rfl, hf, ⟨i⟩⟩ := h
  refine ⟨t.pull E₁ E₂, σ, rfl, hf, ⟨?_⟩⟩
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E₁.functor
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.functor
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E₂.counitIso _ ≪≫
        Functor.leftUnitor _) ≪≫ i) ≪≫ (Functor.associator _ _ _).symm

theorem IsIsom.pull (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) {m : GalMor C₁ C₂ G₁ G₂} (h : IsIsom m) :
    IsIsom (GalMor.pull E₁ E₂ m) :=
  let ⟨_, hE⟩ := h
  ⟨_, hE.pull E₁ E₂⟩

/-- **The transport of the full poly-isomorphism is the full poly-isomorphism.** -/
theorem PolyMor.pull_full (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) :
    (PolyMor.full C₁ C₂ G₁ G₂).pull E₁ E₂ = PolyMor.full C₁' C₂' G₁ G₂ := by
  ext m
  constructor
  · rintro ⟨m₀, h, rfl⟩
    exact h.pull E₁ E₂
  · intro h
    exact ⟨_, h.pull E₁.symm E₂.symm, GalMor.pull_pull_symm E₁ E₂ m⟩

lemma PolyMor.pull_mono (E₁ : C₁' ≌ C₁) (E₂ : C₂' ≌ C₂) {P P' : PolyMor C₁ C₂ G₁ G₂}
    (h : P ⊆ P') : P.pull E₁ E₂ ⊆ P'.pull E₁ E₂ :=
  Set.image_mono h

end Full

/-! ### The model `D-Θ`-bridge -/

attribute [local instance low] Classical.propDecidable

variable (D : InitialThetaData.{0})

/-- The prime `ℓ` of initial Θ-data is an odd prime. -/
local instance oddPrimeEllTheta : HodgeTheater.OddPrime D.ℓ :=
  ⟨D.prime.ℓ_prime, by have := D.prime.five_le; change 2 < D.prime.ℓ; omega⟩

/-- **A family of candidate evaluation sections** at `V^bad`, indexed by `j ∈ F_ℓ^⋇`: an
*input* of the `V^bad` part of the constructions below (the genuine evaluation sections are not
constructed; see the module docstring). -/
abbrev SectionFamily : Type :=
  ∀ v : Vnon D, v ∈ D.VBad → JStar D → Set (Gv D v →ₜ* (Piv D v).carrier)

/-- The endomorphism of `B(Π_v)⁰` induced by `Π_v ↠ G_v → Π_v` for `s : G_v → Π_v`. -/
def evalMor (v : Vnon D) (s : Gv D v →ₜ* (Piv D v).carrier) :
    GalMor (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier :=
  GalMor.mk ⟨CategoryTheory.Equivalence.refl, CategoryTheory.Equivalence.refl,
    s.comp ⟨piToG D v, continuous_piToG D v⟩⟩

/-- **The model `φ^Θ_{v_j} : D_{v_j} → D_{>,v}`** (IUT I, Example 4.4 (ii), (iii)): the full
poly-isomorphism at `v ∈ V^good`; at `v ∈ V^bad`, the composites of arbitrary isomorphisms with
the morphisms induced by the sections in `sec v hv j`. -/
def phiThetaModel (sec : SectionFamily D) (j : JStar D) (v : Vnon D) :
    PolyMor (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier :=
  if hv : v ∈ D.VBad then
    ((PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier).comp
      {m | ∃ s ∈ sec v hv j, evalMor D v s = m}).comp
      (PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier)
  else PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier

lemma phiThetaModel_good (sec : SectionFamily D) (j : JStar D) {v : Vnon D} (hv : v ∉ D.VBad) :
    phiThetaModel D sec j v =
      PolyMor.full (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier := by
  unfold phiThetaModel
  exact dif_neg hv

/-! ### `D-Θ`-bridges -/

/-- **A `D-Θ`-bridge** at the level of objects, at `v ∈ V^non` (IUT I, Definition 4.6 (ii)),
relative to the section family `sec` at `V^bad`. -/
structure DThetaBridge (sec : SectionFamily D) : Type 1 where
  /-- The capsule `†D_J`, `J = F_ℓ^⋇`. -/
  DJ : JStar D → DStrip D
  /-- The `D`-prime-strip `†D_>`. -/
  Dgt : DStrip D
  /-- The poly-morphisms `†φ^Θ_{j,v} : †D_{v_j} → †D_{>,v}`. -/
  phi : ∀ (j : JStar D) (v : Vnon D),
    PolyMor ((DJ j).non.comp v).C (Dgt.non.comp v).C (Piv D v).carrier (Piv D v).carrier
  /-- The defining condition: isomorphisms with the model conjugating `φ^Θ_⋇` to `†φ^Θ_⋇`. -/
  isTheta : ∃ (f : ∀ j v, ((DJ j).non.comp v).C ≌ Dv D v) (g : ∀ v, (Dgt.non.comp v).C ≌ Dv D v),
    ∀ j v, phi j v = (phiThetaModel D sec j v).pull (f j v) (g v)

/-- **The model `D-Θ`-bridge** (IUT I, Example 4.4 (iv); by construction). -/
def DThetaBridge.ofThetaData (sec : SectionFamily D) : DThetaBridge D sec where
  DJ _ := DStrip.ofThetaData D
  Dgt := DStrip.ofThetaData D
  phi j v := phiThetaModel D sec j v
  isTheta := ⟨fun _ _ => CategoryTheory.Equivalence.refl, fun _ => CategoryTheory.Equivalence.refl,
    fun _ _ => (PolyMor.pull_refl _).symm⟩

variable {D}

/-- **At `v ∈ V^good`, every constituent of a `D-Θ`-bridge is the full poly-isomorphism**
(IUT I, Example 4.4 (iii), transported; independent of the isomorphisms of `isTheta` and of
`sec`). -/
theorem DThetaBridge.phi_good {sec : SectionFamily D} (B : DThetaBridge D sec) (j : JStar D)
    {v : Vnon D} (hv : v ∉ D.VBad) :
    B.phi j v = PolyMor.full _ _ (Piv D v).carrier (Piv D v).carrier := by
  obtain ⟨f, g, h⟩ := B.isTheta
  rw [h, phiThetaModel_good D sec j hv, PolyMor.pull_full]

/-! ### Proposition 6.7: the `D-Θ`-bridge of a `D-Θ^±`-bridge -/

namespace DPmBridge

/-- **The representative `t_j ∈ T` of `j ∈ |T| ∖ {0} ≅ F_ℓ^⋇`**: the element with chart value a
chosen lift of `j ∈ |F_ℓ|` to `F_ℓ`. -/
def rep (B : DPmBridge D) (j : JStar D) : B.T.carrier :=
  B.T.chart.symm (Quotient.out j.1)

/-- The isomorphisms with the model chosen from the defining condition. -/
def chosenF (B : DPmBridge D) : ∀ t v, ((B.DT t).non.comp v).C ≌ Dv D v :=
  B.isPm.choose

/-- The isomorphism of `†D_≻` with the model chosen from the defining condition. -/
def chosenG (B : DPmBridge D) : ∀ v, (B.Dsucc.non.comp v).C ≌ Dv D v :=
  B.isPm.choose_spec.choose

/-- **IUT I, Proposition 6.7 (construction)**: the `D-Θ`-bridge `†D_{T^⋇} → †D_>` of a
`D-Θ^±`-bridge, relative to `sec` at `V^bad`. At `V^good` its constituents are the full
poly-isomorphisms (`toTheta_phi_good`); at `V^bad` they depend on the chosen isomorphisms
`chosenF`, `chosenG` and on `sec`. -/
def toTheta (B : DPmBridge D) (sec : SectionFamily D) : DThetaBridge D sec where
  DJ j := B.DT (B.rep j)
  Dgt := B.Dsucc
  phi j v := (phiThetaModel D sec j v).pull (B.chosenF (B.rep j) v) (B.chosenG v)
  isTheta := ⟨fun j v => B.chosenF (B.rep j) v, B.chosenG, fun _ _ => rfl⟩

/-- **Proposition 6.7 at `V^good`**: the constituents of the constructed `D-Θ`-bridge are the full
poly-isomorphisms. -/
theorem toTheta_phi_good (B : DPmBridge D) (sec : SectionFamily D) (j : JStar D) {v : Vnon D}
    (hv : v ∉ D.VBad) :
    (B.toTheta sec).phi j v = PolyMor.full _ _ (Piv D v).carrier (Piv D v).carrier :=
  (B.toTheta sec).phi_good j hv

/-- **Proposition 6.7 at `V^good`, "replacing the `+`-full poly-morphisms by the full
poly-morphisms"**: the constituent `†φ^Θ±_{t_j,v}` of the `D-Θ^±`-bridge is contained in the
constituent `†φ^Θ_{j,v}` of the constructed `D-Θ`-bridge. -/
theorem phi_subset_toTheta_good (B : DPmBridge D) (sec : SectionFamily D) (j : JStar D)
    {v : Vnon D} (hv : v ∉ D.VBad) : B.phi (B.rep j) v ⊆ (B.toTheta sec).phi j v := by
  rw [toTheta_phi_good B sec j hv]
  obtain ⟨f, g, h⟩ := B.isPm
  rw [h]
  exact (PolyMor.pull_mono _ _ (PlusAut.signedPoly_subset_full _ _ 1)).trans
    (PolyMor.pull_full (f (B.rep j) v) (g v)).le

end DPmBridge

end Iut.Multiradial.Theater
