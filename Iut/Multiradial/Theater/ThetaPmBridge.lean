/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Theater.DHT
import Iut.Multiradial.Theater.LocalPmLabel
import Iut.Multiradial.PrimeStrip.VdashRes

/-!
# `D-Θ^±`-bridges and `D-Θ^{±ell}`-Hodge theaters (MR30 Phase I, WP-H2e)

IUT I, Example 6.2 and Definition 6.4 (i), (iii) (`references/iut1.txt` l.9744–9796,
l.9895–10013), at the level of objects and at `v ∈ V^non` (as `DHT`, `Theater/DHT.lean`).

## Contents

* **Signed `+`-full poly-automorphisms of `B(P)⁰`** (generic, `PlusAut.signedPoly`): for a
  topological group `P` with cusp data (`Theater/PlusAut.lean`) and `ε ∈ {±1}`, the set of
  morphisms `B(P)⁰ → B(P)⁰` presented, with the identity equivalences, by a continuous automorphism
  `σ` of `P` acting on the labels by `z ↦ ε z + b`. `posPoly = signedPoly 1` is `Aut_+(B(P)⁰)`
  as a poly-automorphism. Proved: its members are isomorphisms (`signedPoly_subset_full`);
  `signedPoly ε ∘ signedPoly ε' ⊆ signedPoly (ε' ε)` (`signedPoly_comp_subset`; rigidity of `P`);
  `posPoly ∘ signedPoly ε = signedPoly ε = signedPoly ε ∘ posPoly` (`posPoly_comp`, `comp_posPoly`).
* At `Π_v` (`posPolyV D v`, `signedPolyV D v ε`), with the labels and decomposition groups of
  `Theater/LocalPmLabel.lean`.
* **The model `D-Θ^±`-bridge** (Example 6.2 (i)): `phiPmModel D t v = posPolyV D v`, the positive
  `+`-full poly-isomorphism `D_{v_t} → D_{≻,v}` relative to the tautological identifications (so it
  does not depend on `t`, as in the paper). **Example 6.2 (ii)** (`negOne_compat`): the negative
  `+`-full poly-automorphism is compatible with `φ^Θ±` (`ε = -1` on both sides gives the same
  poly-morphism). *Caveat:* that a negative automorphism of `Π_v` exists is **not** proved, so
  `signedPolyV D v (-1)` might be empty; the compatibility then holds trivially.
* **`DPmBridge D`, a `D-Θ^±`-bridge** (Definition 6.4 (i)): an `F_ℓ^±`-group `T`, a capsule `†D_T`,
  a `D`-prime-strip `†D_≻` and poly-morphisms `†φ^Θ±_{t,v}` at `v ∈ V^non`, with the defining
  condition `isPm` (isomorphisms with the model conjugating the model bridge to the given one).
  `DPmBridge.Iso`, `refl`, `trans`, `symm`; `DPmBridge.ofThetaData D`; `DPmBridge.nonempty_iso`.
* **`DPmEllHT D`, a `D-Θ^{±ell}`-Hodge theater** (Definition 6.4 (iii)): a `D-Θ^±`-bridge and a
  `D-Θ^ell`-bridge (with the model `phiEllT` of `Theater/DHT.lean`) on the **same** capsule, with
  one family of isomorphisms with the model conjugating both (`isHT`). `toPmBridge`, `Iso`,
  `ofThetaData`, `nonempty_iso`.

## What is by construction, and the inputs actually used

* `ofThetaData` (both structures) is the model itself; its defining conditions hold with the
  identity equivalences (**by construction**, `PolyMor.pull_refl`).
* `nonempty_iso` (both structures) holds **by construction**: every bridge is a transport of the
  model, so two bridges are isomorphic through the model. This is the analogue of DHT's
  `nonempty_iso`; it is **not** a proof of IUT I, Corollary 6.12 (i) or Proposition 6.6 (which
  concern the *groups* of isomorphisms).
* The model bridge depends on `D` only through `Π_v`, the cuspidal places of `X̲_v` and the map
  `Π_v → π₁(X̲_v)` (`Theater/LocalPmLabel.lean`).

## Deviations

* Only `v ∈ V^non` (as in `DHT`); the archimedean constituents carry no bridge.
* Isomorphisms of bridges are given by *representatives* (one equivalence per constituent),
  compatible with the bridges, as in `DHT.Iso`; IUT I uses capsule-`+`-full poly-isomorphisms
  (the `Aut_+`-orbits of the representatives).
* The defining condition refers to one chart of `T` (the model does not depend on `t`, so this is
  harmless here).
* `Aut_+(D_v)` is the group of `Theater/PlusAut.lean` (automorphisms acting on the labels by
  translations), see the deviations listed there and in `Theater/LocalPmLabel.lean`.
* The model `φ^Θell_v` of `Theater/Capsule.lean` (`phiEll`) uses the full poly-automorphism of
  `D_v` where IUT I, Example 6.3 (i) uses `Aut_+(D_v)`; it is not changed here.
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory NumberField Iut.HodgeTheater PmTorsor PrimeStrip Iut.Anabelian Iut.Frobenioid

/-! ### Signed `+`-full poly-automorphisms (generic) -/

namespace PlusAut

section Poly

variable {P : Type} [Group P] [TopologicalSpace P] {Pl Q : Type*} [AddCommGroup Q]
  (cusp : Pl → Q) (dec : Pl → Subgroup P)

/-- The automorphism of `B(P)⁰` given by a continuous automorphism `σ` of `P`, presented with the
identity equivalences. -/
def autMorC (σ : P ≃ₜ* P) : GalMor (OrbitObj P) (OrbitObj P) P P :=
  GalMor.mk ⟨CategoryTheory.Equivalence.refl, CategoryTheory.Equivalence.refl,
    ContinuousMonoidHom.toContinuousMonoidHom σ⟩

/-- **The `ε`-signed `+`-full poly-automorphism of `B(P)⁰`** (IUT I, Definition 6.1 (iii),
Example 6.2): the automorphisms given by continuous automorphisms of `P` acting on the labels by
`z ↦ ε z + b`. -/
def signedPoly (ε : ℤˣ) : PolyMor (OrbitObj P) (OrbitObj P) P P :=
  {m | ∃ σ : P ≃ₜ* P, IsAff cusp dec ε σ.toMulEquiv ∧ autMorC σ = m}

/-- **The positive `+`-full poly-automorphism** `Aut_+(B(P)⁰)`. -/
abbrev posPoly : PolyMor (OrbitObj P) (OrbitObj P) P P := signedPoly cusp dec 1

lemma isComp_autMorC (σ τ : P ≃ₜ* P) :
    IsComp (autMorC σ) (autMorC τ) (autMorC (σ.trans τ)) := by
  have h := isComp_mk (⟨CategoryTheory.Equivalence.refl, CategoryTheory.Equivalence.refl,
    ContinuousMonoidHom.toContinuousMonoidHom σ⟩ : GalTriple (OrbitObj P) (OrbitObj P) P P)
    ⟨CategoryTheory.Equivalence.refl, CategoryTheory.Equivalence.refl,
      ContinuousMonoidHom.toContinuousMonoidHom τ⟩ ⟨Iso.refl _⟩
  have e : ContinuousMonoidHom.toContinuousMonoidHom (σ.trans τ) =
      (ContinuousMonoidHom.toContinuousMonoidHom τ).comp
        (ContinuousMonoidHom.toContinuousMonoidHom σ) := by
    ext x
    rfl
  unfold autMorC
  rw [e]
  exact h

lemma trans_toMulEquiv (σ τ : P ≃ₜ* P) :
    (σ.trans τ).toMulEquiv = (τ.toMulEquiv : MulAut P) * σ.toMulEquiv := by
  ext x
  rfl

lemma refl_toMulEquiv : (ContinuousMulEquiv.refl P).toMulEquiv = (1 : MulAut P) := by
  ext x
  rfl

/-- The identity of `B(P)⁰` is positive. -/
lemma autMorC_refl_mem : autMorC (ContinuousMulEquiv.refl P) ∈ posPoly cusp dec :=
  ⟨_, by rw [refl_toMulEquiv]; exact isAff_one_one, rfl⟩

/-- **The members of a signed `+`-full poly-automorphism are isomorphisms** (induced by the
equivalence `σ_* : B(P)⁰ ≌ B(P)⁰`). -/
theorem signedPoly_subset_full (ε : ℤˣ) :
    signedPoly cusp dec ε ⊆ PolyMor.full (OrbitObj P) (OrbitObj P) P P := by
  rintro _ ⟨σ, -, rfl⟩
  exact ⟨OrbitObj.equivOfIso σ, _, σ, rfl, fun _ => rfl,
    ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩⟩

variable [IsTopologicalGroup P] [T2Space P]

/-- **Signs multiply under composition** (rigidity of `P`: `HasONSBasis`, `IsONSComplete`). -/
theorem signedPoly_comp_subset (hb : HasONSBasis P) (hc : IsONSComplete P) (ε ε' : ℤˣ) :
    (signedPoly cusp dec ε).comp (signedPoly cusp dec ε') ⊆ signedPoly cusp dec (ε' * ε) := by
  rintro c ⟨a, ⟨σ, hσ, rfl⟩, b, ⟨τ, hτ, rfl⟩, hcomp⟩
  refine ⟨σ.trans τ, ?_, isComp_unique hb hc (isComp_autMorC σ τ) hcomp⟩
  rw [trans_toMulEquiv]
  exact hσ.mul hτ

/-- **`Aut_+ ∘ (ε-signed) = ε-signed`.** -/
theorem posPoly_comp (hb : HasONSBasis P) (hc : IsONSComplete P) (ε : ℤˣ) :
    (posPoly cusp dec).comp (signedPoly cusp dec ε) = signedPoly cusp dec ε := by
  refine subset_antisymm (by simpa using signedPoly_comp_subset cusp dec hb hc 1 ε) ?_
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨_, autMorC_refl_mem cusp dec, _, ⟨σ, hσ, rfl⟩, ?_⟩
  have h := isComp_autMorC (ContinuousMulEquiv.refl P) σ
  rwa [show (ContinuousMulEquiv.refl P).trans σ = σ by ext; rfl] at h

/-- **`(ε-signed) ∘ Aut_+ = ε-signed`.** -/
theorem comp_posPoly (hb : HasONSBasis P) (hc : IsONSComplete P) (ε : ℤˣ) :
    (signedPoly cusp dec ε).comp (posPoly cusp dec) = signedPoly cusp dec ε := by
  refine subset_antisymm (by simpa using signedPoly_comp_subset cusp dec hb hc ε 1) ?_
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨_, ⟨σ, hσ, rfl⟩, _, autMorC_refl_mem cusp dec, ?_⟩
  have h := isComp_autMorC σ (ContinuousMulEquiv.refl P)
  rwa [show σ.trans (ContinuousMulEquiv.refl P) = σ by ext; rfl] at h

end Poly

end PlusAut

/-! ### The signed `+`-full poly-automorphisms of `D_v` -/

variable (D : InitialThetaData.{0})

/-- The prime `ℓ` of initial Θ-data is an odd prime. -/
local instance oddPrimeEllPm : HodgeTheater.OddPrime D.ℓ :=
  ⟨D.prime.ℓ_prime, by have := D.prime.five_le; change 2 < D.prime.ℓ; omega⟩

/-- **The `ε`-signed `+`-full poly-automorphism of `D_v = B(Π_v)⁰`**, `v ∈ V^non`. -/
def signedPolyV (v : Vnon D) (ε : ℤˣ) :
    PolyMor (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier :=
  PlusAut.signedPoly cuspQ (decV D v) ε

/-- **The positive `+`-full poly-automorphism `Aut_+(D_v)`**, `v ∈ V^non`. -/
abbrev posPolyV (v : Vnon D) : PolyMor (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier :=
  signedPolyV D v 1

theorem signedPolyV_comp_subset (v : Vnon D) (ε ε' : ℤˣ) :
    (signedPolyV D v ε).comp (signedPolyV D v ε') ⊆ signedPolyV D v (ε' * ε) :=
  letI := (piv_conjData D v).1
  PlusAut.signedPoly_comp_subset _ _ (piv_conjData D v).2.1 (piv_conjData D v).2.2 ε ε'

theorem posPolyV_comp (v : Vnon D) (ε : ℤˣ) :
    (posPolyV D v).comp (signedPolyV D v ε) = signedPolyV D v ε :=
  letI := (piv_conjData D v).1
  PlusAut.posPoly_comp _ _ (piv_conjData D v).2.1 (piv_conjData D v).2.2 ε

theorem comp_posPolyV (v : Vnon D) (ε : ℤˣ) :
    (signedPolyV D v ε).comp (posPolyV D v) = signedPolyV D v ε :=
  letI := (piv_conjData D v).1
  PlusAut.comp_posPoly _ _ (piv_conjData D v).2.1 (piv_conjData D v).2.2 ε

/-! ### The model `D-Θ^±`-bridge -/

/-- **The model `φ^Θ±_{v_t} : D_{v_t} → D_{≻,v}`** (IUT I, Example 6.2 (i)): the positive
`+`-full poly-isomorphism relative to the tautological identifications. It does not depend on
`t`. -/
def phiPmModel (_t : ZMod D.ℓ) (v : Vnon D) :
    PolyMor (Dv D v) (Dv D v) (Piv D v).carrier (Piv D v).carrier :=
  posPolyV D v

/-- **IUT I, Example 6.2 (ii) at `v ∈ V^non`**: the poly-automorphism `-1_{F_ℓ}` (the negative
`+`-full poly-isomorphisms `D_t → D_{-t}`, `D_≻ → D_≻`) is compatible with `φ^Θ±`. Both composites
are the negative `+`-full poly-automorphism. (That it is nonempty is not proved.) -/
theorem negOne_compat (t : ZMod D.ℓ) (v : Vnon D) :
    (signedPolyV D v (-1)).comp (phiPmModel D (-t) v) =
      (phiPmModel D t v).comp (signedPolyV D v (-1)) := by
  rw [phiPmModel, phiPmModel, comp_posPolyV, posPolyV_comp]

/-- **IUT I, Example 6.2 (iii) at `v ∈ V^non`**: the `α_v`-signed poly-automorphisms of `D_t`
and `D_≻` are compatible with `φ^Θ±`. -/
theorem signed_compat (α : ℤˣ) (t : ZMod D.ℓ) (v : Vnon D) :
    (signedPolyV D v α).comp (phiPmModel D t v) = (phiPmModel D t v).comp (signedPolyV D v α) := by
  rw [phiPmModel, comp_posPolyV, posPolyV_comp]

/-! ### `D-Θ^±`-bridges -/

/-- **A `D-Θ^±`-bridge** at the level of objects, at `v ∈ V^non` (IUT I, Definition 6.4 (i)). -/
structure DPmBridge : Type 1 where
  /-- The index set `T`, an `F_ℓ^±`-group. -/
  T : PmGroup D.ℓ
  /-- The capsule `†D_T`. -/
  DT : T.carrier → DStrip D
  /-- The `D`-prime-strip `†D_≻`. -/
  Dsucc : DStrip D
  /-- The poly-morphisms `†φ^Θ±_{t,v} : †D_{v_t} → †D_{≻,v}`. -/
  phi : ∀ (t : T.carrier) (v : Vnon D),
    PolyMor ((DT t).non.comp v).C (Dsucc.non.comp v).C (Piv D v).carrier (Piv D v).carrier
  /-- The defining condition (IUT I, Definition 6.4 (i)): isomorphisms with the model conjugating
  `φ^Θ±_±` to `†φ^Θ±_±`. -/
  isPm : ∃ (f : ∀ t v, ((DT t).non.comp v).C ≌ Dv D v) (g : ∀ v, (Dsucc.non.comp v).C ≌ Dv D v),
    ∀ t v, phi t v = (phiPmModel D (T.chart t) v).pull (f t v) (g v)

variable {D}

/-- **An isomorphism of `D-Θ^±`-bridges** (IUT I, Definition 6.4 (i), by representatives): an
isomorphism of `F_ℓ^±`-groups, isomorphisms of the capsules along it and of `†D_≻`, compatible
with the bridges. -/
structure DPmBridge.Iso (A B : DPmBridge D) where
  /-- The isomorphism of `F_ℓ^±`-groups `T ≅ T'`. -/
  σ : GrpIso A.T B.T
  /-- The isomorphisms of the capsule. -/
  DT : ∀ t, (A.DT t).Iso (B.DT (σ.1 t))
  /-- `†D_≻ ≅ ‡D_≻`. -/
  Dsucc : A.Dsucc.Iso B.Dsucc
  /-- Compatibility with the bridges. -/
  compat : ∀ t v, A.phi t v = (B.phi (σ.1 t) v).pull ((DT t).1 v) (Dsucc.1 v)

namespace DPmBridge

/-- The identity isomorphism. -/
def Iso.refl (A : DPmBridge D) : A.Iso A where
  σ := GrpIso.refl A.T
  DT t := DStrip.Iso.refl (A.DT t)
  Dsucc := DStrip.Iso.refl A.Dsucc
  compat _ _ := (PolyMor.pull_refl _).symm

/-- The composite isomorphism. -/
def Iso.trans {A B C : DPmBridge D} (f : A.Iso B) (g : B.Iso C) : A.Iso C where
  σ := f.σ.trans g.σ
  DT t := (f.DT t).trans (g.DT (f.σ.1 t))
  Dsucc := f.Dsucc.trans g.Dsucc
  compat t v := (f.compat t v).trans
    ((congrArg (fun P => PolyMor.pull ((f.DT t).1 v) (f.Dsucc.1 v) P) (g.compat (f.σ.1 t) v)).trans
      (PolyMor.pull_pull _ _ _ _ _))

/-- The capsule part of the inverse isomorphism. -/
def Iso.symmDT {A B : DPmBridge D} (f : A.Iso B) (s : B.T.carrier) :
    (B.DT s).Iso (A.DT (f.σ.symm.1 s)) :=
  (DHT.castIso B.DT (f.σ.1.toEquiv.apply_symm_apply s).symm).trans (f.DT (f.σ.symm.1 s)).symm

lemma Iso.compat_symm {A B : DPmBridge D} (f : A.Iso B) (t : A.T.carrier) (s : B.T.carrier)
    (h : f.σ.1 t = s) (v : Vnon D) :
    B.phi s v = (A.phi t v).pull (((DHT.castIso B.DT h.symm).trans (f.DT t).symm).1 v)
      (f.Dsucc.symm.1 v) := by
  subst h
  rw [f.compat t v, PolyMor.pull_pull]
  refine (PolyMor.pull_refl _).symm.trans (PolyMor.pull_congr ?_ ?_ _)
  · exact (Functor.associator _ _ _ ≪≫ Functor.leftUnitor _ ≪≫ ((f.DT t).1 v).counitIso).symm
  · exact ((f.Dsucc.1 v).counitIso).symm

/-- The inverse isomorphism. -/
def Iso.symm {A B : DPmBridge D} (f : A.Iso B) : B.Iso A where
  σ := f.σ.symm
  DT := f.symmDT
  Dsucc := f.Dsucc.symm
  compat s v := f.compat_symm (f.σ.symm.1 s) s (f.σ.1.toEquiv.apply_symm_apply s) v

variable (D)

/-- **The `D-Θ^±`-bridge built from `D`** (IUT I, Example 6.2 (i)): the index group is
`LabCusp^±(D^⊚±)` (`labCuspPmCirc`), the strips are tautological and the bridge is the model.
Its defining condition holds with the identity equivalences (by construction). -/
def ofThetaData : DPmBridge D where
  T := labCuspPmCirc D
  DT _ := DStrip.ofThetaData D
  Dsucc := DStrip.ofThetaData D
  phi t v := phiPmModel D ((labCuspPmCirc D).chart t) v
  isPm := ⟨fun _ _ => CategoryTheory.Equivalence.refl, fun _ => CategoryTheory.Equivalence.refl,
    fun _ _ => (PolyMor.pull_refl _).symm⟩

variable {D}

/-- **Any two `D-Θ^±`-bridges are isomorphic** (through the model; by construction). -/
theorem nonempty_iso (A B : DPmBridge D) : Nonempty (A.Iso B) := by
  obtain ⟨fA, gA, hA⟩ := A.isPm
  obtain ⟨fB, gB, hB⟩ := B.isPm
  refine ⟨⟨DHT.chartIso D A.T B.T,
    fun t => ⟨fun v => (fA t v).trans (fB ((DHT.chartIso D A.T B.T).1 t) v).symm,
      (DStrip.nonempty_iso (A.DT t) (B.DT ((DHT.chartIso D A.T B.T).1 t))).some.2⟩,
    ⟨fun v => (gA v).trans (gB v).symm, (DStrip.nonempty_iso A.Dsucc B.Dsucc).some.2⟩,
    fun t v => ?_⟩⟩
  rw [hA, hB, DHT.chart_chartIso]
  exact (PolyMor.pull_trans_symm_pull _ _ _ _ _).symm

end DPmBridge

/-! ### `D-Θ^{±ell}`-Hodge theaters -/

variable (D)

/-- **A `D-Θ^{±ell}`-Hodge theater** at the level of objects, at `v ∈ V^non` (IUT I, Definition
6.4 (iii)): a `D-Θ^±`-bridge `†D_≻ ← †D_T` and a `D-Θ^ell`-bridge `†D_T → †D^⊚±` on the same
capsule, with one family of isomorphisms with the model conjugating both. -/
structure DPmEllHT : Type 1 where
  /-- The index set `T`, an `F_ℓ^±`-group. -/
  T : PmGroup D.ℓ
  /-- The capsule `†D_T`. -/
  DT : T.carrier → DStrip D
  /-- The `D`-prime-strip `†D_≻`. -/
  Dsucc : DStrip D
  /-- `†D^⊚±`, a category equivalent to `B(X̲_K)⁰`. -/
  DcircPm : DCircPmCat D
  /-- **The `D-Θ^±`-bridge** `†φ^Θ±_±`. -/
  phiPm : ∀ (t : T.carrier) (v : Vnon D),
    PolyMor ((DT t).non.comp v).C (Dsucc.non.comp v).C (Piv D v).carrier (Piv D v).carrier
  /-- **The `D-Θ^ell`-bridge** `†φ^Θell_±`. -/
  phiEll : ∀ (t : T.carrier) (v : Vnon D),
    PolyMor ((DT t).non.comp v).C DcircPm.C (Piv D v).carrier (PiXK D)
  /-- The defining condition (IUT I, Definition 6.4 (iii)): isomorphisms with the model
  conjugating `φ^Θ±_±`, `φ^Θell_±` to `†φ^Θ±_±`, `†φ^Θell_±`. -/
  isHT : ∃ (f : ∀ t v, ((DT t).non.comp v).C ≌ Dv D v) (g : ∀ v, (Dsucc.non.comp v).C ≌ Dv D v)
    (E : DcircPm.C ≌ dCircPmModel D), ∀ t v,
      phiPm t v = (phiPmModel D (T.chart t) v).pull (f t v) (g v) ∧
        phiEll t v = (phiEllT D (T.chart t) v).pull (f t v) E

variable {D}

namespace DPmEllHT

/-- **The underlying `D-Θ^±`-bridge.** -/
def toPmBridge (A : DPmEllHT D) : DPmBridge D where
  T := A.T
  DT := A.DT
  Dsucc := A.Dsucc
  phi := A.phiPm
  isPm := by
    obtain ⟨f, g, _E, h⟩ := A.isHT
    exact ⟨f, g, fun t v => (h t v).1⟩

/-- **An isomorphism of `D-Θ^{±ell}`-Hodge theaters** (IUT I, Definition 6.4 (iii), by
representatives): isomorphisms of the `D-Θ^±`- and `D-Θ^ell`-bridges inducing the same
isomorphisms of the common capsule. -/
structure Iso (A B : DPmEllHT D) where
  /-- The isomorphism of `F_ℓ^±`-groups `T ≅ T'`. -/
  σ : GrpIso A.T B.T
  /-- The isomorphisms of the capsule. -/
  DT : ∀ t, (A.DT t).Iso (B.DT (σ.1 t))
  /-- `†D_≻ ≅ ‡D_≻`. -/
  Dsucc : A.Dsucc.Iso B.Dsucc
  /-- `†D^⊚± ≌ ‡D^⊚±`. -/
  DcircPm : A.DcircPm.C ≌ B.DcircPm.C
  /-- Compatibility with the `D-Θ^±`-bridges. -/
  compat_Pm : ∀ t v, A.phiPm t v = (B.phiPm (σ.1 t) v).pull ((DT t).1 v) (Dsucc.1 v)
  /-- Compatibility with the `D-Θ^ell`-bridges. -/
  compat_Ell : ∀ t v, A.phiEll t v = (B.phiEll (σ.1 t) v).pull ((DT t).1 v) DcircPm

/-- The identity isomorphism. -/
def Iso.refl (A : DPmEllHT D) : A.Iso A where
  σ := GrpIso.refl A.T
  DT t := DStrip.Iso.refl (A.DT t)
  Dsucc := DStrip.Iso.refl A.Dsucc
  DcircPm := CategoryTheory.Equivalence.refl
  compat_Pm _ _ := (PolyMor.pull_refl _).symm
  compat_Ell _ _ := (PolyMor.pull_refl _).symm

/-- The underlying isomorphism of `D-Θ^±`-bridges. -/
def Iso.toPm {A B : DPmEllHT D} (f : A.Iso B) : A.toPmBridge.Iso B.toPmBridge where
  σ := f.σ
  DT := f.DT
  Dsucc := f.Dsucc
  compat := f.compat_Pm

variable (D)

/-- **The `D-Θ^{±ell}`-Hodge theater built from `D`** (IUT I, Examples 6.2, 6.3): index group
`LabCusp^±(D^⊚±)`, tautological strips, `B(X̲_K)⁰`, the model bridges `phiPmModel`, `phiEllT`
(by construction). -/
def ofThetaData : DPmEllHT D where
  T := labCuspPmCirc D
  DT _ := DStrip.ofThetaData D
  Dsucc := DStrip.ofThetaData D
  DcircPm := DCircPmCat.ofThetaData D
  phiPm t v := phiPmModel D ((labCuspPmCirc D).chart t) v
  phiEll t v := phiEllT D ((labCuspPmCirc D).chart t) v
  isHT := ⟨fun _ _ => CategoryTheory.Equivalence.refl, fun _ => CategoryTheory.Equivalence.refl,
    CategoryTheory.Equivalence.refl,
    fun _ _ => ⟨(PolyMor.pull_refl _).symm, (PolyMor.pull_refl _).symm⟩⟩

variable {D}

/-- **Any two `D-Θ^{±ell}`-Hodge theaters are isomorphic** (through the model; by
construction). -/
theorem nonempty_iso (A B : DPmEllHT D) : Nonempty (A.Iso B) := by
  obtain ⟨fA, gA, EA, hA⟩ := A.isHT
  obtain ⟨fB, gB, EB, hB⟩ := B.isHT
  refine ⟨⟨DHT.chartIso D A.T B.T,
    fun t => ⟨fun v => (fA t v).trans (fB ((DHT.chartIso D A.T B.T).1 t) v).symm,
      (DStrip.nonempty_iso (A.DT t) (B.DT ((DHT.chartIso D A.T B.T).1 t))).some.2⟩,
    ⟨fun v => (gA v).trans (gB v).symm, (DStrip.nonempty_iso A.Dsucc B.Dsucc).some.2⟩,
    EA.trans EB.symm, fun t v => ?_, fun t v => ?_⟩⟩
  · rw [(hA t v).1, (hB _ v).1, DHT.chart_chartIso]
    exact (PolyMor.pull_trans_symm_pull _ _ _ _ _).symm
  · rw [(hA t v).2, (hB _ v).2, DHT.chart_chartIso]
    exact (PolyMor.pull_trans_symm_pull _ _ _ _ _).symm

end DPmEllHT

end Iut.Multiradial.Theater
