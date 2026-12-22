/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Global.Mod
import Iut.LogLink.Global
import Iut.Frobenioid.GlobalTorsor

/-!
# `M^⊛_MOD(†D^⊚)`, Proposition 3.7 (i) and Proposition 3.10 (ii) (MR30 WP-C)

IUT III, Proposition 3.7 (i): `(†M^⊛_MOD)_α` is the image of the number field `(†M^⊛_mod)_α` in the
product of the local fields (`𝔩𝔬𝔤(^A𝓕_{V_ℚ})`, i.e. `∏_v K_v` as an additive object), and
`(†F^⊛_MOD)_α` is the Frobenioid of Example 3.6 (i) built from it, with
`(†F^⊛_mod)_α ⥲ (†F^⊛_MOD)_α` inducing the tautological isomorphism on the rational function
monoids. Proposition 3.10 (ii) (non-interference with local integers):
`(†M^⊛_MOD)_α ∩ ∏_v Ψ_{log(F_v)} = (†M^{⊛μ}_MOD)_α`, the roots of unity.

This file, for a `D^⊚` `A` (`Theater.DCircCat D`):

* `Mmod.toFmod A : Mmod D A → F_mod^×` (the canonical map `Mmod.proj` followed by
  `M^⊛_mod ≅ F_mod^×` at the model), **`Mmod.toFmod_map`** (compatible with every isomorphism of
  `D^⊚`s, by construction: see `Mmod.proj_map`) and `Mmod.toFmod_surjective`;
* **`MMOD A`**: the image of `Mmod D A` in `∏_{w ∈ V^non} K_{v(w)}` under the embeddings
  `F_mod ⊆ K_v` of the section `V_mod ≅ V` (`LogLink.embFin`); **`MMOD_eq`**: it is the image of
  `F_mod^×`, for every `A`, so `MMOD_eq_MMOD`: it does not depend on `A`. This holds **by
  construction** (model invariant set, trivial `N`-action); it is **not** a proof of the vertical
  coricity of `M^⊛_MOD` (IUT III, Proposition 3.10 (i)) for the reconstructed `F_mod`;
* **`Mmod.nonInterference`** (Proposition 3.10 (ii), transported from
  `LogLink.nonInterference_sect`):
  an element of `M^⊛_mod(†D^⊚)` whose images in all `K_v`, `v ∈ V`, are integral is a root of
  unity, and conversely;
* **`prop37i`** (a composition of the existing `starModEquivC` and `TorsorFrob.equivModel`, at the
  model base): `F^⊛_mod ≌ F^⊛_MOD` over IUT's base `†D^⊛ = B(π₁(C_{F_mod}))⁰` (`F^⊛_mod` as in
  `HodgeTheater/DStar.lean`, `F^⊛_MOD` the torsor category `TorsorFrob` of Example 3.6 (i)), and
  `prop37i_functor`: restricted along `C(F_mod) ≌ F^⊛_mod` it is `TorsorFrob.ofModel`, which induces
  the identity on `F_mod^×` (`TorsorFrob.ofModel_map_one`).

The archimedean places enter `nonInterference` through the absolute values `D.V.sectInf w` of the
section; the archimedean components of `M^⊛_MOD` are not formed. The global realified Frobenioid
`F^⊩_mod` over `†D^⊛` and `Prime(C^⊩) ≅ V` are `HodgeTheater.FRlfGlobal.ofGlobalFrobenioid`,
`FRlfGlobal.prime` (`HodgeTheater/FStarRlf.lean`, `FRlfGlobal.lean`); they are not yet read on an
abstract `D^⊚`.
-/

noncomputable section

namespace Iut.Multiradial.Global

open CategoryTheory NumberField Iut.Frobenioid Iut.HodgeTheater Iut.Multiradial.Theater
  Iut.LogLink

variable {D : InitialThetaData.{0}}

namespace Mmod

/-- **The element of `F_mod^×` underlying an element of `M^⊛_mod(†D^⊚)`.** -/
def toFmod (A : DCircCat D) (s : Mmod D A) : (Fmod D)ˣ :=
  (mmodModelEquiv D).symm (proj A s)

/-- `toFmod` is compatible with every isomorphism of `D^⊚`s, **by construction** (see
`Mmod.proj_map`); not a proof of the coricity of IUT I, Example 5.1 (v). -/
theorem toFmod_map {A B : DCircCat D} (a : A ⟶ B) (s : Mmod D A) :
    toFmod B ((MmodFunctor D).map a s) = toFmod A s := by
  unfold toFmod
  rw [proj_map]

theorem toFmod_surjective (A : DCircCat D) : Function.Surjective (toFmod A) :=
  (mmodModelEquiv D).symm.surjective.comp
    (HShell.proj_surjective (invUnits.trivialAction (piCmodPr D) (normCK D)) A.equiv_model)

/-- **Proposition 3.10 (ii) for `M^⊛_mod(†D^⊚)`** (non-interference with local integers): an
element whose images in all local fields `K_v`, `v ∈ V`, are integral is a root of unity, and
conversely. -/
theorem nonInterference (A : DCircCat D) (s : Mmod D A) :
    ((∀ w : FinitePlace (Fmod D), ‖embFin D w (toFmod A s : Fmod D)‖ ≤ 1) ∧
      ∀ w : InfinitePlace (Fmod D),
        D.V.sectInf w (algebraMap (Fmod D) D.Kt (toFmod A s : Fmod D)) ≤ 1) ↔
      ∃ n : ℕ, 0 < n ∧ (toFmod A s : Fmod D) ^ n = 1 :=
  nonInterference_sect D (toFmod A s).ne_zero

end Mmod

variable (D) in
/-- The embeddings `F_mod ⊆ K_v`, `v ∈ V^non` (places of the section `V_mod ≅ V`). -/
def diagFin (x : Fmod D) : ∀ w : FinitePlace (Fmod D), Kfin D w :=
  fun w => embFin D w x

/-- **`M^⊛_MOD(†D^⊚)` at `V^non`** (IUT III, Proposition 3.7 (i)): the image of `M^⊛_mod(†D^⊚)`
in `∏_{v ∈ V^non} K_v`. -/
def MMOD (A : DCircCat D) : Set (∀ w : FinitePlace (Fmod D), Kfin D w) :=
  Set.range fun s : Mmod D A => diagFin D (Mmod.toFmod A s : Fmod D)

/-- **`M^⊛_MOD(†D^⊚)` is the image of `F_mod^×`** (for every `D^⊚`; by construction). -/
theorem MMOD_eq (A : DCircCat D) :
    MMOD A = Set.range fun x : (Fmod D)ˣ => diagFin D (x : Fmod D) := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨s, rfl⟩ := Mmod.toFmod_surjective A x
    exact ⟨s, rfl⟩

/-- **`M^⊛_MOD(†D^⊚)` does not depend on the `D^⊚`, by construction** (it is the image of the
model's `F_mod^×` for every `A`). This is **not** a proof of the vertical coricity of IUT III,
Proposition 3.10 (i) / Theorem 3.11 (iii)(d) for the reconstructed `F_mod`. -/
theorem MMOD_eq_MMOD (A B : DCircCat D) : MMOD A = MMOD B := by
  rw [MMOD_eq, MMOD_eq]

variable (D) in
/-- **IUT III, Proposition 3.7 (i)** (with Example 3.6 (i)): `F^⊛_mod ≌ F^⊛_MOD`, with `F^⊛_mod`
over IUT's base `†D^⊛ = B(π₁(C_{F_mod}))⁰` and `F^⊛_MOD` the category of `F_mod^×`-torsors with
local trivialisations (`TorsorFrob`). This is a composition of the existing `starModEquivC`
(`HodgeTheater/DStar.lean`) and `TorsorFrob.equivModel` (`Frobenioid/GlobalTorsor.lean`) at the
model base `†D^⊛ = B(π₁(C_{F_mod}))⁰`; it is not stated over an abstract `†D^⊛`. -/
def prop37i : globalFrobenioidStarMod D ≌ TorsorFrob (Fmod D) :=
  (starModEquivC D).symm.trans (TorsorFrob.equivModel _)

variable (D) in
/-- `prop37i` restricted along `C(F_mod) ≌ F^⊛_mod` is `TorsorFrob.ofModel`, which induces the
identity on the rational functions `F_mod^×` (`TorsorFrob.ofModel_map_one`). -/
def prop37i_functor :
    (starModEquivC D).functor ⋙ (prop37i D).functor ≅ TorsorFrob.ofModel (Fmod D) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (starModEquivC D).unitIso.symm _ ≪≫ Functor.leftUnitor _

end Iut.Multiradial.Global
