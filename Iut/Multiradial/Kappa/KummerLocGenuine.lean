/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.KummerLoc
import Iut.Multiradial.Kappa.Localize

/-!
# Kummer classes of κ-coric functions are compatible with localization at `v` (WP-KAPPA2)

The generic `Kappa/KummerLoc.lean` at the genuine initial Θ-data `D` and a finite place `v` of
`F_mod`: `K = F̄(x)`, `Ω = \bar{L}_C = LbarC D`, `K' = \bar{(F_mod)_v}(x)`, `Ω'` an algebraic
closure of `K'`; `K → K'` is the base change along an `F_mod`-embedding `ι : F̄ ↪ \bar{(F_mod)_v}`
(`LocEmb D v`, `Kappa/Localize.lean`; the indeterminacy of the localization poly-morphism), and
`Φ : Ω → Ω'` any `K`-embedding (they exist, `nonempty_locPhi`).

## Results (**proved**, no named hypothesis)

* `kummer_loc`: for every `ι`, every `Φ` and every `n ≥ 1`, the Kummer map
  `κ_n : F̄(x)^× → H¹(Gal(Ω/F̄(x)), μ_n)` followed by `res^* ∘ Φ_*` equals the Kummer map of
  `\bar{(F_mod)_v}(x)` after base change. Together with `Genuine.mapKappa_mem` (the base change maps
  `M^κ` into `M^κ_v`) this is the field-theoretic form of the compatibility of the localization with
  the Kummer isomorphisms of IUT II, Cor. 4.8 (iii) for the κ-coric functions.

**Inputs.** `D` enters only through `F̄`, `F_mod`, `v` and the chosen `ι`, `Φ`; the Kummer maps
are those of the fields (not reconstructed from `π₁(†D^⊚)`). The Galois groups are those of
`Ω / F̄(x)` and `Ω' / \bar{(F_mod)_v}(x)`, i.e. the geometric parts; the arithmetic part of
`π₁^{κ-sol}` (through `Gal(F̄/F_mod)`) is not involved.
-/

noncomputable section

namespace Iut.Multiradial.Kappa.Genuine

open KummerTheory KummerLoc

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace (Fmod D))

/-- `K' = \bar{(F_mod)_v}(x)`. -/
abbrev KV : Type := RatFunc (FmodVbar D v)

/-- `Ω'`: an algebraic closure of `\bar{(F_mod)_v}(x)`. -/
abbrev OmV : Type := AlgebraicClosure (KV D v)

variable {D v}

/-- **The base change `F̄(x) → \bar{(F_mod)_v}(x)` along `ι`**, as an algebra structure. -/
@[reducible] def locAlg (ι : LocEmb D v) : Algebra (RatFunc D.Fbar) (KV D v) :=
  (RatFunc.mapRingHom (Polynomial.mapRingHom ι.1) (le_comap_mapRingHom' ι.1)).toAlgebra

/-- **The `F̄(x)`-embeddings `Φ : \bar{L}_C → Ω'`** (over `ι`). -/
def LocPhi (ι : LocEmb D v) : Type :=
  letI := locAlg ι
  LbarC D →ₐ[RatFunc D.Fbar] OmV D v

/-- The underlying ring homomorphism of `Φ`. -/
def LocPhi.toRingHom {ι : LocEmb D v} (Φ : LocPhi ι) : LbarC D →+* OmV D v :=
  letI := locAlg ι
  AlgHom.toRingHom (Φ : LbarC D →ₐ[RatFunc D.Fbar] OmV D v)

lemma LocPhi.commutes {ι : LocEmb D v} (Φ : LocPhi ι) (x : RatFunc D.Fbar) :
    letI := locAlg ι
    algebraMap (RatFunc D.Fbar) (OmV D v) x =
      Φ.toRingHom (algebraMap (RatFunc D.Fbar) (LbarC D) x) :=
  letI := locAlg ι
  (AlgHom.commutes (Φ : LbarC D →ₐ[RatFunc D.Fbar] OmV D v) x).symm

/-- **Such `Φ` exist** (`IsAlgClosed.lift`). Proved. -/
theorem nonempty_locPhi (ι : LocEmb D v) : Nonempty (LocPhi ι) := by
  letI := locAlg ι
  exact ⟨IsAlgClosed.lift⟩

/-- **The Kummer maps of `F̄(x)` and `\bar{(F_mod)_v}(x)` commute with localization** (for every
`ι`, every `Φ`, every `n ≥ 1`; `a ∈ F̄(x)^×`, e.g. a κ-coric function). Proved (generic
`kummer_res`). -/
theorem kummer_loc (ι : LocEmb D v) (Φ : LocPhi ι) (n : ℕ) [NeZero n]
    (a : (RatFunc D.Fbar)ˣ) :
    letI := locAlg ι
    letI : Algebra (LbarC D) (OmV D v) := Φ.toRingHom.toAlgebra
    haveI : IsScalarTower (RatFunc D.Fbar) (LbarC D) (OmV D v) :=
      IsScalarTower.of_algebraMap_eq fun x => Φ.commutes x
    h1Res (K := RatFunc D.Fbar) (K' := KV D v) (Ω := LbarC D) (Ω' := OmV D v) n
        (kummer n (RatFunc D.Fbar) (LbarC D) a) =
      kummer n (KV D v) (OmV D v) (Units.map (algebraMap (RatFunc D.Fbar) (KV D v) :
        RatFunc D.Fbar →* KV D v) a) := by
  letI := locAlg ι
  letI : Algebra (LbarC D) (OmV D v) := Φ.toRingHom.toAlgebra
  haveI : IsScalarTower (RatFunc D.Fbar) (LbarC D) (OmV D v) :=
    IsScalarTower.of_algebraMap_eq fun x => Φ.commutes x
  haveI : Normal (RatFunc D.Fbar) (LbarC D) := IsAlgClosure.normal _ _
  haveI : NeZero (n : RatFunc D.Fbar) := ⟨by exact_mod_cast NeZero.ne n⟩
  haveI : NeZero (n : KV D v) := ⟨by exact_mod_cast NeZero.ne n⟩
  exact kummer_res n a

end Iut.Multiradial.Kappa.Genuine
