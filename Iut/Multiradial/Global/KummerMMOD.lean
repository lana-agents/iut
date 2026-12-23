/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Global.KummerMod

/-!
# `M^⊛_MOD(†D^⊚)` at all places of `V`, from the étale-like `M^⊛_mod` (MR30 WP-C2)

IUT III, Proposition 3.7 (i): `M^⊛_MOD` is the image of the number field `M^⊛_mod` in the product
of the local fields `K_v`, `v ∈ V` (the section `V_mod ≅ V`). WP-C (`Global/NumberField.lean`)
formed the image at `V^non` from the invariant model `Mmod`. This file uses the étale-like
`MmodKum A` (Kummer classes in `H¹(π₁(†D^⊛), Ẑ(1))`, `Global/KummerMod.lean`) and adds the
archimedean components:

* `embArc D w x ∈ K_v = Karc D w` (the completion of `K` at the place `v ∈ V^arc` of the section
  over the infinite place `w` of `F_mod`), `norm_embArc`: `‖x‖_v = |x|_w`;
* `locMod D x = ((x_v)_{v ∈ V^non}, (x_v)_{v ∈ V^arc})`;
* **`MMODk A`**: the image of `MmodKum A` in `∏_{v ∈ V^non} K_v × ∏_{v ∈ V^arc} K_v`;
  **`locMod_map`**: the local components of a Kummer class are unchanged by the transport along
  every isomorphism of `D^⊚`s (from the transport invariance `kumFmod_map`, which holds by
  construction of the transport; not a proof of coricity),
  hence **`MMODk_map`**: `MMODk A = MMODk B` for every
  isomorphism `A ⟶ B`, proved through the transport, and `MMODk_eq` (`= ` the image of `F_mod^×`,
  unconditional, `kumFmod_surjective`);
* **`nonInterference`** (IUT III, Proposition 3.10 (ii), with the archimedean components in
  `K_v`, `v ∈ V^arc`): a Kummer class whose local components are all integral comes from a root of
  unity, and conversely.

The embedding of `M^⊛_MOD` into `∏_v I^ℚ(P_v)` (through the log-shells of a procession) is part of
WP-A3 / WP-RAW, not of this file.
-/

noncomputable section

open CategoryTheory NumberField Iut.HodgeTheater Iut.Multiradial.Theater Iut.LogLink

namespace Iut.Multiradial.Global

variable (D : InitialThetaData.{0})

/-- **The image of `x ∈ F_mod` in `K_v`, `v ∈ V^arc`** (the place of the section over the
infinite place `w` of `F_mod`). -/
def embArc (w : InfinitePlace (Fmod D)) (x : Fmod D) : Karc D w :=
  ((algebraMap (Fmod D) D.Kt x : D.Kt) : (D.V.sectInf w).Completion)

/-- `‖x‖_v = |x|_w` for `v ∈ V^arc` over `w`. -/
theorem norm_embArc (w : InfinitePlace (Fmod D)) (x : Fmod D) : ‖embArc D w x‖ = w x := by
  rw [embArc, ← sectInf_apply D w x]
  exact InfinitePlace.Completion.norm_coe (D.V.sectInf w) _

/-- **The local components of `x ∈ F_mod` at all places of `V`.** -/
def locMod (x : Fmod D) :
    (∀ w : FinitePlace (Fmod D), Kfin D w) × (∀ w : InfinitePlace (Fmod D), Karc D w) :=
  (diagFin D x, fun w => embArc D w x)

variable {D}

/-- **The local components of a Kummer class are unchanged by the transport** along every
isomorphism of `D^⊚`s, by construction of the transport (cf. IUT III, Proposition 3.10 (i),
Theorem 3.11 (iii)(d); not a proof of coricity). -/
theorem locMod_map {A B : DCircCat D} (a : A ⟶ B) (s : MmodKum D A) :
    locMod D (kumFmod B ⟨HShell.map (X := A.C) (Y := B.C) a (s : MmodEt D A),
      MmodKum_map a s.2⟩ : Fmod D) =
      locMod D (kumFmod A s : Fmod D) := by
  rw [kumFmod_map]

/-- **`M^⊛_MOD(†D^⊚)` at all places of `V`** (IUT III, Proposition 3.7 (i)): the image of the
étale-like `M^⊛_mod(†D^⊚)` in `∏_{v ∈ V^non} K_v × ∏_{v ∈ V^arc} K_v`. -/
def MMODk (A : DCircCat D) :
    Set ((∀ w : FinitePlace (Fmod D), Kfin D w) × (∀ w : InfinitePlace (Fmod D), Karc D w)) :=
  Set.range fun s : MmodKum D A => locMod D (kumFmod A s : Fmod D)

/-- **`M^⊛_MOD(†D^⊚)` is transported to `M^⊛_MOD(†D'^⊚)` along every isomorphism `A ⟶ B`**,
with the same local components (`locMod_map`). -/
theorem MMODk_map {A B : DCircCat D} (a : A ⟶ B) : MMODk A = MMODk B := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨⟨HShell.map (X := A.C) (Y := B.C) a (s : MmodEt D A), MmodKum_map a s.2⟩,
      locMod_map a s⟩
  · rintro ⟨t, rfl⟩
    refine ⟨⟨HShell.map (X := B.C) (Y := A.C) (inv a) (t : MmodEt D B), MmodKum_map (inv a) t.2⟩,
      ?_⟩
    have heq : (⟨HShell.map (X := A.C) (Y := B.C) a
        (HShell.map (X := B.C) (Y := A.C) (inv a) (t : MmodEt D B)),
        MmodKum_map a (MmodKum_map (inv a) t.2)⟩ : MmodKum D B) = t := by
      apply Subtype.ext
      change HShell.map (X := A.C) (Y := B.C) a
        (HShell.map (X := B.C) (Y := A.C) (inv a) (t : MmodEt D B)) = (t : MmodEt D B)
      rw [← HShell.map_trans_apply]
      change HShell.map (X := B.C) (Y := B.C) (inv a ≫ a) (t : MmodEt D B) = (t : MmodEt D B)
      rw [IsIso.inv_hom_id]
      exact HShell.map_refl_apply _
    change locMod D (kumFmod A ⟨HShell.map (X := B.C) (Y := A.C) (inv a) (t : MmodEt D B),
      MmodKum_map (inv a) t.2⟩ : Fmod D) = _
    rw [← locMod_map a]
    exact congrArg (fun u => locMod D (kumFmod B u : Fmod D)) heq

/-- `M^⊛_MOD(†D^⊚)` is the image of `F_mod^×` (unconditional: `kumFmod_surjective`). -/
theorem MMODk_eq (A : DCircCat D) :
    MMODk A = Set.range fun x : (Fmod D)ˣ => locMod D (x : Fmod D) := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨s, rfl⟩ := kumFmod_surjective A x
    exact ⟨s, rfl⟩

/-- **IUT III, Proposition 3.10 (ii) for the étale-like `M^⊛_mod(†D^⊚)`** (non-interference with
the local integers, at all places of `V`): a Kummer class whose local components are integral in
every `K_v`, `v ∈ V`, is the class of a root of unity, and conversely. -/
theorem nonInterference (A : DCircCat D) (s : MmodKum D A) :
    ((∀ w : FinitePlace (Fmod D), ‖(locMod D (kumFmod A s : Fmod D)).1 w‖ ≤ 1) ∧
      ∀ w : InfinitePlace (Fmod D), ‖(locMod D (kumFmod A s : Fmod D)).2 w‖ ≤ 1) ↔
      ∃ n : ℕ, 0 < n ∧ (kumFmod A s : Fmod D) ^ n = 1 := by
  have h := nonInterference_sect D (kumFmod A s).ne_zero
  simp only [sectInf_apply] at h
  simp only [locMod, norm_embArc]
  exact h

end Iut.Multiradial.Global
