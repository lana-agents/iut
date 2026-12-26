/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.ModFrob.PacketDeg
import Iut.Multiradial.ModFrob.Rlf

/-!
# Log-volumes on the realified product `∏_j F^{⊛ℝ}_mod,j` (IUT III, Prop 3.9 (iv)(a); WP-P39b)

IUT III, Proposition 3.9 (iv)(a) (`references/iut3.txt` l.6743–6749): "For `n, m ∈ ℤ`, the
log-volumes constructed in (i), (ii), (iii) above determine log-volumes on the various `I^ℚ((−))`
that appear in the construction of the local/global LGP- and lgp-monoids/Frobenioids that appear
in the `F^⊩`-prime-strips `n,mF^⊩_LGP`, `n,mF^⊩_lgp` constructed in Proposition 3.7, (iii), (iv),
relative to the log-link `n,m−1HT ⟶ n,mHT`." (The text writes the slash form of "LGP- and lgp-".)

Proposition 3.7 (v) (l.6375–6420): the global realified Frobenioids `C^⊩_LGP`, `C^⊩_lgp` come with
embeddings `C^⊩_LGP ↪ ∏_{j ∈ F^⋇_l} (F^{⊛ℝ}_MOD)_j`, `C^⊩_lgp ↪ ∏_{j ∈ F^⋇_l} (F^{⊛ℝ}_mod)_j`,
compatible with isomorphisms between the two sides, and "an algorithm for constructing [...] objects
of the [global!] categories `C^⊩_lgp`, `C^⊩_LGP` from the local fractional ideals". Proposition 3.9
(i) (last sentence) normalises log-volumes on products over the capsules of a procession "by taking
the average, over the various capsules under consideration" (procession-normalisation).

## What is formalised

The categories `C^⊩_LGP`, `C^⊩_lgp` themselves are **not constructed**: they are the images of the
global realified Frobenioid `C^⊩_gau` of IUT II Cor 4.10 (ii) under the isomorphisms of IUT II
Cor 4.8 (iii), and `C^⊩_gau` (Gaussian monoids, theta values) is not available. What is formalised
is the **ambient product** of Prop 3.7 (v) for the datum (c) of WP-MOD and the log-volume on it:

* `LgpAmb D P = ∏_{j} F^{⊛ℝ}_mod(∘HT)_j` (`j ∈ Fin l^⋇`, WP-MOD's `FrobRlf D P j`), with the product
  category structure. In WP-MOD's model the realified Frobenioids of `F^⊛_mod` and `F^⊛_MOD` are the
  same category `RlfFrob (MD D P)` **by definition**, so the right-hand vertical arrow of
  Prop 3.7 (v) is the same category, with the comparison functor naturally isomorphic to the
  identity (`rlfCompat`), and the LGP and lgp ambient products coincide.
* `lgpVol X = (1 / l^⋇) Σ_j deg(X_j)`: the procession-normalised global log-volume (average over the
  capsules `j` of the global degrees, Prop 3.9 (i), (iii)). **Definition.**
* **`lgpVol_ofIdeals`** (proved; the content is Prop 3.9 (iii), i.e. WP-P39's
  `deg_eq_logVol_weight`): for the object built from local fractional ideals `J_j` (one object of
  `F^⊛_mod` per capsule, realified by `rlfId`),
  `lgpVol = (1 / l^⋇) Σ_j (Σ_{v ∈ V^non} weight_v · logVol_v(J_{j,v}) + Σ_{v ∈ V^arc} weight_v ·
  log r_v(J_j))`. So the local log-volumes `logVol_v` (normalised by `O_{K_v}`) determine the
  log-volume of these objects of the realified product.
* `lgpVol_ofIdeals_packet` (proved): the same with WP-A3's packet log-volumes of the one-label
  packets at `V^non` (`deg_eq_componentVol`).
* **`lgpVol_eq_of_iso`** (proved): isomorphic objects of the realified product have the same
  `lgpVol` (a morphism of Frobenius degree `n` satisfies `n · deg X ≤ deg Y`, WP-MOD's
  `deg_le_of_rlfHom`, from the product formula; for an isomorphism both Frobenius degrees are `1`).
  So `lgpVol` is an invariant of the objects of the category, not of a presentation.

**What these depend on.** `MD D P` is the datum (c) of the raw output; it does not depend on the
input `P` (WP-MOD's `MD_eq`, **by construction**), and the log-link does not enter at all: the
statements are the same at every vertex `(n, m)`, so "relative to the log-link" has no content here
and nothing distinguishes vertices. **Deviation:** the local fractional ideals are WP-MOD's ideals
`J_v ⊆ K_v` (Ex 3.6 (ii) on the completions), not subsets of `I^ℚ(^{A,α}F_v)` as in Prop 3.7 (ii);
for packets with several labels only the product regions of `Kummer/PacketLogLinkMulti.lean` carry
log-volumes.
-/

noncomputable section

namespace Iut.Multiradial.ModFrob

open CategoryTheory MeasureTheory NumberField Iut.LocalConstruct Iut.HodgeTheater
  Iut.Multiradial.LogShell Iut.Multiradial.PrimeStrip

variable {D : InitialThetaData.{0}}

/-! ### Isomorphic objects of `F^{⊛ℝ}` have the same degree -/

section Generic

variable {ι : Type} {K : ι → Type} [∀ i, NormedField (K i)] {M : Subgroup (almostUnits K)}

/-- Both Frobenius degrees of an isomorphism of `RlfFrob M` are `1`. -/
lemma RlfFrob.iso_hom_deg {X Y : RlfFrob M} (e : X ≅ Y) : e.hom.deg = 1 := by
  have h := congrArg RlfHom.deg e.hom_inv_id
  rw [RlfFrob.comp_deg, RlfFrob.id_deg] at h
  apply PNat.coe_injective
  have h' := congrArg PNat.val h
  simp only [PNat.mul_coe, PNat.val_ofNat] at h'
  exact Nat.eq_one_of_mul_eq_one_left h'

/-- **Isomorphic objects of `F^{⊛ℝ}` have the same degree** (product formula, nonnegative
weights). -/
theorem RlfObj.deg_eq_of_iso (w : ι → ℝ) (hP : ProductFormula M w) (hw : ∀ i, 0 ≤ w i)
    {X Y : RlfFrob M} (e : X ≅ Y) : RlfObj.deg w X = RlfObj.deg w Y := by
  have h1 := RlfObj.mul_deg_le M w hP hw e.hom
  have h2 := RlfObj.mul_deg_le M w hP hw e.inv
  rw [RlfFrob.iso_hom_deg e, PNat.one_coe, Nat.cast_one, one_mul] at h1
  rw [show e.inv.deg = 1 from RlfFrob.iso_hom_deg e.symm, PNat.one_coe, Nat.cast_one,
    one_mul] at h2
  exact le_antisymm h1 h2

end Generic

/-! ### The realified product and its procession-normalised log-volume -/

variable (D) in
/-- **The realified product `∏_{j ∈ F^⋇_l} F^{⊛ℝ}_mod(∘HT)_j`** of IUT III Prop 3.7 (v) for the
datum (c), with the product category structure (the ambient category of `C^⊩_LGP`, `C^⊩_lgp`;
those subcategories are not constructed). -/
abbrev LgpAmb (P : Input D) : Type := ∀ j : Fin (lstar D), FrobRlf D P j

/-- **The procession-normalised log-volume** `(1 / l^⋇) Σ_j deg(X_j)` on the realified product
(Prop 3.9 (i), last sentence, and (iii)). Definition. -/
def lgpVol {P : Input D} (X : LgpAmb D P) : ℝ :=
  (∑ j, RlfObj.deg (weight D) (X j)) / lstar D

/-- **The object of the realified product built from local fractional ideals** (one object
`J_j` of `F^⊛_mod` per capsule `j`, realified by `rlfId`; Prop 3.7 (v)). -/
def ofIdeals {P : Input D} (J : Fin (lstar D) → IdFrob (MD D P)) : LgpAmb D P :=
  fun j => (rlfId (MD D P)).obj (J j)

/-- **`lgpVol` is an invariant of the objects**: isomorphic objects of the realified product have
the same procession-normalised log-volume. -/
theorem lgpVol_eq_of_iso {P : Input D} {X Y : LgpAmb D P} (e : X ≅ Y) : lgpVol X = lgpVol Y := by
  unfold lgpVol
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact RlfObj.deg_eq_of_iso (weight D) (productFormula_MD P) weight_nonneg
    (Pi.isoApp e j)

variable [∀ w : FinitePlace (Fmod D), MeasurableSpace (Kfin D w)]
  [∀ w : FinitePlace (Fmod D), BorelSpace (Kfin D w)]

/-- **IUT III, Proposition 3.9 (iv)(a) for the realified product of Prop 3.7 (v), objects from
local fractional ideals, at the level of the Haar log-volumes of the `K_v`**: the
procession-normalised log-volume of the object built from `J_j` is the average over `j` of
`Σ_{v ∈ V^non} weight_v · logVol_v(J_{j,v}) + Σ_{v ∈ V^arc} weight_v · log r_v(J_j)`
(from `deg_eq_logVol_weight`, Prop 3.9 (iii)). -/
theorem lgpVol_ofIdeals (P : Input D) (J : Fin (lstar D) → IdFrob (MD D P)) :
    lgpVol (ofIdeals J) =
      (∑ j, ((((J j).logRad.support.preimage Sum.inl Sum.inl_injective.injOn).sum
          fun w => weight D (.inl w) * logVol (Kfin D w) ((J j).J (.inl w))) +
        ∑ w : InfinitePlace (Fmod D), weight D (.inr w) * Real.log ((J j).rad (.inr w)))) /
        lstar D := by
  unfold lgpVol ofIdeals
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deg_rlfId, deg_eq_logVol_weight]

/-- **The same with WP-A3's packet log-volumes of the one-label packets at `V^non`**
(`deg_eq_componentVol`): `logVol_v = [K_v : ℚ_{p_v}] · componentVol_v ∘ E_v`. -/
theorem lgpVol_ofIdeals_packet (P : Input D) (J : Fin (lstar D) → IdFrob (MD D P)) :
    lgpVol (ofIdeals J) =
      (∑ j, ((((J j).logRad.support.preimage Sum.inl Sum.inl_injective.injOn).sum
          fun w =>
            letI : Algebra ℚ_[primeOf w] (Kv D w) := padicAlgebra (p := primeOf w) (vpOf w).2
            weight D (.inl w) * Module.finrank ℚ_[primeOf w] (Kv D w) *
              componentVol (.finite (primeOf w)) (fun _ : Fin 1 => placeOf w)
                (kvPacketEquiv w '' (J j).J (.inl w))) +
        ∑ w : InfinitePlace (Fmod D), weight D (.inr w) * Real.log ((J j).rad (.inr w)))) /
        lstar D := by
  unfold lgpVol ofIdeals
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deg_rlfId, deg_eq_componentVol]

end Iut.Multiradial.ModFrob
