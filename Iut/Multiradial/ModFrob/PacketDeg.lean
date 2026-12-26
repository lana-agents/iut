/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.PacketLogLink

/-!
# Global degrees of `F^⊛_mod` by packet log-volumes (IUT III, Prop 3.9 (iii) at `V^non`; WP-P39)

IUT III, Proposition 3.9 (iii) (`references/iut3.txt` l.6800–6830): "by adding the log-volumes of
(i) [all but finitely many of which are zero!] at the various `v_ℚ ∈ V_ℚ`, one obtains a global
log-volume [...] the global log-volume `μ^log_{A,V_ℚ}(J)` is equal to the degree of the arithmetic
line bundle determined by `J` [...], relative to a suitable normalization."

`ModFrob/HaarModulus.lean` writes the degree of an object `J` of `F^⊛_mod` of the datum (c) with the
Haar log-volumes `logVol_v` of the local fields `K_v` (`deg_eq_logVol_weight`). This file writes it
with WP-A3's packet log-volumes `componentVol` (the packet normalisation of Prop 3.9 (i)) of the
one-label packets `K_v = ⊗_{t ∈ Fin 1} K_v`:

**`deg_eq_componentVol`** (proved, no named hypothesis):

  `deg J = Σ_{v ∈ V^non} weight_v · [K_v : ℚ_{p_v}] · componentVol_v(E_v(J_v))
          + Σ_{v ∈ V^arc} weight_v · log r_v(J)`,

where `E_v : K_v ≅ ⊗_{t ∈ Fin 1} K_v` is `kvPacketEquiv` (WP-A3's factor identification; a
`ℚ_p`-algebra isomorphism) and `weight_v = log N(w) / (e(v|w) · log N(v))` is the weight of the
degree (`ModFrob/Data.lean`). It is `deg_eq_logVol_weight` combined with
`componentVol (E S) = logVol_v(S) / [K_v : ℚ_p]` (`LogShell.componentVol_image_algEquiv`).

**What this depends on.** Only the datum (c) (`MD D P`), the weights and the concrete packets at the
places `v ∈ V^non`. The factors `[K_v : ℚ_p]` come from the packet normalisation (multiplication by
`p` shifts `componentVol` by `−log p`). The text's "normalized weights" of Remark 3.1.1 (ii)–(iv)
over the places `v ∣ v_ℚ` are not formalised; here each `v` carries its own weight. The packets of
a procession (several labels, the procession-normalisation) do not enter.
-/

noncomputable section

namespace Iut.Multiradial.ModFrob

open MeasureTheory NumberField Iut.LocalConstruct Iut.HodgeTheater Iut.Multiradial.LogShell
  Iut.Multiradial.PrimeStrip

variable {D : InitialThetaData.{0}}

/-- The residue characteristic `p_v` of `v ∈ V^non`, as a prime. -/
def primeOf (w : FinitePlace (Fmod D)) : Nat.Primes :=
  ⟨residueChar (D.V.sectFin w), residueChar_prime _⟩

/-- `v` as a place over `p_v`. -/
abbrev vpOf (w : FinitePlace (Fmod D)) : Vp D (primeOf w) := ⟨w, rfl⟩

/-- **`E_v : K_v ≅ ⊗_{t ∈ Fin 1} K_v`**, the one-label packet at `v ∈ V^non`, as
`ℚ_{p_v}`-algebras. -/
def kvPacketEquiv (w : FinitePlace (Fmod D)) :
    letI : Algebra ℚ_[primeOf w] (Kv D w) := padicAlgebra (p := primeOf w) (vpOf w).2
    Kv D w ≃ₐ[ℚ_[primeOf w]] Tensor D.Kt (.finite (primeOf w)) (fun _ : Fin 1 => placeOf w) :=
  letI : Algebra ℚ_[primeOf w] (Kv D w) := padicAlgebra (p := primeOf w) (vpOf w).2
  (Kummer.kvFactorAlgEquiv (vpOf w)).trans
    (oneFactorAlgEquiv (primeOf w) (0 : Fin 1) (fun _ : Fin 1 => placeOf w)).symm

variable [∀ w : FinitePlace (Fmod D), MeasurableSpace (Kfin D w)]
  [∀ w : FinitePlace (Fmod D), BorelSpace (Kfin D w)]

/-- `componentVol_v (E_v(S)) = logVol_v(S) / [K_v : ℚ_{p_v}]`. -/
theorem componentVol_kvPacketEquiv (w : FinitePlace (Fmod D)) (S : Set (Kv D w)) :
    componentVol (.finite (primeOf w)) (fun _ : Fin 1 => placeOf w) (kvPacketEquiv w '' S) =
      letI : Algebra ℚ_[primeOf w] (Kv D w) := padicAlgebra (p := primeOf w) (vpOf w).2
      logVol (Kfin D w) S / Module.finrank ℚ_[primeOf w] (Kv D w) := by
  letI : Algebra ℚ_[primeOf w] (Kv D w) := padicAlgebra (p := primeOf w) (vpOf w).2
  haveI : FiniteDimensional ℚ_[primeOf w] (Kv D w) := finite_padicAlgebra (vpOf w).2
  haveI : ContinuousSMul ℚ_[primeOf w] (Kv D w) :=
    continuousSMul_of_algebraMap ℚ_[primeOf w] _ (continuous_padicEmb (vpOf w).2)
  exact componentVol_image_algEquiv (kvPacketEquiv w) S

/-- **IUT III, Proposition 3.9 (iii) at `V^non` with the packet log-volumes**: for an object `J` of
`F^⊛_mod` of the datum (c),
`deg J = Σ_{v ∈ V^non} weight_v · [K_v : ℚ_{p_v}] · componentVol_v(E_v(J_v))
  + Σ_{v ∈ V^arc} weight_v · log r_v(J)`. -/
theorem deg_eq_componentVol (P : Input D) (J : IdFrob (MD D P)) :
    IdObj.deg (weight D) J =
      (J.logRad.support.preimage Sum.inl Sum.inl_injective.injOn).sum
          (fun w =>
            letI : Algebra ℚ_[primeOf w] (Kv D w) := padicAlgebra (p := primeOf w) (vpOf w).2
            weight D (.inl w) * Module.finrank ℚ_[primeOf w] (Kv D w) *
              componentVol (.finite (primeOf w)) (fun _ : Fin 1 => placeOf w)
                (kvPacketEquiv w '' J.J (.inl w))) +
        ∑ w : InfinitePlace (Fmod D), weight D (.inr w) * Real.log (J.rad (.inr w)) := by
  rw [deg_eq_logVol_weight]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  letI : Algebra ℚ_[primeOf w] (Kv D w) := padicAlgebra (p := primeOf w) (vpOf w).2
  haveI : FiniteDimensional ℚ_[primeOf w] (Kv D w) := finite_padicAlgebra (vpOf w).2
  haveI : Nontrivial (Kv D w) := inferInstance
  have hd : (Module.finrank ℚ_[primeOf w] (Kv D w) : ℝ) ≠ 0 := by
    exact_mod_cast Module.finrank_pos.ne'
  rw [componentVol_kvPacketEquiv, mul_assoc, mul_div_cancel₀ _ hd]

end Iut.Multiradial.ModFrob
