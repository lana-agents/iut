/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.ThetaCommTempV
import Iut.Multiradial.MonoTheta.ThetaEvalAdapted
import Iut.Util.SkipPremiseIndex

/-!
# `PivTempDense` from `TempDenseV` (MR30 Phase I, WP-VLINE (B))

Two density statements were introduced for tfg's tempered group `Π_v = Π^tp_X̲_v`:

* `TempDenseV D v` (WP-TCT, `MonoTheta/ThetaCommTempV.lean`): at the base point `Vv D v`, the
  image of the **geometric** tempered group `Δ^tp_X̲ = Ker(Π^tp ↠ G_{K_v})` in the profinite
  `Δ_X̲` is dense (`DenseRange (tempToDelta …)`);
* `PivTempDense D v` (WP-PSI4, `MonoTheta/ThetaEvalAdapted.lean`): at **every** base point `V'`
  of `Ω_v` over `O_v`, the image of the **arithmetic** `Π^tp_{V'}` in the étale `Π_X̲` meets every
  coset `Fix(S)·e`, `S ⊆ Ω_v` finite (`TempDenseAt`).

Both had the same source ([SemiAnbd] §6, `references/semianbd.txt` l.3440–3447, citing
[André] §4) and the same model caveat. This file **derives the second from the first**
(`pivTempDense_of_tempDenseV`, proved), so `PivTempDense` is no longer a named debt:

1. `denseRange_of_denseRange_ker` (abstract groups): if `π ∘ f` is surjective and `f` restricted
   to `Ker(π ∘ f) → Ker π` has dense range, then `f` has dense range. At `Vv`: `f = tempToPi`,
   `π = piToGk`, surjectivity is `augTemp_surjective` (from the Phase I debts `PivCountable`,
   `PivGalSurj`, WP-CYC3).
2. `denseRange_of_conj` (abstract groups): dense range is preserved by conjugation by a fixed
   element. At `V'`: a change of base point `η : F_{Vv} ≅ F_{V'}` exists
   (`nonempty_fibreIso_V`, again from `PivCountable`, `PivGalSurj`), and moving `α ∈ Π^tp_{Vv}` to
   `V'` conjugates `tempToPi α` by `transportPi η` (`tempToPi_conjEquiv_symm`).
3. `tempDenseAt_of_denseRange` (generic Galois data): dense range of `tempToPi` at `V'` is
   `TempDenseAt` at `V'`, because `{h ∈ H | h fixes S}` (`S` finite) is open in `H`
   (Krull topology, `stabilizer_isOpen_of_isIntegral`) and `H ↠ Π` is an open map.

The converse (`TempDenseV` from `PivTempDense`) is not proved here; WP-TDV proves it
(`tempDenseV_of_pivTempDense`, `MonoTheta/TempDenseKer.lean`) with Galois elements of a base point
over a rational point instead of a continuous section of `Π^tp ↠ G_{K_v}`.

**Inputs actually used.** `pivTempDense_of_tempDenseV` uses `TempDenseV D v` (geometric density
at `Vv`), `PivCountable D v`, `PivGalSurj D v` (only through `augTemp_surjective` and
`nonempty_fibreIso_V`), and nothing else about `Π_v`. The density statements are for **tfg's
model** `temperedPi1`/`tempToPi`; whether that model is André's group is not addressed here.
-/

open AffOrbicurve CategoryTheory TemperedFundamentalGroups TemperedFundamentalGroups.Kummer
  Pi1.Orbifold KummerTheory KummerTheory.Curve

noncomputable section

universe u

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip

/-! ### Abstract topological group theory -/

section Abstract

variable {G G' P Q : Type*} [Group G] [Group G'] [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] [Group Q]

/-- **Density from density on the kernel and surjectivity** (proved; topology only). Let
`f : G →* P`, `π : P →* Q` with `π ∘ f` surjective onto the image of `π`, and suppose that
the restriction `φ : Ker(π ∘ f) → Ker π` of `f` has dense range. Then `f` has dense range: for
`e ∈ P` pick `α₀` with `π (f α₀) = π e`; `(f α₀)⁻¹ e ∈ Ker π` is approximated by `f β`,
`β ∈ Ker(π ∘ f)`, and `f (α₀ β) = f α₀ · f β` approximates `e`. -/
theorem denseRange_of_denseRange_ker (f : G →* P) (π : P →* Q)
    (hsurj : ∀ e : P, ∃ g : G, π (f g) = π e) (φ : (π.comp f).ker → π.ker)
    (hφ : ∀ x, (φ x : P) = f x) (hd : DenseRange φ) : DenseRange f := by
  rw [DenseRange, dense_iff_inter_open]
  rintro W hW ⟨e, he⟩
  obtain ⟨α₀, hα₀⟩ := hsurj e
  have he' : (f α₀)⁻¹ * e ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hα₀, inv_mul_cancel]
  let W' : Set π.ker := {x | f α₀ * (x : P) ∈ W}
  have hW' : IsOpen W' :=
    hW.preimage ((continuous_const.mul continuous_id).comp continuous_subtype_val)
  obtain ⟨β, hβ⟩ := hd.exists_mem_open hW' ⟨⟨_, he'⟩, by simpa [W'] using he⟩
  refine ⟨f (α₀ * β), ?_, α₀ * β, rfl⟩
  have : f α₀ * (φ β : P) ∈ W := hβ
  rwa [hφ, ← map_mul] at this

/-- **Density is preserved by conjugation** (proved): if `f` has dense range and every
`c · f y · c⁻¹` is a value of `f'`, then `f'` has dense range. -/
theorem denseRange_of_conj (f : G →* P) (f' : G' →* P) (c : P) (hd : DenseRange f)
    (h : ∀ y : G, ∃ x : G', f' x = c * f y * c⁻¹) : DenseRange f' := by
  let φ : P ≃ₜ P := (Homeomorph.mulRight c⁻¹).trans (Homeomorph.mulLeft c)
  have hc : DenseRange (φ ∘ f) := φ.surjective.denseRange.comp hd φ.continuous
  refine hc.mono ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := h y
  refine ⟨x, ?_⟩
  rw [hx]
  change c * f y * c⁻¹ = c * (f y * c⁻¹)
  rw [mul_assoc]

end Abstract

/-! ### Generic Galois data -/

section Generic

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (DG : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω]
  (O : ValuationSubring k)

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Π_U` (a quotient of a subgroup of a Galois group) is slow to synthesize
/-- **Dense range of `tempToPi` is `TempDenseAt`** (proved; Krull topology). For finite `S`,
`{h ∈ H | h fixes S}` is open in `H` (a finite intersection of stabilizers, open since `Ω` is
algebraic over `K₀`), its image in `Π_U = H ⧸ ⟨⟨S⟩⟩` is open (quotient maps of groups are
open), so its right translate by `e` is an open neighbourhood of `e`. -/
theorem tempDenseAt_of_denseRange {V' : ValuationSubring Ω}
    (hV' : V'.comap (algebraMap k Ω) = O) (hd : DenseRange (tempToPi DG O V' hV')) :
    TempDenseAt DG O hV' := by
  intro S e
  let U : Set (Ω ≃ₐ[K₀ k t] Ω) := ⋂ y ∈ S, (MulAction.stabilizer (Ω ≃ₐ[K₀ k t] Ω) y : Set _)
  have hU : IsOpen U := isOpen_biInter_finset fun y _ => stabilizer_isOpen_of_isIntegral y
  let UH : Set DG.H := Subtype.val ⁻¹' U
  have hUH : IsOpen UH := hU.preimage continuous_subtype_val
  let UP : Set (Pi DG) := (QuotientGroup.mk : DG.H → Pi DG) '' UH
  have hUP : IsOpen UP := QuotientGroup.isOpenMap_coe _ hUH
  let W : Set (Pi DG) := (fun p => p * e⁻¹) ⁻¹' UP
  have hW : IsOpen W := hUP.preimage (continuous_id.mul continuous_const)
  have heW : e ∈ W := by
    refine ⟨1, ?_, by simp⟩
    simp only [UH, U, Set.mem_preimage, Set.mem_iInter, OneMemClass.coe_one, SetLike.mem_coe,
      MulAction.mem_stabilizer_iff, one_smul]
    exact fun _ _ => trivial
  obtain ⟨α, hα⟩ := hd.exists_mem_open hW ⟨e, heW⟩
  obtain ⟨h, hh, hhα⟩ := hα
  refine ⟨α, h, fun y hy => ?_, ?_⟩
  · have := Set.mem_iInter₂.1 hh y hy
    exact this
  · change (h : Pi DG) = tempToPi DG O V' hV' α * e⁻¹ at hhα
    rw [hhα, inv_mul_cancel_right]

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Π_U` (a quotient of a subgroup of a Galois group) is slow to synthesize
/-- **Arithmetic density at every base point from geometric density at one** (proved; generic
Galois data). If the image of `Δ^tp` in `Δ` is dense at `V` (`hd`), `augT` is surjective at `V`
(`hsurj`) and `η : F_V ≅ F_{V'}`, then `TempDenseAt` holds at `V'`:
`denseRange_of_denseRange_ker` gives dense range of `tempToPi` at `V`; the image at `V'`
contains its conjugate by `transportPi η` (`tempToPi_conjEquiv_symm`; `denseRange_of_conj`);
`tempDenseAt_of_denseRange`. -/
theorem tempDenseAt_of_denseRange_delta [IsAlgClosed Ω] {V : ValuationSubring Ω}
    (hV : V.comap (algebraMap k Ω) = O) {V' : ValuationSubring Ω}
    (hV' : V'.comap (algebraMap k Ω) = O)
    (hd : DenseRange (tempToDelta (D₁ := DG) O V hV))
    (hsurj : Function.Surjective (augT DG O V hV))
    (η : tempFibre O DG.R DG.A V hV ≅ tempFibre O DG.R DG.A V' hV') :
    TempDenseAt DG O hV' := by
  have hdV : DenseRange (tempToPi DG O V hV) :=
    denseRange_of_denseRange_ker _ (piToGk DG) (fun e => hsurj (piToGk DG e)) _
      (fun _ => rfl) hd
  refine tempDenseAt_of_denseRange _ _ hV' (denseRange_of_conj _ _
    (transportPi DG O V hV V' hV' η) hdV fun y => ⟨FibreIso.conjEquiv η y, ?_⟩)
  have h := tempToPi_conjEquiv_symm DG O V hV V' hV' η (FibreIso.conjEquiv η y)
  rw [ContinuousMulEquiv.symm_apply_apply] at h
  rw [h]
  group

end Generic

/-! ### At the genuine `Π_v` -/

section Genuine

open NumberField Anabelian

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-- **`PivTempDense` from `TempDenseV`** (proved from the statement `TempDenseV`, itself proved
from the named debt `TempEtaleDenseV` + `PivCountable`, `PivGalSurj`
(`tempDenseV_of_tempEtaleDenseV`), and `PivCountable`, `PivGalSurj`; this removes
`PivTempDense` from the named debts):
`tempDenseAt_of_denseRange_delta` at `V = Vv D v`, with `augTemp_surjective` and a change of base
point `η : F_{Vv} ≅ F_{V'}` from `nonempty_fibreIso_V` (both from `PivCountable`, `PivGalSurj`).
A statement about tfg's model; not a proof of [André] §4 or of [SemiAnbd] §6. -/
theorem pivTempDense_of_tempDenseV (hd : TempDenseV D v) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : PivTempDense D v := fun V' hV' =>
  (nonempty_fibreIso_V V' hV' hc hs).elim fun η =>
    tempDenseAt_of_denseRange_delta (DGv D v) _ (Vv_comap D v) hV' hd (augTemp_surjective hc hs) η

variable (hv : v ∈ D.VBad) {i : (Kv D v)ˣ} (hi : i ^ 2 = -1)

include hi in
/-- **`thetaGaussRecovered_holds` with `TempDenseV` in place of `PivTempDense`** (proved from
`PivCountable`, `PivGalSurj`, the statement `TempDenseV` (proved from the named debt
`TempEtaleDenseV`, `tempDenseV_of_tempEtaleDenseV`) and the `ThetaYddCompatV hv`;
`pivTempDense_of_tempDenseV`). Same statement and same caveats (gap (3) of WP-PSI3) as
`thetaGaussRecovered_holds`. -/
theorem thetaGaussRecovered_holds_of_tempDenseV (hc : PivCountable D v) (hsurj : PivGalSurj D v)
    (hd : TempDenseV D v) (h : ThetaYddCompatV hv) (j : Fin (Iut.Wall.nC D)) (m : ℕ)
    (u u₀ : (Kv D v)ˣ) (hu : u ^ (2 * (m + 1)) = evalPoint (sv hv) i ((j.1 + 1 : ℕ) : ℤ))
    (hu₀ : u₀ ^ (2 * (m + 1)) = evalPoint (sv hv) i 0) :
    ThetaGaussRecovered hv hi h j m u u₀ hu hu₀ :=
  thetaGaussRecovered_holds hv hi hc hsurj (pivTempDense_of_tempDenseV hd hc hsurj) h j m u u₀
    hu hu₀

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
