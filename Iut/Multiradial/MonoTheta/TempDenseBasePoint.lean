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

The converse (`TempDenseV` from `PivTempDense`) is not proved here: it would need a continuous
section of `Π^tp ↠ G_{K_v}` near `1`.

**Inputs actually used.** `pivTempDense_of_tempDenseV` uses `TempDenseV D v` (geometric density
at `Vv`), `PivCountable D v`, `PivGalSurj D v` (only through `augTemp_surjective` and
`nonempty_fibreIso_V`), and nothing else about `Π_v`. The density statements are for **tfg's
model** `temperedPi1`/`tempToPi`; whether that model is André's group is not addressed here.
-/

open CategoryTheory TemperedFundamentalGroups TemperedFundamentalGroups.Kummer Pi1.Orbifold
  KummerTheory KummerTheory.Curve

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
  have hc : DenseRange ((fun p : P => c * p * c⁻¹) ∘ f) :=
    (Homeomorph.mulRight c⁻¹ |>.trans (Homeomorph.mulLeft c)).surjective.denseRange.comp hd
      (by fun_prop)
  refine hc.mono ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := h y
  exact ⟨x, hx⟩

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

end Generic

/-! ### At the genuine `Π_v` -/

section Genuine

open NumberField Anabelian

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-- **Arithmetic density of the image of `Π^tp` at `Vv`** (proved from the named debts
`TempDenseV`, `PivCountable`, `PivGalSurj`): `tempToPi` at `Vv D v` has dense range in `Π_X̲_v`
(`denseRange_of_denseRange_ker` with `augTemp_surjective`). -/
theorem denseRange_tempToPi_Vv (hd : TempDenseV D v) (hc : PivCountable D v)
    (hs : PivGalSurj D v) :
    DenseRange (tempToPi (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v)
      (Vv_comap D v)) :=
  denseRange_of_denseRange_ker _ (piToGk (DGv D v))
    (fun e => augTemp_surjective hc hs (piToGk (DGv D v) e)) _ (fun _ => rfl) hd

/-- **`PivTempDense` from `TempDenseV`** (proved from the named debts `TempDenseV`,
`PivCountable`, `PivGalSurj`; this removes `PivTempDense` from the named debts). At a base point
`V'`, `η : F_{Vv} ≅ F_{V'}` exists (`nonempty_fibreIso_V`); the image of `tempToPi` at `V'`
contains the conjugate by `transportPi η` of the image at `Vv` (`tempToPi_conjEquiv_symm`), which
is dense (`denseRange_tempToPi_Vv`); dense range is `TempDenseAt` (`tempDenseAt_of_denseRange`).
A statement about tfg's model; not a proof of [André] §4 or of [SemiAnbd] §6. -/
theorem pivTempDense_of_tempDenseV (hd : TempDenseV D v) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : PivTempDense D v := by
  intro V' hV'
  obtain ⟨η⟩ := nonempty_fibreIso_V V' hV' hc hs
  refine tempDenseAt_of_denseRange _ _ hV' (denseRange_of_conj _ _
    (transportPi (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v) V' hV' η)
    (denseRange_tempToPi_Vv hd hc hs) fun y => ⟨FibreIso.conjEquiv η y, ?_⟩)
  have h := tempToPi_conjEquiv_symm (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v)
    (Vv_comap D v) V' hV' η (FibreIso.conjEquiv η y)
  rw [ContinuousMulEquiv.symm_apply_apply] at h
  rw [h]
  group

variable (hv : v ∈ D.VBad) {i : (Kv D v)ˣ} (hi : i ^ 2 = -1)

include hi in
/-- **`thetaGaussRecovered_holds` with `TempDenseV` in place of `PivTempDense`** (proved from
the named debts `PivCountable`, `PivGalSurj`, `TempDenseV` and the flagged `ThetaYddCompatV hv`;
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
