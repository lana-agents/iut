/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.GalOI
import Iut.Multiradial.PrimeStrip.FibreIso
import Iut.Multiradial.PrimeStrip.PivBadH3
import Iut.Multiradial.PrimeStrip.PivTate
import Iut.Util.SkipPremiseIndex

/-!
# The value `1` of the graph character `χ_v` from one loop over the Tate object (WP-CYC3)

`χ_v = chiTemp hv : Π_v → ℤ` is tfg's `TateObject.character` of the Tate data of `v ∈ V^bad`:
an automorphism `α` of the tempered fibre functor `Φ` (at the base point `Vv D v`) moves the base
point `x₀` (`TateObject.basePoint`) of the `ℤ`-torsor `Φ(X₀)` (`X₀ = TateObject.X₀`, the
`ℤ`-covering of the special fibre of the Tate model) to `deck(χ_v(α)) · x₀`. This file shows:

* **`GaloisLimit.exists_deckCharacter_eq_of_loop`** (proved; formal): if `Aut Φ` is transitive
  on the fibres of the objects of a class `𝒢`, and some `G ∈ 𝒢` with `f : G ⟶ X₀` has fibre
  points `g, g'` with `f(g) = x₀`, `f(g') = deck(d) · x₀`, then the deck character takes the
  value `d`. **`GaloisLimit.exists_loop_of_deckCharacter_eq`** (proved; formal, from (dom) only)
  is the converse.
* **`TateLoopV hv`** (a named statement, **not proved**, expected false (WP-ITR:
  `χ_v(Π_v) ⊆ ℓℤ` with `M` the graph line; premise `ThetaRootTempV` proved by WP-TRF, the
  remaining steps are on paper); see its docstring and
  `scripts/debts.txt`): the case `d = 1` for an orbifold Galois object with an open-immersion
  model map (tfg's `galOI`; `galO` before WP-GALOI) at the base point `Vv D v` of `Π_v`.
* **`exists_chiTemp_eq_one`** (proved from `PivCountable`, `PivGalSurj` and `TateLoopV`):
  some `α ∈ Π_v` has `χ_v(α) = 1`. Transitivity of `Π_v` on the fibres of the orbifold Galois
  objects of `galOI` is `GaloisLimit.exists_fibreAut_app_eq` (`PrimeStrip/FibreIso.lean`), with
  (gal), (dom), (rig) of tfg's `galoisLimitData_galOI`, nonempty fibres
  (`nonempty_fibre_galClassOI`), the surjectivity of fibre maps `PivGalSurj` (for `galOI`) and the
  dominating sequence `PivCountable` (for `galO`, restricted to `galOI` by `hctblOI_of_hctbl`).
* **`tateLoopV_of_chiTemp_eq_one`** (proved, no debt): conversely, an `α` with `χ_v(α) = 1`
  gives `TateLoopV hv` (from (dom)). So, given `PivCountable` and `PivGalSurj`, `TateLoopV hv`
  is **equivalent** to `∃ α, χ_v(α) = 1`; it is not a stronger statement.

`TateLoopV` is the case `d = 1` of the "loop" hypothesis of tfg's Theorem B
(`TateObject.exists_character_eq_of_loopG`: an automorphism `κ` of a Galois object over `X₀`
acting on the fibre of `X₀` through `deck(d)`); tfg proves such a loop for **some** `d ≠ 1`
(`TateObject.exists_loop_of_harmonicTate`, `TateObject.exists_character_ne_one`, for tfg's
W-model Galois objects and Tate data satisfying the hypotheses of
`exists_character_ne_one_of_goodTate`), not for `d = 1`. At `v` the nontriviality `χ_v ≠ 1` is
proved (`exists_chiTemp_ne_one`, `PrimeStrip/PivTateB.lean`). **No consumer:** since WP-CYC3 the
reduction of `EtThCor219Cyc` needs only `Ker χ_v` and uses the normalised character `χ_v/n`
(`MonoTheta.thetaCommGenV_of_piv`), so neither `TateLoopV` nor `TempChiGeomV` is a hypothesis of
any consumer; they record what is missing for the exact value `1` of `χ_v`. Inputs used at
`v`: the Galois data `DGv D v` of `X̲_v`, the base point
`Vv D v`, and the Tate data `tateDataV hv` of `v`; nothing else of `D`.
-/

open CategoryTheory Pi1.Orbifold TemperedFundamentalGroups TemperedFundamentalGroups.GaloisLimit

namespace Iut.Multiradial.PrimeStrip

/-! ### The deck character from a loop (generic) -/

namespace GaloisLimit

universe u v w

variable {C : Type u} [Category.{v} C] {Φ : C ⥤ Type w} {𝒢 : ObjectProperty C}
  {Dk : Type*} [CommGroup Dk] (c : C) (δ : Dk →* Aut c) (x₀ : Φ.obj c)
  (h : FibreAut.IsDeckTorsor (F := Φ) c δ)

/-- **The deck character takes the value `d` if a Galois object over `c` meets `x₀` and
`deck(d) · x₀`** (proved; formal). Input: transitivity of `Aut Φ` on the fibres of the pointed
objects of `𝒢` (`exists_fibreAut_app_eq`). The automorphism `α` with `α_G(g) = g'` moves
`x₀ = f(g)` to `f(g') = deck(d) · x₀` by naturality. -/
theorem exists_deckCharacter_eq_of_loop
    (htrans : ∀ (p : PtGal Φ 𝒢) (y : Φ.obj p.G), ∃ α : FibreAut Φ, α.app p.G p.g = y)
    (d : Dk) {G : C} (hG : 𝒢 G) (f : G ⟶ c) (g g' : Φ.obj G) (hg : Φ.map f g = x₀)
    (hg' : Φ.map f g' = FibreAut.deckAct c δ d x₀) :
    ∃ α : FibreAut Φ, FibreAut.deckCharacter c δ x₀ h α = d := by
  obtain ⟨α, hα⟩ := htrans ⟨G, hG, g⟩ g'
  have hα' : α.app G g = g' := hα
  refine ⟨α, FibreAut.deckCharacterFun_eq c δ x₀ h ?_⟩
  rw [← hg, FibreAut.app_naturality, hα', hg', hg]

/-- **Conversely, a value `d` of the deck character gives such a Galois object** (proved; formal,
from (dom) only): a pointed `(G, g)` over `(c, x₀)` (`dom₁`) and `g' = α_G(g)`. -/
theorem exists_loop_of_deckCharacter_eq (hdom : IsDominating Φ 𝒢) (d : Dk) (α : FibreAut Φ)
    (hα : FibreAut.deckCharacter c δ x₀ h α = d) :
    ∃ G : C, 𝒢 G ∧ ∃ (f : G ⟶ c) (g g' : Φ.obj G), Φ.map f g = x₀ ∧
      Φ.map f g' = FibreAut.deckAct c δ d x₀ := by
  obtain ⟨p, f, hf⟩ := dom₁ hdom c x₀
  refine ⟨p.G, p.mem, f, p.g, α.app p.G p.g, hf, ?_⟩
  rw [← FibreAut.app_naturality, hf, ← hα]
  exact (FibreAut.deckAct_deckCharacter c δ x₀ h α).symm

end GaloisLimit

/-! ### At `v ∈ V^bad` -/

noncomputable section

open NumberField Iut.Anabelian

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-- The tempered fibre functor of `X̲_v` at the base point `Vv D v` of `Π_v`. -/
abbrev PhiV (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E)) :=
  tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Vv D v) (Vv_comap D v)

/-- tfg's Tate object `X₀` of the Tate data of `v`: the `ℤ`-covering of the special fibre of the
Tate model of `X̲_v`. -/
abbrev X₀V : TempObj (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A :=
  TateObject.X₀ (A := (DGv D v).A) (tateDataV hv)

/-- **Named statement `TateLoopV`** (NOT proved; no verbatim published source; expected false
(WP-ITR: `χ_v(Π_v) ⊆ ℓℤ` with `M` the graph line; premise `ThetaRootTempV` proved by WP-TRF,
the remaining steps are on paper);
see `scripts/debts.txt`): some orbifold Galois object `G` with an open-immersion model map
(tfg's `galOI`; tfg's `galO` before WP-GALOI) of `X̲_v` with a morphism `f : G ⟶ X₀` has,
at the base point `Vv D v`, fibre points
`g, g'` with `f(g) = x₀`
(tfg's `TateObject.basePoint`) and `f(g') = deck(1) · x₀`. Geometrically: the connected
`ℤ`-covering `X₀` of the special fibre is "connected for the fibre functor", in the sense that
one Galois covering over it reaches both sheets `0` and `1` above `x₀`; in tempered Galois theory
([André] Ch. III §2.1–2.3 (fibre functors, Galois objects), not checked line by line;
[EtTh] l.480–494 for the surjection `Π^tp_X ↠ ℤ` of the Tate curve, which is for `Π_X`, not
`Π_X̲`) transitivity of `Π^tp` on the fibres of connected objects does not give this for `Π_v`
(WP-ITR). `ThetaRootTempV` is proved (WP-TRF), so `TateLoopV` is expected false (on paper).
Given `PivCountable`, `PivGalSurj` it is
**equivalent** to `∃ α, χ_v(α) = 1` (`exists_chiTemp_eq_one`, `tateLoopV_of_chiTemp_eq_one`).
It is the case `d = 1` of the loop hypothesis of tfg's Theorem B, which tfg proves only for some
`d ≠ 1` (module docstring). -/
def TateLoopV : Prop :=
  ∃ G : TempObj (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A,
    galOI (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Genuine.Ω (Xv D v).E) G ∧
    ∃ (f : G ⟶ X₀V hv) (g g' : (PhiV D v).obj G),
      (PhiV D v).map f g = TateObject.basePoint (tateDataV hv) (Vv D v) (Vv_comap D v) ∧
      (PhiV D v).map f g' = FibreAut.deckAct (F := PhiV D v) (X₀V hv)
        (TateObject.deck (tateDataV hv)) (Multiplicative.ofAdd 1)
        (TateObject.basePoint (tateDataV hv) (Vv D v) (Vv_comap D v))

/-- (gal), (dom), (rig) of the orbifold Galois objects with an open-immersion model map of `X̲_v`
at `Vv D v` (tfg's `galoisLimitData_galOI`; no debt). -/
theorem galoisLimitData_galOI_V :
    IsGaloisClass (PhiV D v)
        (galOI (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
          (Genuine.Ω (Xv D v).E)) ∧
      IsDominating (PhiV D v)
        (galOI (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
          (Genuine.Ω (Xv D v).E)) ∧
      IsRigid (PhiV D v)
        (galOI (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
          (Genuine.Ω (Xv D v).E)) := by
  haveI : Algebra.Smooth (Kv D v) (DGv D v).R := Pi1.Orbifold.GaloisData.smooth_R _
  haveI : IsDomain (DGv D v).R := inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)
  haveI : Finite (DGv D v).A := inferInstanceAs (Finite (Genuine.galoisData _ _ _ false).A)
  exact galoisLimitData_galOI (Vv D v) (Vv_comap D v)
    (AdicCompletion.exists_prime_canonical (D.V.sectFin v).maximalIdeal)
    (Pi1.Orbifold.GaloisData.ringKrullDim_R _)

/-- `PivCountable D v` as a dominating sequence of pointed objects of `galOI` at `Vv D v`
(`hctbl_of_pivCountable` restricted by `hctblOI_of_hctbl`; formal). -/
theorem hctblOI_of_pivCountable (hc : PivCountable D v) :
    ∃ s : ℕ → PtGal (PhiV D v) (galOI (canonicalValuationSubring (Kv D v)) (DGv D v).R
      (DGv D v).A (Genuine.Ω (Xv D v).E)), ∀ q, ∃ n, Nonempty (s n ⟶ q) := by
  haveI : Algebra.Smooth (Kv D v) (DGv D v).R := Pi1.Orbifold.GaloisData.smooth_R _
  haveI : IsDomain (DGv D v).R := inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)
  haveI : Finite (DGv D v).A := inferInstanceAs (Finite (Genuine.galoisData _ _ _ false).A)
  exact hctblOI_of_hctbl (Vv D v) (Vv_comap D v)
    (AdicCompletion.exists_prime_canonical (D.V.sectFin v).maximalIdeal)
    (Pi1.Orbifold.GaloisData.ringKrullDim_R _) (hctbl_of_pivCountable D v hc)

/-- **Transitivity of `Π_v` on the fibres of the orbifold Galois objects with an open-immersion
model map of `X̲_v`** (proved from the named debts `PivCountable` (the dominating sequence) and
`PivGalSurj` (surjectivity of fibre maps for `galOI`); `GaloisLimit.exists_fibreAut_app_eq`). -/
theorem exists_fibreAut_app_eq_V (hc : PivCountable D v) (hs : PivGalSurj D v)
    (p : PtGal (PhiV D v) (galOI (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
      (Genuine.Ω (Xv D v).E)))
    (y : (PhiV D v).obj p.G) : ∃ α : FibreAut (PhiV D v), α.app p.G p.g = y :=
  GaloisLimit.exists_fibreAut_app_eq galoisLimitData_galOI_V.1 galoisLimitData_galOI_V.2.1
    galoisLimitData_galOI_V.2.2 (nonempty_fibre_galClassOI (Vv D v) (Vv_comap D v) _)
    (hs (Vv D v) (Vv_comap D v)) (hctblOI_of_pivCountable hc) p y

/-- **`χ_v` takes the value `1`** (proved from the named debts `PivCountable`, `PivGalSurj` and
`TateLoopV`): `exists_deckCharacter_eq_of_loop` with the transitivity
`exists_fibreAut_app_eq_V`. The element is not shown to be geometric here; see
`MonoTheta.tempChiGeomV_of` for that. -/
theorem exists_chiTemp_eq_one (hc : PivCountable D v) (hs : PivGalSurj D v)
    (hL : TateLoopV hv) : ∃ α : TempPiv D v, chiTemp hv α = Multiplicative.ofAdd 1 := by
  obtain ⟨G, hG, f, g, g', hg, hg'⟩ := hL
  exact GaloisLimit.exists_deckCharacter_eq_of_loop _ _ _ _
    (exists_fibreAut_app_eq_V hc hs) _ hG f g g' hg hg'

/-- **Conversely, `χ_v(α) = 1` for some `α` gives `TateLoopV hv`** (proved; no debt: (dom) of
`galoisLimitData_galOI_V`). So `TateLoopV` is not stronger than the surjectivity of `χ_v`. -/
theorem tateLoopV_of_chiTemp_eq_one {α : TempPiv D v}
    (hα : chiTemp hv α = Multiplicative.ofAdd 1) : TateLoopV hv :=
  GaloisLimit.exists_loop_of_deckCharacter_eq _ _ _ _ galoisLimitData_galOI_V.2.1 _ α hα

end

end Iut.Multiradial.PrimeStrip

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
