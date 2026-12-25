/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Frobenioid.Tempered.GaloisKummerRoots
import Iut.Multiradial.PrimeStrip.PivTate
import Iut.Multiradial.PrimeStrip.PivTemp
import Iut.Multiradial.PrimeStrip.FieldAutRigid

/-!
# A tempered Frobenioid at `v ∈ V^bad` on which `Π_v` acts faithfully (WP-H2d)

IUT I, Example 3.2 (i) (`references/iut1.txt`, l.4122–4135): "the hyperbolic curve `X̲_v` determines
a tempered Frobenioid `F_v` [...] over a base category `D_v`", the Frobenioid "C" of [EtTh] §5,
whose rational functions and divisors are those of all tempered coverings ([EtTh] Definition 3.3
(iii), `references/etth.txt` l.3880–3890).

PR #67 (`TempDeckAut.lean`) showed that the previous model `tempFrobV` (`PivTateFrob.lean`: the
`K_v`-rational functions on `𝔾_m^an`, `Π_v` acting through the abelian group `Deck ⋊ Gal`) is not
rigid. This file replaces it by **`tempFrobVF hv`**, built from the genuine `Π_v` of the initial
Θ-data:

* the field `M_v = Ω^{⟨⟨S⟩⟩}` of the Galois presentation `DGv D v` of `X̲_v` (`GaloisFP.Mf`): the
  function field of **all finite étale coverings of `X̲_v` over their fields of constants**
  (extensions of the field of constants, Kummer coverings ramified at the cusps, the finite Tate
  coverings `Y_N`, `Ÿ_N`, ...);
* the action of `Π_v` on `M_v` through
  `ρ_v : Π_v ≃ Π^tp (pivEquivTemp) → π₁^et (tfg temperedToEtale) ≅ H ⧸ ⟨⟨S⟩⟩ (pi1 equivPi1)`
  (`rhoV`, `= Kummer.tempToPi ∘ pivEquivTemp`), followed by `GaloisFP.piAct`;
* the log-meromorphic units of `M_v`, and the divisors on the cusp places of `M_v` with the orders
  normalised by `ord(1/x) = 1` (`GaloisFP.fieldPrimes`).

**Inputs actually used**: `tempFrobVF hv` depends on `D` only through the curve `X̲_v` over `K_v`,
its Galois presentation `DGv D v` (field `Ω`, the subgroup `H`, the inertia `S`), the valuation
subring `Vv D v` of the tempered fibre functor and `pivEquivTemp`. Nothing is chosen besides the
representatives inside `PoleOrder.ordT` (the value does not depend on them).

**Deviations from the genuine `F_v` of [EtTh] §3, §5** (so this is still a *model* of `F_v`):
* the primes are the cusps of all finite étale coverings only; the components of the special
  fibres of the stable models of the coverings (also log-divisors in [EtTh] Def 3.3 (iii)) are not
  included;
* the functions are the algebraic functions of the *finite* étale coverings; the analytic
  log-meromorphic functions of the infinite tempered coverings (for instance the theta function
  `Θ̈` on `Ÿ`, [EtTh] Prop 1.4) are not included. For an open subgroup `H` of infinite index,
  `B(Π_v/H)`   consists of the functions of the finite quotients of the covering.

## Main results

* `rhoV`, `actV`, `fieldPrimesV`, **`tempFrobVF`** (the data), `tempFrobVF_isFrobenioid`
  ([FrdI] Theorem 5.2 for the model Frobenioid; `TemperedFrobenioidData.isFrobenioid`).
* **Faithfulness** `faithful_tempFrobVF`: if `g ∈ Π_v` acts trivially on `M_v` then `g = 1`, given
  `TempToEtInjV hv` (injectivity of `Π^tp_{X̲_v} → π₁^et(X̲_v)`; new named Phase I input,
  [SemiAnbd] §6). The injectivity of `Π_U → Aut(M_v)` is proved (`GaloisFP.piAct_injective`,
  infinite Galois theory). So the mechanism of PR #67 (an element of `Deck` commuting with the image
  of `Π_v`) does not apply to `tempFrobVF`.
* **`autRigid_tempFrobVF`**: IUT I, Cor 5.3 (iv), injectivity (`AutRigid`) for `tempFrobVF`,
  reduced to
  - `CuspDivFixed hv`: every automorphism over the identity of `D_v` fixes the divisor monoid
    (the divisor part of IUT I Cor 5.3 (iv); IUT-internal, **not proved**);
  - the Kummer inputs `geom`, `nodiv` of `FieldKummer.lean` for `fieldPrimesV hv`
    (`KummerGeomV`, `ConstNoDivV`; **not proved**; classical Kummer theory of curves and of
    `p`-adic fields, no published statement in this form);
  `ons` (`ons_piv`, from `piv_temp`) and `roots` (`kummerRootsV`, Kummer coverings ramified only at
  the cusps lie in `M_v`) are proved. The rational-function part of the injectivity is the Kummer
  argument `FieldPrimes.eq_self_of_kummer`, proved.

## Named input (Phase I, §3.1 of `Plans/MR30Phase1.md`)

`TempToEtInjV hv`: [SemiAnbd] = S. Mochizuki, *Semi-graphs of anabelioids*, Publ. RIMS 42 (2006),
§6 (`references/semianbd.txt`, l.3436–3442): "It follows from the well-known residual finiteness of
discrete free groups [cf., e.g., Corollary 1.7] that we have natural injections
`Π^temp_{X_K} ↪ Π_{X_K}`, `Δ^temp_X ↪ Δ_X` [cf. the discussion of [André], §4.5]"
(`Π_{X_K}` there is the
profinite completion of `Π^temp_{X_K}`). The Lean statement is the injectivity of tfg's
`temperedToEtale` for `X̲_v`; that its target is the profinite completion is André §4.5 (not
formalised), so the statement is **(verify)** in that respect.
-/

noncomputable section

namespace Iut.Multiradial.PrimeStrip

open NumberField TemperedFundamentalGroups Pi1.Orbifold Iut.Anabelian Iut.Frobenioid GaloisFP
  CategoryTheory

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-- **`ρ_v : Π_v → π₁^et(X̲_v) ≅ H ⧸ ⟨⟨S⟩⟩`** (`Kummer.tempToPi ∘ pivEquivTemp`). -/
def rhoV : (Piv D v).carrier →* KummerTheory.Curve.Pi (DGv D v) :=
  (Kummer.tempToPi (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)).comp
    (pivEquivTemp D v hv).toMulEquiv.toMonoidHom

/-- The action of `Π_v` on the function field `M_v` of all finite étale coverings of `X̲_v`. -/
abbrev actV : MulSemiringAction (Piv D v).carrier (Mf (DGv D v)) := act (DGv D v) (rhoV hv)

/-- **The field-with-primes data at `v`**: `M_v`, log-meromorphic units, cusp places. -/
abbrev fieldPrimesV : @FieldPrimes (Piv D v).carrier _ (Mf (DGv D v)) _ (actV hv) :=
  fieldPrimes (DGv D v) (rhoV hv)

/-- **The faithful tempered Frobenioid data at `v ∈ V^bad`** (see the module docstring for the
inputs and the deviations from [EtTh]). -/
abbrev tempFrobVF : TemperedFrobenioidData (Piv D v).carrier :=
  letI := actV hv
  (fieldPrimesV hv).data

theorem tempFrobVF_isFrobenioid :
    IsFrobenioid (Model.toElem (tempFrobVF hv).Φ₀ (tempFrobVF hv).B₀ (tempFrobVF hv).div₀) :=
  (tempFrobVF hv).isFrobenioid

/-! ### Faithfulness -/

variable (D v) in
/-- **Named Phase I input** ([SemiAnbd] §6, l.3436–3442; see the module docstring): the comparison
map `Π^tp_{X̲_v} → π₁^et(X̲_v)` is injective. -/
def TempToEtInjV : Prop :=
  Function.Injective (temperedToEtale (canonicalValuationSubring (Kv D v)) (DGv D v).R
    (DGv D v).A (Vv D v) (Vv_comap D v))

/-- `ρ_v` is injective, given `TempToEtInjV` (`etaleToPi` is an isomorphism, pi1 `equivPi1`). -/
theorem rhoV_injective (h : TempToEtInjV D v) : Function.Injective (rhoV hv) := by
  intro a b hab
  apply (pivEquivTemp D v hv).injective
  apply h
  exact (DGv D v).equivPi1.injective hab

/-- **`Π_v` acts faithfully on the data of `tempFrobVF`**: an element acting trivially on the
function field `M_v` is `1` (given `TempToEtInjV`). -/
theorem faithful_tempFrobVF (h : TempToEtInjV D v) (g : (Piv D v).carrier)
    (hg : ∀ x : Mf (DGv D v), sigma (DGv D v) (rhoV hv) g x = x) : g = 1 :=
  eq_one_of_sigma (DGv D v) (rhoV hv) (rhoV_injective hv h) g hg

/-! ### Rigidity: reduction -/

include hv in
/-- **`ons` at `Π_v`**: open subgroups contain open normal subgroups (`piv_temp`). -/
theorem ons_piv : FieldPrimes.Ons (Piv D v).carrier := fun H hH => by
  obtain ⟨N, hN⟩ := (piv_temp D v hv).2.1 hH H.one_mem
  exact ⟨N.toOpenSubgroup.toSubgroup, N.toOpenSubgroup.isOpen', N.isNormal', fun x hx => hN hx⟩

/-- The model Frobenioid of `tempFrobVF` (`= tempFrob (tempDataV D) v hv`, `Theater/HT.lean`). -/
abbrev frobVF : FrobCat := modelFrob (tempFrobVF hv).Φ₀ (tempFrobVF hv).B₀ (tempFrobVF hv).div₀

/-- **Named IUT-internal input: the divisor part of IUT I, Cor 5.3 (iv) for `tempFrobVF`**: every
automorphism over the identity of `D_v` fixes the divisor monoid (the `ℚ`-divisors on the cusps of
all finite étale coverings). IUT I's proof derives it from the rational functions (l.8878–8895).
**Not proved; possibly false for this model** (an automorphism might permute or rescale cusp
places compatibly with some automorphism of `B`; not analysed). -/
def CuspDivFixed : Prop :=
  ∀ (h : (frobVF hv).Iso (frobVF hv)) (β : h.D.functor ≅ 𝟭 (frobVF hv).D), ModelAut.FixesDiv h β

/-- **Kummer input `roots` at `v`**: `N`-th roots of log-meromorphic units exist in `M_v` at an open
normal level. Proved: `kummerRootsV`. -/
def KummerRootsV : Prop := letI := actV hv; (fieldPrimesV hv).Roots

/-- `ρ_v` is continuous. -/
theorem continuous_rhoV : Continuous (rhoV hv) :=
  (Kummer.continuous_tempToPi (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v)
    (Vv_comap D v)).comp (pivEquivTemp D v hv).continuous

/-- **`roots` at `v` holds** (`GaloisFP.roots_fieldPrimes`: classical Kummer theory of curves, the
Kummer coverings ramified only at the cusps lie in `M_v`). -/
theorem kummerRootsV : KummerRootsV hv :=
  roots_fieldPrimes (DGv D v) (rhoV hv) (continuous_rhoV hv) (ons_piv hv)

/-- **Kummer input `geom` at `v`**: every root of unity of `M_v` is `τ(y)/y` for a log-meromorphic
`y` and some `τ ∈ Π_v` acting trivially on the constants of the level of `y` (a geometric Kummer
covering; needs a unit of a covering that is not a power, and the density of `Π_v` in `π₁^et`; not
proved here, no published statement in this form). -/
def KummerGeomV : Prop := letI := actV hv; (fieldPrimesV hv).Geom

/-- **Kummer input `nodiv` at `v`**: the constants of a level (the elements of `k̄_v ∩ M_v` fixed by
an open subgroup `H ≤ Π_v`) have no nontrivial elements that are `N`-th powers for every `N` at
that level (for a `p`-adic field `L`, `⋂_N (L^×)^N = 1`; one also needs that `H` has open image in
`G_{K_v}`, cf. the debt `PiToGQuotient`; not proved here). -/
def ConstNoDivV : Prop := letI := actV hv; (fieldPrimesV hv).NoDiv

/-- The Kummer inputs at `v` from `geom`, `nodiv` (`ons` and `roots` are proved: `ons_piv`,
`kummerRootsV`). -/
theorem kummerInputsV (hg : KummerGeomV hv) (hn : ConstNoDivV hv) :
    letI := actV hv; (fieldPrimesV hv).KummerInputs :=
  letI := actV hv; ⟨ons_piv hv, kummerRootsV hv, hg, hn⟩

/-- **IUT I, Corollary 5.3 (iv), injectivity (`AutRigid`) for `tempFrobVF`**, reduced to the divisor
part `CuspDivFixed` and the Kummer inputs (`autRigid_fieldData`; the Kummer step is proved). -/
theorem autRigid_tempFrobVF (hdiv : CuspDivFixed hv) (hg : KummerGeomV hv) (hn : ConstNoDivV hv) :
    (frobVF hv).AutRigid :=
  letI := actV hv
  autRigid_fieldData (fieldPrimesV hv) (kummerInputsV hv hg hn) hdiv

end Iut.Multiradial.PrimeStrip
