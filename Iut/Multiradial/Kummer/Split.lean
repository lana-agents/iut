/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.Kummer
import Iut.Multiradial.Main

/-!
# Kummer isomorphisms of the semi-simplified Gaussian monoids, `kumSplit` (MR30 Phase I, WP-K)

IUT II, Corollary 4.6 (`references/iut2.txt`, l.8244–8420), (ii) (Mono-analytic
Semi-simplifications): "There is a functorial algorithm in the `F⊢`-prime-strip `‡F⊢` for
constructing the assignment `Ψ^ss_cns(‡F⊢)` given by `V ∋ v ↦ Ψ^ss_cns(‡F⊢)_v = Ψ^ss_{‡F⊢_v}` […]
We shall write `Ψ^ss_cns(‡F⊢) ⥲ Ψ^ss_cns(‡D⊢)` for the collection of isomorphisms of data indexed
by `v ∈ V` determined by the 'Kummer-theoretic' isomorphisms of Propositions 4.2, (ii); 4.4,
(ii)". (i): the Kummer isomorphisms `Ψ_cns(‡F) ⥲ Ψ_cns(‡D)` are "well-defined only up to a
`‡Π_v`-conjugacy indeterminacy". IUT III, Theorem 3.11 (ii)(b) compares the splitting monoids
"up to `μ`" (Remark 3.11.4 (i)).

## What is constructed, and from which inputs

* **`kumUnits v`** `: O^{×μ}_{\bar{ℚ}_p} ≃* O^{×μ}(G_v)`, `v ∈ V^non`: the Kummer isomorphism on
  the unit portions modulo torsion, from the Frobenius-like units `O^{×μ}` of the `F`-prime-strip
  constituent (`PrimeStrip/Mu.lean`, the units of the model Frobenioid `C_v`) to the étale-like
  `O^{×μ}(G_v) = unitsBar(G_v)/torsion`, which is constructed from the topological group `G_v`
  alone ([AbsTopIII], Cor. 1.10, `Reconstruction/Local/UnitsColimit.lean`). It is the inverse of
  WP-A1's `oxMuGalEquiv` (local class field theory: the colimit of the reciprocity maps along the
  transfer) composed with `LogLink.oxMuEquiv`. **Inputs:** `v` only. As in WP-L, the
  Frobenius-like units are those of the model (`O^▷(†C_v)` is not extracted from an abstract
  constituent `†C_v`), so `kumUnits` does not depend on a strip or a Hodge theater.
* **`kumUnits_smul`** (the Kummer isomorphism is `G_v`-equivariant): **proved**, from
  `oxMuGalEquiv_conj` (equivariance of the reciprocity colimit) and `oxMuEquiv_smul`. This is
  the compatibility with the actions of `Π_v ↠ G_v` that Cor. 4.6 (i), (ii) require.
* **`kumSplit v`**: the Kummer isomorphism of the semi-simplified monoids modulo `μ`,
  `O^{×μ}_{\bar{ℚ}_p} × ℝ_{≥0} ⥲ O^{×μ}(G_v) × ℝ_{≥0}`, `kumUnits` on the units and the identity
  on the real factor (the coefficient of the formal symbol `log(p)·log(Θ)` of IUT II,
  Prop. 4.1 (iv), as in WP-B2b's `EnvSS`). The identity on the real factor **is a definition**,
  not a theorem: WP-B2b replaces the realification `(Ψ_cns/Ψ^×_cns)^rlf` by `ℝ_{≥0}` on both sides.
* **`kumSplit_gen`, `gaussRun_coric`**: the Kummer isomorphism maps the Frobenius-like generator
  `(1, 1)` to `(1, 1)`, whose formal evaluation is the datum (b) of WP-RAW's raw output at every
  factor of `Prc(n,∘D⊢_T)` (`gaussRun`, read through the identity identification of the coric
  strip). **Holds by construction**: the unit part of the generator is `1`, and WP-RAW's datum
  is the generator.

## Not done (honest scope)

* **This is not the splitting monoid `Ψ^⊥_{F_LGP}` of IUT III, Proposition 3.5 (ii)(c)**, nor
  the Kummer isomorphism `Ψ_cns(n,mF_≻)_t ⥲ Ψ_cns(n,∘D_≻)_t` of IUT II, Cor. 4.6 (iii) on the full
  monoids: the Hodge theaters of the lattice carry no Gaussian monoids (WP-H2), and the evaluation
  sections at the genuine `Π_v` are not constructed (WP-B2a). The theta class `thetaClassV`
  (WP-B0c) exists, conditional on a compatibility hypothesis (proved since, WP-YDD), but is
  not used here; and
  `Ψ_cns` itself (`≅ O^▷`) is not constructed (WP-B2b). Only the unit portions modulo torsion
  carry a genuine Kummer isomorphism here.
* `V^arc` (Prop. 4.4 (ii)) and the `F^⋊±_l`-symmetrizing isomorphisms of Cor. 4.6 (iii).
-/

noncomputable section

namespace Iut.Multiradial.Kummer

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.Multiradial.LogShell Iut.Multiradial.MonoTheta

variable {D : InitialThetaData.{0}} (v : Vnon D)

attribute [local instance] finiteDimensional_Lv_rigid

/-! ### The Kummer isomorphism on `O^{×μ}` -/

section Generic

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] K]

/-- The Kummer isomorphism `O^{×μ}_{\bar{ℚ}_p} ≃* O^{×μ}(G_K)` for a finite `K/ℚ_p` inside
`\bar{ℚ}_p` (generic form of `kumUnits`). -/
def kumUnitsGen : OxMuBar p ≃* OxMuG (PAdicGalois.GK p K) :=
  (LogLink.oxMuEquiv p).trans (oxMuGalEquiv p K (PadicAlgCl p)).symm

theorem kumUnitsGen_smul (σ : PAdicGalois.GK p K) (x : OxMuBar p) :
    kumUnitsGen K (σ • x) = oxMuMap (conjCont σ) (kumUnitsGen K x) := by
  apply (oxMuGalEquiv p K (PadicAlgCl p)).injective
  rw [oxMuGalEquiv_conj]
  simp only [kumUnitsGen, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact LogLink.oxMuEquiv_smul p K σ x

end Generic

/-- **The Kummer isomorphism on the unit portions modulo torsion** at `v ∈ V^non` (IUT II,
Cor. 4.6 (i), (ii), unit portions; IUT III, Prop. 1.2 (vii)): the Frobenius-like
`O^{×μ}_{\bar{ℚ}_p}` of `C_v` to the étale-like `O^{×μ}(G_v)` constructed from `G_v`, through
local class field theory (`oxMuGalEquiv`). -/
def kumUnits : OxMuBar (pv D v) ≃* OxMuG (Gv D v) := kumUnitsGen (Lv D v)

/-- **The Kummer isomorphism is `G_v`-equivariant**: the Galois action on the Frobenius-like
units corresponds to the action of the inner automorphism `conj σ` of `G_v` on `O^{×μ}(G_v)`
(`oxMuGalEquiv_conj`, `oxMuEquiv_smul`). -/
theorem kumUnits_smul (σ : Gv D v) (x : OxMuBar (pv D v)) :
    kumUnits v (σ • x) = oxMuMap (conjCont σ) (kumUnits v x) :=
  kumUnitsGen_smul (Lv D v) σ x

/-! ### The semi-simplified monoids modulo `μ` -/

/-- **The Frobenius-like semi-simplified monoid modulo `μ`** at `v ∈ V^non`: the units
`O^{×μ}_{\bar{ℚ}_p}` of `C_v` times the real factor `ℝ_{≥0}` (the coefficient of the formal
symbol, as in WP-B2b's `EnvSS`). -/
abbrev FrobSSMu : Type := OxMuBar (pv D v) × Multiplicative NNReal

/-- **The étale-like semi-simplified monoid modulo `μ`**: `O^{×μ}(G) × ℝ_{≥0}`, the image of
WP-B2b's `Ψ^ss_env(G) = unitsBar(G) × ℝ_{≥0}` modulo torsion. -/
abbrev EnvSSMu (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] : Type :=
  OxMuG G × Multiplicative NNReal

/-- The reduction `Ψ^ss_env(G) → Ψ^ss_env(G)/μ`. -/
def envSSMu (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] :
    EnvSS G →* EnvSSMu G :=
  (QuotientGroup.mk' (CommGroup.torsion (unitsBar G))).prodMap (MonoidHom.id _)

/-- **`kumSplit v`: the Kummer isomorphism of the semi-simplified monoids modulo `μ`** (IUT II,
Cor. 4.6 (ii), modulo `μ` as in IUT III, Thm. 3.11 (ii)(b)): `kumUnits` on the units, the
identity on the real factor (a definition: both sides use `ℝ_{≥0}` for the realification). -/
def kumSplit : FrobSSMu v ≃* EnvSSMu (Gv D v) :=
  (kumUnits v).prodCongr (MulEquiv.refl _)

/-- `kumSplit` is `G_v`-equivariant (`kumUnits_smul`; trivial action on the real factor). -/
theorem kumSplit_smul (σ : Gv D v) (x : FrobSSMu v) :
    kumSplit v (σ • x.1, x.2) = (oxMuMap (conjCont σ) (kumSplit v x).1, (kumSplit v x).2) :=
  Prod.ext (kumUnits_smul v σ x.1) rfl

/-- **The Kummer isomorphism maps the Frobenius-like generator to the étale-like one**: `(1, 1)`
(unit `1`, coefficient `1` of the formal symbol) to `(1, 1)`. Holds by construction (`map_one`
on the units, identity on the real factor). -/
theorem kumSplit_gen :
    kumSplit v (1, Multiplicative.ofAdd 1) = envSSMu (Gv D v) (1, Multiplicative.ofAdd 1) :=
  Prod.ext (map_one (kumUnits v)) rfl

/-! ### Comparison with the datum (b) of the raw output -/

/-- **The datum (b) of the raw output at the coric procession**, read through the identity
identification `∘D⊢_v = B(G_v)⁰`, is the formal evaluation of the generator `(1, 1)` of
`Ψ^ss_env(G_v)`, i.e. of the étale-like image of the Frobenius-like generator under `kumSplit`
(`kumSplit_gen`). Holds by construction (WP-RAW's datum is the generator, `gaussGen_eq_formalEval`;
the reading does not depend on the identification, `shell_mk_fixed`). -/
theorem gaussRun_coric (n : ℤ) (j : Fin (lstar D + 1)) (t : Fin (j + 1)) :
    Raw.gaussRun D (coricProc D n) j t v =
      Shell.mk CategoryTheory.Equivalence.refl
        (formalEval (Gv D v) (Fin (lstar D)) (gaussWt D) (1, Multiplicative.ofAdd 1)) :=
  (Raw.shell_mk_fixed (X := ((coricProc D n).obj j t).non.comp v |>.C) orbitEquivRecon_of_profinite
    (Raw.gaussGen_fixed (Gv D v) (Fin (lstar D)) (gaussWt D)) _ _).trans
    (congrArg (Shell.mk _) (Raw.gaussGen_eq_formalEval _ _ _))

end Iut.Multiradial.Kummer

end
