/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.Mod
import Iut.Multiradial.Kummer.Split

/-!
# Bi-coric `F^{⊢×μ}`-prime-strips and the `Θ^{×μ}_LGP`-link compatibility (MR30 Phase I, WP-iii)

This file covers the `F^{⊢×μ}`-level of IUT III, Theorem 1.5 (iii), and the parts of IUT III,
Theorem 3.11 (iii) that can be stated with the objects the library builds from `D`.

IUT III, Theorem 1.5 (iii) (`references/iut3.txt`, l.2771–2876): "there exists a functorial
algorithm in the `D⊢`-prime-strip `n,mD⊢_△` for constructing an `F⊢×`-prime-strip
`F⊢×_△(n,mD⊢_△)` […] the poly-isomorphisms of (i) […], (ii) induce, respectively,
poly-isomorphisms of `F⊢×μ`-prime-strips […] `… ⥲ F⊢×μ_△(n,mD⊢_△) ⥲ F⊢×μ_△(n+1,mD⊢_△) ⥲ …`
[…] the poly-isomorphisms of `F⊢×μ`-prime-strips of the second line of the display are not full
[cf. [IUTchII], Remark 1.8.1]. […] Finally, the Kummer isomorphisms `Ψcns(‡F) ⥲ Ψcns(‡D)` of
[IUTchII], Corollary 4.6, (i), determine Kummer isomorphisms `n,mF⊢×μ_△ ⥲ F⊢×μ_△(n,mD⊢_△)` which
are compatible with the poly-isomorphisms of (ii)".

IUT III, Theorem 3.11 (iii)(a) (l.9168–9190): "The first Kummer isomorphism of the first display
of (ii) induces — by applying the `F⋊±_l`-symmetry of the `Θ^{±ell}NF`-Hodge theater
`n,mHT^{Θ±ellNF}` — a Kummer isomorphism `n,mF⊢×μ_△ ⥲ F⊢×μ_△(n,∘D⊢_△)` [cf. Theorem 1.5, (iii)].
Relative to this Kummer isomorphism, the full poly-isomorphism of `F⊢×μ`-prime-strips
`F⊢×μ_△(n,∘D⊢_△) ⥲ F⊢×μ_△(n+1,∘D⊢_△)` is compatible with the full poly-isomorphism of
`F⊢×μ`-prime-strips `n,mF⊢×μ_△ ⥲ n+1,mF⊢×μ_△` induced [cf. Theorem 1.5, (ii)] by the horizontal
arrows of the LGP-Gaussian log-theta-lattice under consideration [cf. Theorem 1.5, (iii)]."

Everything is at `v ∈ V^non`. `V^arc` is not covered, because WP-T's `F^{⊢×μ}`-strips record no
`TM^⊢`-object at `V^arc`.

## What is constructed, and from which inputs

* **`fmuAlg G`** `= (G ↷ O^{×μ}(G))`: the `F^{⊢×μ}`-constituent built from a profinite group `G`
  alone (`LogShell.OxMuG`, WP-A1: `O^×_{k̄}(G)` modulo torsion), with `G` acting through the inner
  automorphisms (`oxMuMap (conjCont g)`). **`fmuMap ψ`**: the isomorphism induced by an
  isomorphism of topological groups `ψ`, i.e. `(ψ, oxMuMap ψ)`. This is the paper's algorithm
  `F⊢×μ_△(−)` (IUT II, Cor. 4.5 (ii), Example 1.8 (iv)), up to one difference: it is applied to
  the **group** `G_v`, not to the category `D⊢_v = B(G_v)⁰`. The group is recovered from the
  category up to inner automorphisms by [Mzk2], Prop. 3.2 (`orbitEquivRecon_of_profinite`).
  **`fmuInduced c`** is the poly-isomorphism induced by an isomorphism `c` of `D⊢`-prime-strips:
  the maps `fmuMap σ` for all families `σ` that represent `c`. It depends on `c` only.
* **`fmuTri D v`** `:= fmuAlg (G_v)`: the constituent at `v` of `F⊢×μ_△(n,mD⊢_△)`. It is the same
  for every vertex `(n, m)`, **by construction**: the `D⊢`-prime-strip `n,mD⊢_△` of every vertex is
  the tautological one (`TriIso`, `Lattice/BiCoric.lean`).
* **`kumTri v`**: the Kummer isomorphism `n,mF⊢×μ_△ ⥲ F⊢×μ_△(n,mD⊢_△)` at `v`. It is
  `(id_{G_v}, kumUnits v)`, where `kumUnits v : O^{×μ}_{\bar{ℚ}_p} ≃* O^{×μ}(G_v)` is WP-K's Kummer
  isomorphism (local class field theory, `oxMuGalEquiv`). Its `G_v`-equivariance is WP-K's
  `kumUnits_smul`. The Frobenius-like side `n,mF⊢×μ_△` is WP-T's `fmuModel D v`
  (`G_v ↷ O^{×μ}_{\bar{ℚ}_p}`), the same for every vertex (**by construction**, WP-T's strips are
  built from `D`). So `kumTri` depends on `v` only. The `F⋊±_l`-symmetry is not used, because the
  strip is the same for every label.
* **`kumConj L`**: the automorphism of `F⊢×μ_△(D⊢_△)` obtained by transporting the unit portion
  `unitIso L` of an element `L` of a horizontal arrow (WP-T) along the Kummer isomorphisms. It
  depends on `L` only through `unitIso L`.

## Results, and how they hold

* `fmuInduced_nonempty` (**proved**): every isomorphism of `D⊢_△` induces a nonempty
  poly-isomorphism of `F⊢×μ_△(D⊢_△)`. Uses [Mzk2], Prop. 3.2.
* `fmuInduced_not_full` (**proved**; IUT III, Thm. 1.5 (iii): "the poly-isomorphisms of
  `F⊢×μ`-prime-strips of the second line of the display are not full", cf. IUT II, Rem. 1.8.1).
  The automorphism `(id, u ↦ u⁻¹)` of `F⊢×μ_△(D⊢_△)` is induced by no isomorphism of `D⊢_△`. The
  proof needs that `O^{×μ}(G_v)` is nontrivial: `1 + p` is a unit of norm one in
  `\bar{ℚ}_p` that is not a root of unity (`oxMuBar_nontrivial`), and `kumUnits` transports this.
* `kumConj_image` (**proved**; Thm. 3.11 (iii)(a)): relative to the Kummer isomorphisms, the unit
  portions of the elements of a horizontal arrow are **exactly** the full poly-isomorphism of
  `F⊢×μ_△(D⊢_△)`. **Honest caveat**: both sides are full. The content is WP-T's
  `unitIso_surjective` (the horizontal arrows induce the full poly-isomorphism of the
  `F^{⊢×μ}`-strips, IUT II, Cor. 4.10 (iv)) together with the fact that `kumTri` is an isomorphism
  of `G ↷ M` data (equivariance, from local class field theory).
* `kumConj_dLink`, `fmuInduced_subset_kumConj` (**proved**; Thm. 1.5 (iii): the Kummer isomorphisms
  "are compatible with the poly-isomorphisms of (ii)"). Every member of `fmuInduced c` is the
  Kummer transport of the unit portion of an element `L` of the horizontal arrow that lies over
  `c`, i.e. with `horizVdash L = c`. Conversely, `kumConj L` lies over `horizVdash L`. The element
  `L` is WP-T's `ofUnits` with unit portions `kumConjInv φ`. For `φ = fmuMap σ` these unit portions
  unfold to WP-Λ2's `liftFmu σ` (**by definition** of `liftUnits`; the proof does not use this).
  The proved input is the surjectivity of the horizontal arrows on unit portions (WP-T): the
  inclusion follows from the fullness of the horizontal arrow
  (`horiz D 1 = thetaLink D 1 = Set.univ`).
* `unitIsoQ_surjective`, `kumConjQ_surjective` (**proved**; IUT III, Thm. 2.2 (i), the second
  arrow `Aut_{F⊩▶×μ}(−) ↠ Aut_{F⊢×μ}(−)` is surjective and compatible with the Kummer
  isomorphisms of Thm. 1.5 (iii)). This is proved for WP-T's `q`-pilot strip `qPilotData D`
  (`F^{⊩▶×μ}_mod`), not for the strips `F⊩▶×μ_env(†D_>)`, `†F⊩▶×μ_env` of the paper, which are
  not constructed. The automorphism with prescribed unit portions is `qAutOfUnits`. Its
  `ρ_v`-compatibility is WP-T's rigidity `blackMap_auto`. The first arrow
  `Aut_{F⊩} → Aut_{F⊩▶×μ}` is not done.
* `torsion_mk_eq_one`, `oxMu_aut_fixes_torsion` (**by definition of the quotient**). For the
  étale-like `O^×(G_v)`, the composite `μ(G_v) ⊆ O^×(G_v) ↠ O^{×μ}(G_v)` is the zero map. Hence
  every automorphism of `F⊢×μ_△(D⊢_△)` is compatible with the identity on `μ(G_v)`. This is the
  formal shape of the zero-map statements of IUT III, Thm. 2.2 (ii) ("each of the various composite
  maps `∞Ψ_env(†D_>)^μ_v → Ψ^ss_cns(†F⊢_△)^{×μ}_v` is equal to the zero map") for the **monoids
  of constants** `O^×(G_v)`. It is not Thm. 2.2 (ii) for the theta monoids, which is not done (see
  below).
* `fmod_unit_insulated` (**proved** from WP-C2's `nonInterference`, IUT III, Prop. 3.10 (ii); the
  insulation of IUT III, Rem. 2.3.2, cited in Thm. 3.11 (iii)(d)). A Kummer class of `M^⊛_mod(†D^⊚)`
  that is integral at every place is a root of unity. So its image in `O^{×μ}` under **any**
  homomorphism `F_mod^× → O^×_{\bar{ℚ}_p}` is trivial, and every automorphism of the unit portion
  fixes it. The homomorphism is arbitrary: the embeddings `F_mod ⊆ K_v ⊆ \bar{ℚ}_p` are not
  singled out here.

## Not done (precisely)

* **Theorem 2.2 for the theta monoids of the genuine environment** `envDTheta hv h N`
  (`MonoTheta/ThetaClassV.lean`, WP-B0c). Nothing about the theta class or the theta monoid
  `thetaMonoidTheta` is used or asserted in this file. Three things are missing. (1) The
  Frobenius-like theta monoids of the tempered Frobenioids of a Hodge theater and their Kummer
  isomorphisms (IUT II, Prop. 3.3, 3.4; IUT III, Prop. 2.1 (ii), (iii)) are not constructed. (2) The
  theta monoid is only at a finite level `N`, with no `lim_N`, no torsion portion `∞Ψ^μ_env` and no
  splitting `∞Ψ^⊥_env`. (3) The cyclotomic rigidity of the environment is the named debt for
  [EtTh] Cor. 2.19 (i) (at `thetaClassV`, reduced by `etThCor219Cyc_thetaClassV`). The
  `(av)`–`(dv)` compatibilities of Thm. 2.2 (ii) are therefore not stated.
* Thm. 3.11 (iii)(b), the `F⊩_env`-strips of Prop. 2.1 (ii) and their natural isomorphisms
  `n,mF⊢×μ_△ ⥲ n,mF⊢×μ_env` (Prop. 2.1 (vi)). These need the same objects as Thm. 2.2.
* Thm. 3.11 (iii)(c), the data `n,∘R` of Cor. 2.3 (ii) and the evaluation maps of (ii)(b) (the
  evaluation sections at `V^bad` are inputs, WP-B2a).
* Thm. 3.11 (iii)(d), the `∞κ`-coric structures, `π₁^{κ-sol}(D^⊛)`, and the cyclotomic rigidity of
  IUT I, Example 5.1 (v) (the cyclotome is the model's, `Global/AutStar.lean`).
* The `×μ`-Kummer structures (IUT II, Def. 4.9 (vi), (vii)): WP-T's strips carry none. Also not
  done: `V^arc`, and "strictly smaller" in Thm. 1.5 (iii), which needs non-geometric automorphisms
  of `G_v` ([AbsTopIII], §I3).
-/

noncomputable section

namespace Iut.Multiradial.Kummer

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.Multiradial.LogShell Iut.Multiradial.ThetaLink

/-! ### The functorial algorithm `G ↦ (G ↷ O^{×μ}(G))` -/

section Alg

variable {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']

omit [CompactSpace G] in
lemma conjCont_one : conjCont (1 : G) = ContinuousMulEquiv.refl G := by
  ext x
  change (1 : G) * x * 1⁻¹ = x
  group

omit [CompactSpace G] in
lemma conjCont_mul (g h : G) : conjCont (g * h) = (conjCont h).trans (conjCont g) := by
  ext x
  change g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹
  group

/-- **The action of `G` on `O^{×μ}(G)`** through the inner automorphisms (IUT II, Def. 4.9 (i)). -/
@[reducible] def oxMuAct : MulDistribMulAction G (OxMuG G) where
  smul g a := oxMuMap (conjCont g) a
  one_smul a := by
    change oxMuMap (conjCont 1) a = a
    rw [conjCont_one, oxMuMap_refl]
  mul_smul g h a := by
    change oxMuMap (conjCont (g * h)) a = oxMuMap (conjCont g) (oxMuMap (conjCont h) a)
    rw [conjCont_mul, oxMuMap_trans]
  smul_mul g a b := map_mul (oxMuMap (conjCont g)) a b
  smul_one g := map_one (oxMuMap (conjCont g))

variable (G) in
/-- **`F⊢×μ_△(G) = (G ↷ O^{×μ}(G))`**: the `F^{⊢×μ}`-constituent constructed from the
profinite group `G` alone (IUT II, Cor. 4.5 (ii), Example 1.8 (iv); WP-A1's `OxMuG`). -/
def fmuAlg : GMObj :=
  { G := G, M := OxMuG G, instAction := oxMuAct }

/-- **The functoriality of the algorithm**: `(ψ, O^{×μ}(ψ))` for an isomorphism of topological
groups `ψ`. Equivariance is WP-A1's `oxMuMap_conj`. -/
def fmuMap (ψ : G ≃ₜ* G') : (fmuAlg G).Iso (fmuAlg G') :=
  ⟨ψ, oxMuMap ψ, fun g a => oxMuMap_conj ψ g a⟩

@[simp] lemma fmuMap_G (ψ : G ≃ₜ* G') (g : G) : (fmuMap ψ).G g = ψ g := rfl

@[simp] lemma fmuMap_M (ψ : G ≃ₜ* G') (a : OxMuG G) : (fmuMap ψ).M a = oxMuMap ψ a := rfl

/-- **The inversion automorphism** `(id, u ↦ u⁻¹)` of `F⊢×μ_△(G)`. It is equivariant because
`G` acts by group automorphisms of the commutative group `O^{×μ}(G)`. -/
def fmuInv : (fmuAlg G).Iso (fmuAlg G) :=
  ⟨ContinuousMulEquiv.refl G, _root_.MulEquiv.inv (OxMuG G),
    fun (g : G) (a : OxMuG G) => (map_inv (oxMuMap (Iut.Reconstruction.conjCont g)) a).symm⟩

/-- In `O^{×μ}(G)`, an element whose square is `1` is `1` (the quotient by the torsion subgroup
is torsion-free). -/
lemma oxMuG_eq_one_of_sq (a : OxMuG G) (h : a * a = 1) : a = 1 := by
  induction a using QuotientGroup.induction_on with
  | H z =>
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, CommGroup.mem_torsion] at h
    rw [QuotientGroup.eq_one_iff, CommGroup.mem_torsion]
    obtain ⟨n, hn, hzn⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * n, by omega, ?_⟩
    rw [pow_mul, sq, hzn]

/-- **The inversion is not induced by the algorithm** if `O^{×μ}(G)` is nontrivial: no `fmuMap ψ`
equals `fmuInv`. -/
lemma fmuMap_ne_fmuInv [Nontrivial (OxMuG G)] (ψ : G ≃ₜ* G) : fmuMap ψ ≠ fmuInv := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (1 : OxMuG G)
  have hψ : ψ = ContinuousMulEquiv.refl G :=
    ContinuousMulEquiv.ext fun g => congrArg (fun e : (fmuAlg G).Iso (fmuAlg G) => e.G g) h
  have h2 : oxMuMap ψ a = a⁻¹ :=
    congrArg (fun e : (fmuAlg G).Iso (fmuAlg G) => e.M a) h
  rw [hψ, oxMuMap_refl] at h2
  exact ha (oxMuG_eq_one_of_sq a (by rw [mul_eq_one_iff_eq_inv]; exact h2))

/-- **The composite `μ(G) ⊆ O^×(G) ↠ O^{×μ}(G)` is the zero map** (by definition of the
quotient by the torsion subgroup). -/
theorem torsion_mk_eq_one {z : unitsBar G} (hz : z ∈ CommGroup.torsion (unitsBar G)) :
    (QuotientGroup.mk z : OxMuG G) = 1 :=
  (QuotientGroup.eq_one_iff z).mpr hz

/-- **Every automorphism of `F⊢×μ_△(G)` is compatible with the identity on the torsion
`μ(G) ⊆ O^×(G)`** (the formal shape of the zero-map clauses of IUT III, Thm. 2.2 (ii), for the
monoid of constants `O^×(G)`). **By definition of the quotient** (`torsion_mk_eq_one`). -/
theorem oxMu_aut_fixes_torsion (φ : (fmuAlg G).Iso (fmuAlg G)) {z : unitsBar G}
    (hz : z ∈ CommGroup.torsion (unitsBar G)) :
    φ.M (QuotientGroup.mk z : OxMuG G) = QuotientGroup.mk z := by
  change φ.M (QuotientGroup.mk z : OxMuG G) = (QuotientGroup.mk z : OxMuG G)
  rw [torsion_mk_eq_one hz]
  exact map_one φ.M

end Alg

/-! ### `O^{×μ}_{\bar{ℚ}_p}` is nontrivial -/

section Nontrivial

variable (p : ℕ) [Fact p.Prime]

/-- `‖1 + p‖ = 1` in `ℚ_p`. -/
lemma norm_one_add_p : ‖(1 + p : ℚ_[p])‖ = 1 := by
  have hp : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hne : ‖(1 : ℚ_[p])‖ ≠ ‖(p : ℚ_[p])‖ := by rw [norm_one]; exact hp.ne'
  rw [Padic.add_eq_max_of_ne hne, norm_one]
  exact max_eq_left hp.le

/-- **`1 + p` as a unit of norm one of `\bar{ℚ}_p`.** -/
def onePlusP : unitsOneBar p :=
  ⟨Units.mk0 (((1 + p : ℚ_[p]) : PadicAlgCl p)) (by
      intro h
      have := congrArg norm h
      rw [PadicAlgCl.norm_extends, norm_one_add_p, norm_zero] at this
      exact one_ne_zero this), by
    change ‖(((1 + p : ℚ_[p]) : PadicAlgCl p))‖ = 1
    rw [PadicAlgCl.norm_extends, norm_one_add_p]⟩

/-- **`1 + p` is not a root of unity**: its powers are rationals `> 1`. -/
lemma onePlusP_not_torsion : onePlusP p ∉ CommGroup.torsion (unitsOneBar p) := by
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h1 : (algebraMap ℚ_[p] (PadicAlgCl p) (1 + p)) ^ n = 1 := by
    have := congrArg (fun u : unitsOneBar p => ((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)) h
    simpa [onePlusP] using this
  have h1' : (1 + p : ℚ_[p]) ^ n = 1 := by
    apply (algebraMap ℚ_[p] (PadicAlgCl p)).injective
    rw [map_pow, map_one]
    exact h1
  have h2 : ((1 + p : ℚ) ^ n : ℚ) = 1 := by
    have h3 : (((1 + p : ℚ) ^ n : ℚ) : ℚ_[p]) = ((1 : ℚ) : ℚ_[p]) := by
      push_cast
      exact h1'
    exact_mod_cast h3
  have hlt : (1 : ℚ) < 1 + p := by
    have : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    linarith
  exact (one_lt_pow₀ hlt hn.ne').ne' h2

/-- **`O^{×μ}_{\bar{ℚ}_p}` is nontrivial** (the class of `1 + p`). -/
theorem oxMuBar_nontrivial : Nontrivial (OxMuBar p) :=
  ⟨⟨QuotientGroup.mk (onePlusP p), 1, fun h =>
    onePlusP_not_torsion p ((QuotientGroup.eq_one_iff _).mp h)⟩⟩

/-- **`O^{×μ}(G_K)` is nontrivial** for a finite `K/ℚ_p` (transport along the Kummer isomorphism
`kumUnitsGen`, local class field theory). -/
theorem oxMuG_nontrivial (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] :
    Nontrivial (OxMuG (PAdicGalois.GK p K)) :=
  haveI := oxMuBar_nontrivial p
  (kumUnitsGen K).injective.nontrivial

end Nontrivial

/-! ### `F⊢×μ_△(n,mD⊢_△)` and the Kummer isomorphisms (IUT III, Thm. 1.5 (iii)) -/

variable {D : InitialThetaData.{0}}

attribute [local instance] finiteDimensional_Lv_rigid

variable (D) in
/-- **The constituent at `v ∈ V^non` of `F⊢×μ_△(n,mD⊢_△)`**: the algorithm `fmuAlg` at `G_v`.
The same for every vertex (**by construction**: `n,mD⊢_△` is the tautological `D⊢`-prime-strip,
see `TriIso`). -/
abbrev fmuTri (v : Vnon D) : GMObj := fmuAlg (Gv D v)

instance (v : Vnon D) : Nontrivial (OxMuG (Gv D v)) := oxMuG_nontrivial (pv D v) (Lv D v)

/-- **The Kummer isomorphism `n,mF⊢×μ_△ ⥲ F⊢×μ_△(n,mD⊢_△)` at `v ∈ V^non`** (IUT III, Thm. 1.5
(iii), last sentence; IUT II, Cor. 4.6 (i), (ii), unit portions): the identity on `G_v` and WP-K's
`kumUnits v` on `O^{×μ}`. Equivariance is `kumUnits_smul`. -/
def kumTri (v : Vnon D) : (fmuModel D v).Iso (fmuTri D v) :=
  ⟨ContinuousMulEquiv.refl _, kumUnits v, fun g a => kumUnits_smul v g a⟩

/-- **The poly-isomorphism of `F⊢×μ_△(D⊢_△)` induced by an isomorphism `c` of `D⊢_△`**
(`V^non`-part; IUT III, Thm. 1.5 (iii), second line of the display): the maps `fmuMap σ` for the
families `σ` of automorphisms of the `G_v` that represent `c`. -/
def fmuInduced (c : TriIso D) : Set (∀ v, (fmuTri D v).Iso (fmuTri D v)) :=
  {φ | ∃ σ : ∀ v, Gv D v ≃ₜ* Gv D v,
    (∀ v, CatIsom.mk (OrbitObj.equivOfIso (σ v)) = c v) ∧ ∀ v, φ v = fmuMap (σ v)}

/-- Every isomorphism of `D⊢_△` comes from automorphisms of the `G_v` ([Mzk2], Prop. 3.2). -/
lemma exists_rep (c : TriIso D) :
    ∃ σ : ∀ v, Gv D v ≃ₜ* Gv D v, ∀ v, CatIsom.mk (OrbitObj.equivOfIso (σ v)) = c v := by
  have hc : ∀ v, ∃ σ : Gv D v ≃ₜ* Gv D v, CatIsom.mk (OrbitObj.equivOfIso σ) = c v := by
    intro v
    obtain ⟨e, he⟩ := CatIsom.mk_surjective (c v)
    obtain ⟨σ, ⟨i⟩⟩ := orbitEquivRecon_of_profinite (G₁ := Gv D v) (G₂ := Gv D v) e
    exact ⟨σ, (CatIsom.mk_eq_mk.2 ⟨i⟩).symm.trans he⟩
  choose σ hσ using hc
  exact ⟨σ, hσ⟩

/-- **Every isomorphism of `D⊢_△` induces a nonempty poly-isomorphism of `F⊢×μ_△(D⊢_△)`.** -/
theorem fmuInduced_nonempty (c : TriIso D) : (fmuInduced c).Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_rep c
  exact ⟨fun v => fmuMap (σ v), σ, hσ, fun _ => rfl⟩

/-- **IUT III, Thm. 1.5 (iii): the induced poly-isomorphisms of `F⊢×μ_△(D⊢_△)` are not full**
("the poly-isomorphisms of `F⊢×μ`-prime-strips of the second line of the display are not full
[cf. [IUTchII], Remark 1.8.1]"; `V^non`-part). The automorphism `(id, u ↦ u⁻¹)` at every
`v ∈ V^non` is induced by no isomorphism of `D⊢_△`. Proved from `fmuMap_ne_fmuInv` and the
nontriviality of `O^{×μ}(G_v)` (`oxMuG_nontrivial`). -/
theorem fmuInduced_not_full :
    ∃ φ : ∀ v, (fmuTri D v).Iso (fmuTri D v), ∀ c : TriIso D, φ ∉ fmuInduced c := by
  refine ⟨fun _ => fmuInv, fun c ⟨σ, _, hφ⟩ => ?_⟩
  obtain ⟨v⟩ := exists_vnon D
  exact fmuMap_ne_fmuInv (σ v) (hφ v).symm

/-! ### The horizontal arrows through the Kummer isomorphisms (IUT III, Thm. 3.11 (iii)(a)) -/

/-- **The Kummer transport of the unit portion of an element `L` of a horizontal arrow**: the
automorphism `kumTri ∘ unitIso L ∘ kumTri⁻¹` of `F⊢×μ_△(D⊢_△)` at every `v ∈ V^non`. -/
def kumConj {C : NNRealˣ} (L : (thetaPilotData D C).SIso (qPilotData D)) (v : Vnon D) :
    (fmuTri D v).Iso (fmuTri D v) :=
  (kumTri v).symm.trans ((unitIso L v).trans (kumTri v))

/-- The Kummer transport of an automorphism of `fmuTri` back to `fmuModel`. -/
def kumConjInv (φ : ∀ v, (fmuTri D v).Iso (fmuTri D v)) (v : Vnon D) :
    (fmuModel D v).Iso (fmuModel D v) :=
  (kumTri v).trans ((φ v).trans (kumTri v).symm)

lemma kumConj_of_unitIso {C : NNRealˣ} (L : (thetaPilotData D C).SIso (qPilotData D))
    (φ : ∀ v, (fmuTri D v).Iso (fmuTri D v)) (h : ∀ v, unitIso L v = kumConjInv φ v)
    (v : Vnon D) : kumConj L v = φ v := by
  apply GMObj.Iso.ext
  · intro g
    change (kumTri v).G ((unitIso L v).G ((kumTri v).G.symm g)) = (φ v).G g
    rw [h v]
    change (kumTri v).G ((kumTri v).G.symm ((φ v).G ((kumTri v).G ((kumTri v).G.symm g)))) =
      (φ v).G g
    simp only [ContinuousMulEquiv.apply_symm_apply]
  · intro a
    change (kumTri v).M ((unitIso L v).M ((kumTri v).M.symm a)) = (φ v).M a
    rw [h v]
    change (kumTri v).M ((kumTri v).M.symm ((φ v).M ((kumTri v).M ((kumTri v).M.symm a)))) =
      (φ v).M a
    simp only [MulEquiv.apply_symm_apply]

/-- **IUT III, Thm. 3.11 (iii)(a)** (`V^non`): relative to the Kummer isomorphisms
`n,mF⊢×μ_△ ⥲ F⊢×μ_△(n,∘D⊢_△)` (`kumTri`), the full poly-isomorphism of
`F⊢×μ_△(n,∘D⊢_△) ⥲ F⊢×μ_△(n+1,∘D⊢_△)` is **exactly** the poly-isomorphism induced by the
horizontal arrow `n,m → n+1,m` on the unit portions. **Both sides are full**: the content is WP-T's
`unitIso_surjective` (IUT II, Cor. 4.10 (iv)) and the fact that `kumTri` is an isomorphism of
`G ↷ M` data. -/
theorem kumConj_image (a : ℤ × ℤ) : kumConj '' horiz D a = Set.univ := by
  refine Set.eq_univ_of_forall fun φ => ?_
  obtain ⟨L, hL, hLμ⟩ := unitIso_surjective (D := D) 1 (kumConjInv φ)
  exact ⟨L, hL, funext fun v => kumConj_of_unitIso L φ hLμ v⟩

/-- **The Kummer transport of `L` lies over `horizVdash L`**: its `G_v`-part is the `D`-link
`dLink L v` (the Kummer isomorphisms are the identity on `G_v`). -/
theorem kumConj_dLink {C : NNRealˣ} (L : (thetaPilotData D C).SIso (qPilotData D)) (v : Vnon D)
    (g : Gv D v) : (kumConj L v).G g = dLink L v g :=
  rfl

/-- **IUT III, Thm. 1.5 (iii), compatibility of the Kummer isomorphisms with the poly-isomorphisms
of (ii)** (`V^non`): for every isomorphism `c` of `D⊢_△`, every member of the induced
poly-isomorphism `fmuInduced c` of `F⊢×μ_△(D⊢_△)` is the Kummer transport of the unit portion of
an element `L` of the horizontal arrow that lies over `c` (`horizVdash L = c`). The element is
WP-T's `ofUnits` at the unit portions `kumConjInv φ`. Proved from
`unitIso_surjective`, i.e. from the fullness of the horizontal arrow
(`horiz D 1 = thetaLink D 1 = Set.univ`). -/
theorem fmuInduced_subset_kumConj (a : ℤ × ℤ) (c : TriIso D) :
    fmuInduced c ⊆ {φ | ∃ L ∈ horiz D a, horizVdash L = c ∧ kumConj L = φ} := by
  rintro φ ⟨σ, hσ, hφ⟩
  obtain ⟨L, hL, hLμ⟩ := unitIso_surjective (D := D) 1 (kumConjInv φ)
  refine ⟨L, hL, funext fun v => ?_, funext fun v => kumConj_of_unitIso L φ hLμ v⟩
  have hG : dLink L v = σ v := by
    refine ContinuousMulEquiv.ext fun g => ?_
    change (unitIso L v).G g = σ v g
    rw [hLμ v]
    change (φ v).G g = σ v g
    rw [hφ v]
    rfl
  unfold horizVdash
  rw [hG]
  exact hσ v

/-- **IUT III, Theorem 3.11 (iii)(a), in part** (`V^non`-level of the `F^{⊢×μ}`-prime-strips),
for the horizontal arrow `a → (a.1 + 1, a.2)`. There are three conjuncts:

* relative to the Kummer isomorphisms `kumTri`, the unit portions of the elements of the arrow are
  exactly the full poly-isomorphism of `F⊢×μ_△(D⊢_△)` (`kumConj_image`; **both sides are full**);
* every member of the poly-isomorphism `fmuInduced c` induced by an isomorphism `c` of `D⊢_△` is
  realised by an element of the arrow lying over `c` (`fmuInduced_subset_kumConj`);
* these induced poly-isomorphisms are not full (`fmuInduced_not_full`, IUT III, Thm. 1.5 (iii)).

Not covered: `V^arc`, the `×μ`-Kummer structures, and the `F^{⊩▶×μ}`-strips of a Hodge theater
(WP-T's strips are built from `D`). -/
theorem thm311_iii_a (a : ℤ × ℤ) :
    kumConj '' horiz D a = Set.univ ∧
      (∀ c : TriIso D, fmuInduced c ⊆ {φ | ∃ L ∈ horiz D a, horizVdash L = c ∧ kumConj L = φ}) ∧
      ∃ φ : ∀ v, (fmuTri D v).Iso (fmuTri D v), ∀ c : TriIso D, φ ∉ fmuInduced c :=
  ⟨kumConj_image a, fmuInduced_subset_kumConj a, fmuInduced_not_full⟩

/-! ### Automorphisms of the `q`-pilot strip (IUT III, Thm. 2.2 (i), second arrow) -/

/-- **The unit portion of an automorphism `f` of the `q`-pilot `F^{⊩▶×μ}`-prime-strip** at
`v ∈ V^non`: the induced automorphism of the `F^{⊢×μ}`-constituent `G_v ↷ O^{×μ}` (`unitPart`).
This is the map `Aut_{F⊩▶×μ}(−) → Aut_{F⊢×μ}(−)` of IUT III, Thm. 2.2 (i) (IUT II, Def. 4.9 (vii),
(viii)), at `v`. -/
def unitIsoQ (f : (qPilotData D).SIso (qPilotData D)) (v : Vnon D) :
    (fmuModel D v).Iso (fmuModel D v) :=
  ⟨(f.strip.1 v).G, unitPart (A := OBlackV D v) (U := OxMuBar (pv D v)) (A' := OBlackV D v)
    (U' := OxMuBar (pv D v)) (f.strip.1 v).M,
    fun g u => congrArg Prod.snd ((f.strip.1 v).equivariant g ((1 : OBlackV D v), u))⟩

variable (D) in
/-- **The automorphism of the `q`-pilot strip with prescribed unit portions** `μ`: `μ v` on
`G_v ↷ O^{×μ}`, the identity on `O^▶`, on the global data and at `V^arc`, scale `1`. The
`ρ_v`-compatibility at `V^non` is the rigidity `blackMap_auto` (WP-T). -/
def qAutOfUnits (μ : ∀ v, (fmuModel D v).Iso (fmuModel D v)) :
    (qPilotData D).SIso (qPilotData D) where
  glob := (FRlfBlackData.SIso.refl (qPilotData D)).glob
  strip := ⟨fun v => ⟨(μ v).G, MulEquiv.prodCongr (MulEquiv.refl _) (μ v).M,
      fun g m => Prod.ext rfl ((μ v).equivariant g m.2)⟩, fun _ => GMObj.Iso.refl _⟩
  scale := 1
  rhoNon v x := by
    rw [Units.val_one, phiScale_one]
    exact blackMap_auto v _ _
  rhoArc _ x := by
    rw [Units.val_one, phiScale_one]
    exact blackArcMap_refl _ _

/-- **IUT III, Thm. 2.2 (i), surjectivity of the second arrow, for the `q`-pilot strip**
(`V^non`): every family of automorphisms of the `F^{⊢×μ}`-constituents is the unit portion of an
automorphism of the `F^{⊩▶×μ}`-prime-strip `qPilotData D` (`F^{⊩▶×μ}_mod`, `≅ ‡F^{⊩▶×μ}_△` by
IUT II, Cor. 4.10 (i)). Proved (`qAutOfUnits`). The paper states this for `F⊩▶×μ_env(†D_>)`,
`†F⊩▶×μ_env`, which are not constructed; and the first arrow `Aut_{F⊩} → Aut_{F⊩▶×μ}` needs the
`F^⊩`-prime-strips of a Hodge theater (not done). -/
theorem unitIsoQ_surjective (μ : ∀ v, (fmuModel D v).Iso (fmuModel D v)) :
    ∃ f : (qPilotData D).SIso (qPilotData D), ∀ v, unitIsoQ f v = μ v :=
  ⟨qAutOfUnits D μ, fun _ => GMObj.Iso.ext (fun _ => rfl) (fun _ => rfl)⟩

/-- **The second arrow of IUT III, Thm. 2.2 (i), through the Kummer isomorphisms** (`V^non`):
the Kummer transports of the unit portions of the automorphisms of the `q`-pilot strip are all
automorphisms of `F⊢×μ_△(D⊢_△)` ("compatible with the Kummer isomorphisms of […] Theorem 1.5,
(iii)"). From `unitIsoQ_surjective`. -/
theorem kumConjQ_surjective (φ : ∀ v, (fmuTri D v).Iso (fmuTri D v)) :
    ∃ f : (qPilotData D).SIso (qPilotData D),
      ∀ v, (kumTri v).symm.trans ((unitIsoQ f v).trans (kumTri v)) = φ v := by
  obtain ⟨f, hf⟩ := unitIsoQ_surjective (kumConjInv φ)
  refine ⟨f, fun v => ?_⟩
  rw [hf v]
  apply GMObj.Iso.ext
  · intro g
    change (kumTri v).G ((kumTri v).G.symm ((φ v).G ((kumTri v).G ((kumTri v).G.symm g)))) =
      (φ v).G g
    simp only [ContinuousMulEquiv.apply_symm_apply]
  · intro a
    change (kumTri v).M ((kumTri v).M.symm ((φ v).M ((kumTri v).M ((kumTri v).M.symm a)))) =
      (φ v).M a
    simp only [MulEquiv.apply_symm_apply]

/-! ### `F_mod` and the unit portions (IUT III, Thm. 3.11 (iii)(d), Rem. 2.3.2) -/

/-- **Insulation of `F_mod` from the unit portions** (IUT III, Rem. 2.3.2, cited in Thm. 3.11
(iii)(d); IUT III, Prop. 3.10 (ii)): if the Kummer class `s ∈ M^⊛_mod(†D^⊚)` is integral at every
place, then for **every** homomorphism `ι : F_mod^× → O^×_{\bar{ℚ}_p}` the image of the
underlying element of `F_mod^×` in `O^{×μ}_{\bar{ℚ}_p}` is trivial. So every automorphism of the
unit portion fixes it. Proved from WP-C2's `nonInterference`: such an element is a root of
unity. -/
theorem fmod_unit_insulated (A : DCircCat D) (s : Global.MmodKum D A)
    (hint : (∀ w : FinitePlace (HodgeTheater.Fmod D),
        ‖(Global.locMod D (Global.kumFmod A s : HodgeTheater.Fmod D)).1 w‖ ≤ 1) ∧
      ∀ w : InfinitePlace (HodgeTheater.Fmod D),
        ‖(Global.locMod D (Global.kumFmod A s : HodgeTheater.Fmod D)).2 w‖ ≤ 1)
    {p : ℕ} [Fact p.Prime] (ι : (HodgeTheater.Fmod D)ˣ →* unitsOneBar p)
    (φ : OxMuBar p ≃* OxMuBar p) :
    (QuotientGroup.mk (ι (Global.kumFmod A s)) : OxMuBar p) = 1 ∧
      φ (QuotientGroup.mk (ι (Global.kumFmod A s))) =
        QuotientGroup.mk (ι (Global.kumFmod A s)) := by
  obtain ⟨n, hn, hxn⟩ := (Global.nonInterference A s).mp hint
  have h1 : (QuotientGroup.mk (ι (Global.kumFmod A s)) : OxMuBar p) = 1 := by
    rw [QuotientGroup.eq_one_iff, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    refine ⟨n, hn, ?_⟩
    rw [← map_pow]
    have : Global.kumFmod A s ^ n = 1 := Units.ext (by simpa using hxn)
    rw [this, map_one]
  exact ⟨h1, by rw [h1, map_one]⟩

end Iut.Multiradial.Kummer

end
