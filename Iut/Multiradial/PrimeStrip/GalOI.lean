/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.GalFibreSurjEquiv
import TemperedFundamentalGroups.Andre.OrbGaloisOI

/-!
# The change of base point with tfg's open-immersion class `galOI` (WP-GALOI)

WP-GFS2 (`PrimeStrip/GalFibreCounter.lean`) proved `GalFibreSurj` (surjectivity on fibres of
morphisms between objects of tfg's class `galO = galClassO O R A Ω Unit₁`) **false** given a
topological double cover: `galClassO` only asks the model map `j : Spec B → 𝒯` of the level to be
scheme-theoretically dominant, and the counterexample `H` has `j = Spec(R → R') ≫ j_T` of
degree `2` onto its image. tfg PR #4 (commit `1f3ea1c`, `Andre/OrbGaloisOI.lean`) adds the
subclass `galClassOI ≤ galClassO` (`galClassOI_le`) of the objects whose level has an **open
immersion** `j`, with (gal), (rig) inherited from `galClassO` and (dom)
(`isDominating_galClassOI`, from tfg's proved `Statement.StrongComponentASOI`), so that
`galoisLimitData_galOI` holds unconditionally (as `galoisLimitData_galO` does for `galO`).

This file moves the change of base point to `galOI = galClassOI O R A Ω Unit₁`:

* `exists_ptGal_seq_restrict`, `exists_ptGal_seq_extend` (**formal**, abstract): for classes
  `𝒢' ≤ 𝒢` with `𝒢'` dominating, a dominating sequence of pointed objects of `𝒢` gives one of
  `𝒢'` and conversely. So the countability input (`hctbl`, `PivCountable`, stated with `galO`)
  is **equivalent** to its `galOI` form (`hctblOI_iff`); it is kept with `galO`.
* `isRigidTo_galClassOI`, `nonempty_fibre_galClassOI` (proved: restriction of the `galClassO`
  results of `PrimeStrip/BasePoint.lean` along `galClassOI_le`);
* **`GalFibreSurjOI`** (a statement, see below; since WP-GFSOI proved from `ModelFibreTransOI`):
  surjectivity on fibres of morphisms between objects of `galOI`;
  `galFibreSurjOI_of_galFibreSurj` (formal restriction; the hypothesis is refuted by WP-GFS2, so
  this is only a comparison of statements);
* **`exists_tempFibre_isoOI`**: the change of base point from `GalFibreSurjOI` and the
  countability input (stated with `galO`), by iut's `GaloisLimit.exists_natIso` with tfg's
  `galoisLimitData_galOI`;
* `GalFibreTransOI`, `galFibreSurjOI_iff_lift`, `galFibreSurjOI_iff_trans`: the equivalent forms
  of WP-GFS for `galOI` (**formal**, as in `PrimeStrip/GalFibreSurjEquiv.lean`).

## Which group is `Π_v`?

tfg's `temperedPi1 O R A V hV` is the automorphism group `FibreAut (tempFibre O R A V hV)` of the
fibre functor on the **whole** category `TempObj O R A`. It does **not** depend on a class of
Galois objects. A class enters only through the hypotheses of the results about it
(`GaloisLimit.exists_natIso`, `GaloisLimit.exists_fibreAut_app_eq`, tfg's
`temperedPi1_hasONSChainO`, which is stated with `galO`). So moving `Phase1StripHyp` from `galO`
to `galOI` does not change `Π_v` (`TempPiv D v`): it is the same group, not merely an isomorphic
one; only the named hypothesis on fibre maps is restricted to `galOI`.

## Status of `GalFibreSurjOI`

**Reduced (WP-GFSOI) to a statement about models only.** `galFibreSurjOI_of_modelFibreTransOI`
(`PrimeStrip/GalFibreOIInd.lean`, proved, standard axioms) derives `GalFibreSurjOI` from
`ModelFibreTransOI` (`PrimeStrip/GalFibreOI.lean`): for every morphism `f : G ⟶ H` of objects of
`galOI`, the automorphisms `(γ, e)` of the level and model of `G` over `f` (`γ ∘ f.φ = f.φ`,
`j ≫ e = Spec γ ≫ j`, `e ≫ f.ψ = f.ψ`) act transitively on the connected components of every
fibre of the special fibre map `f.ψ_s : Z_G → Z_H`. The covering-space part is general topology
(`PrimeStrip/GalFibreTop.lean`, a clopen argument in `Z_G ×_{Z_H} P_H`), the induced levels are
handled in `PrimeStrip/GalFibreOIInd.lean` (copy maps, lifting geometric points, surjectivity of
the model map onto a copy). `ModelFibreTransOI` is **proved for trivial `A`** (WP-MFT,
`modelFibreTransOI_of_classical`) from the two named statements `SteinGaloisFibreTrans`,
`SemistableNormal` (`SemistableNormal` proved, #146); for general `A` it is only a hypothesis.
Expected true (Zariski's
connectedness theorem for the quotient of the model of `G` by the automorphisms over `B_H`,
mapping birationally to the normal model of `H`; quotients by finite groups), **not a verbatim
published statement**; see `PivModelFibreTrans` (`PrimeStrip/PivModelFibreTrans.lean`).

The steps of the former proof route (recorded by WP-GALOI) are now formalised: (1) the model map
hits the whole copy (`GalFibreInd.inc_mem_range_ψ`), (2) geometric points lift on copies in the
image (`GalFibreInd.exists_lift_of_copy`), (3) the comparison of the Galois action on lifts with
the deck action is `GalFibreTop.exists_eq_of_trans`, given `ModelFibreTrans`.

Classical source for the statement itself: [Andre] = Y. André, *Period mappings and differential
equations. From ℂ to ℂ_p*, MSJ Memoirs 12 (2003), Ch. III (Galois theory of tempered coverings);
**not in `references/`, not checked line by line**, and tfg's category `TempObj` is not compared
with André's. The WP-GFS2 counterexample does **not** apply to `galOI` (`not_galOI_coverTateObj`,
`PrimeStrip/GalOICounter.lean`, proved). Equivalent forms (formal): `galFibreSurjOI_iff_lift`,
`galFibreSurjOI_iff_trans`.
-/

universe u v w

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.GaloisLimit

set_option linter.unusedSectionVars false

namespace Iut

namespace Multiradial

namespace PrimeStrip

/-! ### Dominating sequences for a smaller dominating class -/

namespace GaloisLimit

variable {C : Type u} [Category.{v} C] {Φ : C ⥤ Type w} {𝒢 𝒢' : ObjectProperty C}

/-- **A dominating sequence for a smaller dominating class** (formal). If `𝒢' ≤ 𝒢`, `𝒢'` has
(dom), and a sequence of pointed objects of `𝒢` dominates all pointed objects of `𝒢`, then some
sequence of pointed objects of `𝒢'` dominates all pointed objects of `𝒢'`: dominate each `s n` by
a pointed object of `𝒢'`. -/
theorem exists_ptGal_seq_restrict (hle : ∀ G, 𝒢' G → 𝒢 G) (hdom' : IsDominating Φ 𝒢')
    (hctbl : ∃ s : ℕ → PtGal Φ 𝒢, ∀ q, ∃ n, Nonempty (s n ⟶ q)) :
    ∃ s : ℕ → PtGal Φ 𝒢', ∀ q, ∃ n, Nonempty (s n ⟶ q) := by
  obtain ⟨s, hs⟩ := hctbl
  choose G hG g f hf using fun n =>
    hdom' 1 fun _ => (⟨(s n).G, (s n).g⟩ : Σ X : C, Φ.obj X)
  refine ⟨fun n => ⟨G n, hG n, g n⟩, fun q => ?_⟩
  obtain ⟨n, ⟨h⟩⟩ := hs ⟨q.G, hle _ q.mem, q.g⟩
  obtain ⟨⟨a, ha⟩, hag⟩ := h.2
  refine ⟨n, ⟨show PtHom _ _ from ⟨Φ.map (f n 0 ≫ a), ⟨_, rfl⟩, ?_⟩⟩⟩
  change Φ.map (f n 0 ≫ a) (g n) = q.g
  rw [Functor.map_comp_apply, hf n 0, ha]
  exact hag

/-- **A dominating sequence for a larger class** (formal). If `𝒢' ≤ 𝒢`, `𝒢'` has (dom), and a
sequence of pointed objects of `𝒢'` dominates all pointed objects of `𝒢'`, then the same sequence
(as pointed objects of `𝒢`) dominates all pointed objects of `𝒢`: dominate each `q` by a pointed
object of `𝒢'`. -/
theorem exists_ptGal_seq_extend (hle : ∀ G, 𝒢' G → 𝒢 G) (hdom' : IsDominating Φ 𝒢')
    (hctbl : ∃ s : ℕ → PtGal Φ 𝒢', ∀ q, ∃ n, Nonempty (s n ⟶ q)) :
    ∃ s : ℕ → PtGal Φ 𝒢, ∀ q, ∃ n, Nonempty (s n ⟶ q) := by
  obtain ⟨s, hs⟩ := hctbl
  refine ⟨fun n => ⟨(s n).G, hle _ (s n).mem, (s n).g⟩, fun q => ?_⟩
  obtain ⟨G, hG, g, f, hf⟩ := hdom' 1 fun _ => (⟨q.G, q.g⟩ : Σ X : C, Φ.obj X)
  obtain ⟨n, ⟨h⟩⟩ := hs ⟨G, hG, g⟩
  obtain ⟨⟨a, ha⟩, hag⟩ := h.2
  refine ⟨n, ⟨show PtHom _ _ from ⟨Φ.map (a ≫ f 0), ⟨_, rfl⟩, ?_⟩⟩⟩
  change Φ.map (a ≫ f 0) (s n).g = q.g
  rw [Functor.map_comp_apply, ha, hag]
  exact hf 0

end GaloisLimit

/-! ### Cross-rigidity and nonempty fibres for `galClassOI` -/

section Class

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (V' : ValuationSubring Ω) (hV' : V'.comap (algebraMap K Ω) = O)
  (A₁ : Type u) [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R]

/-- **Cross-rigidity for `galClassOI`** (restriction of `isRigidTo_galClassO` along
`galClassOI_le`). -/
theorem isRigidTo_galClassOI :
    GaloisLimit.IsRigidTo (tempFibre O R A V hV) (tempFibre O R A V' hV')
      (galClassOI O R A Ω A₁) := fun X hX =>
  isRigidTo_galClassO V hV V' hV' A₁ X (galClassOI_le O R A Ω A₁ hX)

/-- **The fibres of the objects of `galClassOI` are nonempty** (restriction of
`nonempty_fibre_galClassO`). -/
theorem nonempty_fibre_galClassOI :
    ∀ G, galClassOI O R A Ω A₁ G → Nonempty ((tempFibre O R A V hV).obj G) := fun X hX =>
  nonempty_fibre_galClassO V hV A₁ X (galClassOI_le O R A Ω A₁ hX)

end Class

/-! ### The change of base point with `galOI` -/

section Change

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Finite A]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (V' : ValuationSubring Ω) (hV' : V'.comap (algebraMap K Ω) = O)
  (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)

include hp hR in
/-- **The countability input for `galOI` from the one for `galO`** (formal:
`exists_ptGal_seq_restrict` with tfg's (dom) for `galOI`). -/
theorem hctblOI_of_hctbl
    (hctbl : ∃ s : ℕ → PtGal (tempFibre O R A V hV) (galO O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q)) :
    ∃ s : ℕ → PtGal (tempFibre O R A V hV) (galOI O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q) :=
  GaloisLimit.exists_ptGal_seq_restrict (fun _ hG => galClassOI_le O R A Ω _ hG)
    (galoisLimitData_galOI V hV hp hR).2.1 hctbl

include hp hR in
/-- **The countability input for `galO` and for `galOI` are equivalent** (formal:
`exists_ptGal_seq_restrict`, `exists_ptGal_seq_extend` with tfg's (dom) for `galOI`). -/
theorem hctblOI_iff :
    (∃ s : ℕ → PtGal (tempFibre O R A V hV) (galO O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q)) ↔
      ∃ s : ℕ → PtGal (tempFibre O R A V hV) (galOI O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q) :=
  ⟨hctblOI_of_hctbl V hV hp hR,
    GaloisLimit.exists_ptGal_seq_extend (fun _ hG => galClassOI_le O R A Ω _ hG)
      (galoisLimitData_galOI V hV hp hR).2.1⟩

variable (O R A Ω) in
/-- **Surjectivity on fibres of morphisms between orbifold Galois objects with an open-immersion
model map** (tfg's `galOI`), at every base point. The corrected form of `GalFibreSurj` (which is
about `galO` and is false given a topological double cover, WP-GFS2). Since WP-GFSOI **proved
from the named input `ModelFibreTransOI`** (`galFibreSurjOI_of_modelFibreTransOI`,
`PrimeStrip/GalFibreOIInd.lean`), a statement about models only; no longer a named debt itself.
Classically: morphisms between connected tempered coverings are surjective on fibres ([Andre]
Ch. III, not in `references/`, not checked line by line; not verbatim for tfg's category). -/
def GalFibreSurjOI : Prop :=
  ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O) (G H : TempObj O R A),
    galOI O R A Ω G → galOI O R A Ω H → ∀ f : G ⟶ H,
      Function.Surjective ((tempFibre O R A V hV).map f)

/-- `GalFibreSurj` (for `galO`) implies `GalFibreSurjOI` (formal restriction along
`galClassOI_le`). Only a comparison of the two statements: `GalFibreSurj` is false given a
topological double cover (WP-GFS2). -/
theorem galFibreSurjOI_of_galFibreSurj (h : GalFibreSurj O R A Ω) : GalFibreSurjOI O R A Ω :=
  fun V hV G H hG hH f =>
    h V hV G H (galClassOI_le O R A Ω _ hG) (galClassOI_le O R A Ω _ hH) f

include hp hR in
/-- **Change of base point with `galOI`**: given `GalFibreSurjOI` and the countability input
(stated with `galO`, equivalent to its `galOI` form by `hctblOI_iff`), the tempered fibre functors
at `V` and `V'` are isomorphic. Proof: `GaloisLimit.exists_natIso` with tfg's
`galoisLimitData_galOI`, `isRigidTo_galClassOI`, `nonempty_fibre_galClassOI`,
`hctblOI_of_hctbl`. -/
theorem exists_tempFibre_isoOI
    (hctbl : ∃ s : ℕ → PtGal (tempFibre O R A V hV) (galO O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q))
    (hsurj : GalFibreSurjOI O R A Ω) :
    Nonempty (tempFibre O R A V hV ≅ tempFibre O R A V' hV') :=
  GaloisLimit.exists_natIso (galoisLimitData_galOI V hV hp hR).2.1
    (galoisLimitData_galOI V' hV' hp hR).1 (galoisLimitData_galOI V' hV' hp hR).2.1
    (isRigidTo_galClassOI V hV V' hV' _) (isRigidTo_galClassOI V' hV' V hV _)
    (nonempty_fibre_galClassOI V hV _) (nonempty_fibre_galClassOI V' hV' _) (hsurj V' hV')
    (hctblOI_of_hctbl V hV hp hR hctbl)

/-! ### Equivalent forms of `GalFibreSurjOI` (as `PrimeStrip/GalFibreSurjEquiv.lean`) -/

variable (O R A Ω) in
/-- **Transitivity of the tempered fundamental group on the fibres of the objects of `galOI`**, at
every base point. Equivalent to `GalFibreSurjOI` given the countability input at every base point
(`galFibreSurjOI_iff_trans`). Not proved. -/
def GalFibreTransOI : Prop :=
  ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O) (H : TempObj O R A),
    galOI O R A Ω H → ∀ y y' : (tempFibre O R A V hV).obj H,
      ∃ α : temperedPi1 O R A V hV, α.app H y = y'

/-- **`GalFibreSurjOI` as lifting of automorphisms** (formal, from tfg's (gal), (rig) for
`galClassOI` and nonempty fibres). -/
theorem galFibreSurjOI_iff_lift :
    GalFibreSurjOI O R A Ω ↔
      ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O) (G H : TempObj O R A),
        galOI O R A Ω G → galOI O R A Ω H → ∀ (f : G ⟶ H) (σ : H ≅ H), ∃ τ : G ≅ G,
          (tempFibre O R A V hV).map (τ.hom ≫ f) = (tempFibre O R A V hV).map (f ≫ σ.hom) := by
  refine forall_congr' fun V => forall_congr' fun hV => forall_congr' fun G =>
    forall_congr' fun H => forall_congr' fun hG => forall_congr' fun hH => forall_congr' fun f =>
      ?_
  exact GaloisLimit.surjective_map_iff_lift (isGaloisClass_galClassOI V hV _)
    (isRigid_galClassOI V hV _) hG hH (nonempty_fibre_galClassOI V hV _ G hG) f

/-- **Transitivity implies `GalFibreSurjOI`** (formal). -/
theorem galFibreSurjOI_of_trans (h : GalFibreTransOI O R A Ω) : GalFibreSurjOI O R A Ω :=
  fun V hV G H hG hH f =>
    GaloisLimit.surjective_map_of_transitive f (nonempty_fibre_galClassOI V hV _ G hG)
      (h V hV H hH)

/-- **`GalFibreSurjOI` implies transitivity**, given the countability input at every base point
(iut's `exists_fibreAut_app_eq` with tfg's `galoisLimitData_galOI`). -/
theorem galFibreTransOI_of_galFibreSurjOI
    (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)
    (hctbl : ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O),
      ∃ s : ℕ → PtGal (tempFibre O R A V hV) (galO O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q))
    (h : GalFibreSurjOI O R A Ω) : GalFibreTransOI O R A Ω := by
  intro V hV H hH y y'
  obtain ⟨hgal, hdom, hrig⟩ := galoisLimitData_galOI (R := R) (A := A) V hV hp hR
  exact GaloisLimit.exists_fibreAut_app_eq hgal hdom hrig (nonempty_fibre_galClassOI V hV _)
    (h V hV) (hctblOI_of_hctbl V hV hp hR (hctbl V hV)) ⟨H, hH, y⟩ y'

/-- **`GalFibreSurjOI` iff transitivity of `temperedPi1` on the fibres of `galOI`**, given the
countability input at every base point (formal). -/
theorem galFibreSurjOI_iff_trans
    (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)
    (hctbl : ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O),
      ∃ s : ℕ → PtGal (tempFibre O R A V hV) (galO O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q)) :
    GalFibreSurjOI O R A Ω ↔ GalFibreTransOI O R A Ω :=
  ⟨galFibreTransOI_of_galFibreSurjOI hp hR hctbl, galFibreSurjOI_of_trans⟩

end Change

end PrimeStrip

end Multiradial

end Iut
