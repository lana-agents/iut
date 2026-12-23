/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.PiToGGood
import Iut.Multiradial.PrimeStrip.PivTemp

/-!
# Reductions of the T6 debts at `V^bad`: H3 and `PivCountable` (MR20, MR18)

At `v ∈ V^bad`, `Π_v` is the tempered fundamental group of `X̲_v` (`PrimeStrip/Local.lean`).
Two debts remain there: H3 (`PiToGQuotient D v`, `Π_v ↠ G_v` a quotient map) and the countability
input `PivCountable D v` of `PrimeStrip/PivTemp.lean`. This file reduces each one to a smaller
statement. Neither statement is proved here.

**H3.** `Π_v` is not compact, so the argument of `PrimeStrip/PiToGGood.lean` does not apply.
H3 follows from a **compact lift**:

* `quotient_of_compact_lift`: let `f : G →* H` be continuous with `H` Hausdorff, and let
  `φ : P →* G` be continuous with `P` compact and `f ∘ φ` surjective. Then `f` is surjective and
  maps open subgroups to open subgroups. The image of `U` contains the image of `φ⁻¹(U)`, which
  is open by `isOpen_map_of_compactSpace`;
* **`piToGQuotient_of_compact_lift`**: `PiToGQuotient D v` from a compact group `P` with a
  continuous `P →* Π_v` whose composite with `Π_v → G_v` is surjective.

In tfg the compact lift is the decomposition group `D_A` of a place `A` over a `K_v`-rational
point (`Kummer.galA`, `Kummer.piToGk_galA_surjective`). This needs the base point `V ≤ A`.
iut's `Π_v` is taken at the base point `AffineOrbifold.V`, an arbitrary extension of the valuation
of `K_v` to `Ω`. The decomposition group of that `V` need not map onto `G_v`: its image can be a
closed subgroup that is not open. What is missing:

1. a change of base point for tfg's tempered fibre functors, from `AffineOrbifold.V` to some
   `V' ≤ A`;
2. ~~the orbifold case of `Kummer.galA`~~: not needed. `X̲_v` is a curve (`± = false`,
   `Xv_pm`), so its Galois presentation has `H_L = H` by definition (`DGv_HL`).

`PrimeStrip/PivBadH3.lean` builds the compact lift from the change of base point of
`PrimeStrip/BasePoint.lean` and reduces H3 at `V^bad` to `PivCountable D v` together with
`PivGalSurj D v` (`piToGQuotient_of_pivCountable`; the rational point is proved, `pivRatPoint`).

**`PivCountable`.** By the Galois property, a dominating sequence of *pointed Galois objects*
follows from a sequence of *pointed objects* in which every Galois object receives a morphism
from some member:

* `GaloisLimit.exists_ptGal_seq_of_cofinal` (formal; it uses (gal) and (dom));
* `tempHctbl_of_cofinal`: the hypothesis `hctbl` of `temperedPi1_hasONSChainO` from such a
  sequence of tempered objects;
* **`tempCountable_of_cofinal`**, **`pivCountable_of_cofinal`**.

What is missing is the cofinal sequence itself. It needs:

1. countably many finite étale covers of `X̲_v` up to domination. The geometric fundamental group
   is topologically finitely generated (curves-jacobian's
   `etaleFundamentalGroup_equiv_profiniteSurfaceGroup_of_isAlgClosed`, not yet compared with the
   genuine presentation), and `K_v` has only finitely many extensions of each degree;
2. countably many semistable models of each cover up to domination.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory NumberField TemperedFundamentalGroups Iut.Anabelian Iut.Frobenioid IsLocalRing

universe u v w

/-! ### H3 from a compact lift -/

/-- **Quotient maps from compact lifts.** Let `f : G →* H` be continuous with `H` Hausdorff,
and let `φ : P →* G` be continuous with `P` compact and `f ∘ φ` surjective. Then `f` is
surjective and maps open subgroups to open subgroups. -/
theorem quotient_of_compact_lift {G H P : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] (f : G →* H) (hf : Continuous f) (φ : P →* G)
    (hφ : Continuous φ) (hs : Function.Surjective (f.comp φ)) :
    Function.Surjective f ∧ ∀ U : Subgroup G, IsOpen (U : Set G) → IsOpen (U.map f : Set H) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hs h
    exact ⟨φ x, hx⟩
  · intro U hU
    have hc : Continuous (f.comp φ) := by
      rw [MonoidHom.coe_comp]
      exact hf.comp hφ
    have hU' : IsOpen ((U.comap φ : Subgroup P) : Set P) := by
      rw [Subgroup.coe_comap]
      exact hU.preimage hφ
    refine Subgroup.isOpen_mono ?_ (isOpen_map_of_compactSpace (f.comp φ) hc hs _ hU')
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨φ x, hx, rfl⟩

section Theta

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

-- H3 at `v ∈ V^bad`: the compact lift is built in `PrimeStrip/PivBadH3.lean`
-- (`piToGQuotient_of_pivCountable`) from `PivCountable` and `PivGalSurj`.
/-- **H3 from a compact lift**: `PiToGQuotient D v` holds as soon as some compact group maps
continuously to `Π_v` with surjective composite `P → Π_v → G_v`. -/
theorem piToGQuotient_of_compact_lift {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] (φ : P →* (Piv D v).carrier) (hφ : Continuous φ)
    (hs : Function.Surjective ((piToG D v).comp φ)) : PiToGQuotient D v :=
  quotient_of_compact_lift (piToG D v) (continuous_piToG D v) φ hφ hs

end Theta

/-! ### Dominating sequences of pointed Galois objects -/

namespace GaloisLimit

open TemperedFundamentalGroups.GaloisLimit

variable {C : Type u} [Category.{v} C] {Φ : C ⥤ Type w} {𝒢 : ObjectProperty C}

/-- **From cofinal pointed objects to dominating pointed Galois objects.** For a Galois class
`𝒢` with (gal) and (dom), take a sequence of pointed objects `(Y n, y n)` such that every object
of `𝒢` receives a morphism from some `Y n`. Then some sequence of pointed objects of `𝒢`
dominates all pointed objects of `𝒢`. Dominate `(Y n, y n)` by a pointed Galois object; the base
points are then aligned by an automorphism of the target. -/
theorem exists_ptGal_seq_of_cofinal (hgal : IsGaloisClass Φ 𝒢) (hdom : IsDominating Φ 𝒢)
    (Y : ℕ → Σ X : C, Φ.obj X) (hY : ∀ G, 𝒢 G → ∃ n, Nonempty ((Y n).1 ⟶ G)) :
    ∃ s : ℕ → PtGal Φ 𝒢, ∀ q, ∃ n, Nonempty (s n ⟶ q) := by
  choose G hG g f hf using fun n => hdom 1 fun _ => Y n
  refine ⟨fun n => ⟨G n, hG n, g n⟩, fun q => ?_⟩
  obtain ⟨n, ⟨h⟩⟩ := hY q.G q.mem
  obtain ⟨σ, hσ⟩ := hgal q.G q.mem (Φ.map (f n 0 ≫ h) (g n)) q.g
  refine ⟨n, ⟨show PtHom _ _ from ⟨Φ.map ((f n 0 ≫ h) ≫ σ.hom), ⟨_, rfl⟩, ?_⟩⟩⟩
  change Φ.map ((f n 0 ≫ h) ≫ σ.hom) (g n) = q.g
  rw [Functor.map_comp_apply, hσ]

end GaloisLimit

/-! ### The countability input from a cofinal sequence of tempered objects -/

section TemperedPi1

open TemperedFundamentalGroups.GaloisLimit

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Finite A]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)

include hp hR in
/-- **The hypothesis `hctbl` of `temperedPi1_hasONSChainO` from cofinal tempered objects**: a
sequence of pointed tempered objects such that every orbifold Galois object receives a morphism
from one of them. -/
theorem tempHctbl_of_cofinal (Y : ℕ → Σ X : TempObj O R A, (tempFibre O R A V hV).obj X)
    (hY : ∀ G, galO O R A Ω G → ∃ n, Nonempty ((Y n).1 ⟶ G)) :
    ∃ s : ℕ → PtGal (tempFibre O R A V hV) (galO O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q) :=
  GaloisLimit.exists_ptGal_seq_of_cofinal (galoisLimitData_galO V hV hp hR).1
    (galoisLimitData_galO V hV hp hR).2.1 Y hY

end TemperedPi1

section Generic

variable {k : Type u} [Field k] [CharZero k]
  [IsDiscreteValuationRing (canonicalValuationSubring k)]
  [IsAdicComplete (maximalIdeal (canonicalValuationSubring k)) (canonicalValuationSubring k)]
  [PerfectField (ResidueField (canonicalValuationSubring k))]
  (hp : ∃ p : ℕ, p.Prime ∧ (p : canonicalValuationSubring k) ∈ maximalIdeal _)

-- the decidability instances of `Iut.Anabelian.Model` (points of `E` need `DecidableEq k`)
attribute [local instance low] Classical.propDecidable

include hp in
/-- **`tempCountable` from cofinal tempered objects**: a sequence of pointed tempered objects of
the Galois presentation of `X` such that every orbifold Galois object receives a morphism from one
of them. -/
theorem tempCountable_of_cofinal (X : Orbicurve k)
    (Y : ℕ → Σ T : TempObj (canonicalValuationSubring k) (Genuine.orbifold X.E X.level X.M X.pm).R
        (Genuine.orbifold X.E X.level X.M X.pm).A,
      (tempFibre (canonicalValuationSubring k) (Genuine.orbifold X.E X.level X.M X.pm).R
        (Genuine.orbifold X.E X.level X.M X.pm).A
        ((Genuine.orbifold X.E X.level X.M X.pm).V (canonicalValuationSubring k))
        ((Genuine.orbifold X.E X.level X.M X.pm).V_comap (canonicalValuationSubring k))).obj T)
    (hY : ∀ G, galO (canonicalValuationSubring k) (Genuine.orbifold X.E X.level X.M X.pm).R
        (Genuine.orbifold X.E X.level X.M X.pm).A (Genuine.orbifold X.E X.level X.M X.pm).Ω G →
      ∃ n, Nonempty ((Y n).1 ⟶ G)) :
    tempCountable X :=
  tempHctbl_of_cofinal _ _ hp (genuineOrbifold_dim X.E X.level X.M X.pm) Y hY

end Generic

section Theta

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

attribute [local instance low] Classical.propDecidable

-- TODO(MR18): `PivCountable D v`. Build the cofinal sequence of `pivCountable_of_cofinal`. This
-- needs countably many finite étale covers of `X̲_v` up to domination (topological finite
-- generation of the geometric fundamental group, compared with the genuine presentation, and
-- finiteness of the extensions of `K_v` of bounded degree) and countably many semistable models
-- of each cover up to domination.
/-- **`PivCountable` from cofinal tempered objects**: a sequence of pointed tempered objects of
the Galois presentation of `X̲_v` such that every orbifold Galois object receives a morphism from
one of them. -/
theorem pivCountable_of_cofinal
    (Y : ℕ → Σ T : TempObj (canonicalValuationSubring (Kv D v))
        (Genuine.orbifold (Xv D v).E (Xv D v).level (Xv D v).M (Xv D v).pm).R
        (Genuine.orbifold (Xv D v).E (Xv D v).level (Xv D v).M (Xv D v).pm).A,
      (tempFibre (canonicalValuationSubring (Kv D v))
        (Genuine.orbifold (Xv D v).E (Xv D v).level (Xv D v).M (Xv D v).pm).R
        (Genuine.orbifold (Xv D v).E (Xv D v).level (Xv D v).M (Xv D v).pm).A
        ((Genuine.orbifold (Xv D v).E (Xv D v).level (Xv D v).M (Xv D v).pm).V
          (canonicalValuationSubring (Kv D v)))
        ((Genuine.orbifold (Xv D v).E (Xv D v).level (Xv D v).M (Xv D v).pm).V_comap
          (canonicalValuationSubring (Kv D v)))).obj T)
    (hY : ∀ G, galO (canonicalValuationSubring (Kv D v))
        (Genuine.orbifold (Xv D v).E (Xv D v).level (Xv D v).M (Xv D v).pm).R
        (Genuine.orbifold (Xv D v).E (Xv D v).level (Xv D v).M (Xv D v).pm).A
        (Genuine.orbifold (Xv D v).E (Xv D v).level (Xv D v).M (Xv D v).pm).Ω G →
      ∃ n, Nonempty ((Y n).1 ⟶ G)) :
    PivCountable D v :=
  tempCountable_of_cofinal (AdicCompletion.exists_prime_canonical (D.V.sectFin v).maximalIdeal)
    (Xv D v) Y hY

end Theta

end PrimeStrip

end Multiradial

end Iut
