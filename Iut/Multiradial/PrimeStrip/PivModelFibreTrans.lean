/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.GalFibreOIInd
import Iut.Multiradial.PrimeStrip.ModelFibreTransProof
import Iut.Multiradial.PrimeStrip.PivBadH3

/-!
# `PivGalSurj` from the transitivity on the fibres of model maps (WP-GFSOI)

`PivModelFibreTrans D v` is `ModelFibreTransOI` (`PrimeStrip/GalFibreOI.lean`) for the
presentation `DGv D v` of `X̲_v`. **`pivGalSurj_of_pivModelFibreTrans`** (proved): it implies
`PivGalSurj D v` (`GalFibreSurjOI` at `DGv D v`), by `galFibreSurjOI_of_modelFibreTransOI`
(`PrimeStrip/GalFibreOIInd.lean`). Since WP-GFSOI, `PivModelFibreTrans D v` replaces
`PivGalSurj D v` as a conjunct of `Phase1StripHyp` (`Input.lean`).

**Uses**: of `D` only through `K_v`, the presentation `DGv D v` of `X̲_v` and the field `Ω`.
-/


open CategoryTheory NumberField TemperedFundamentalGroups Iut.Anabelian Iut.Frobenioid
  Iut.Multiradial.PrimeStrip.GalFibreInd

namespace Iut.Multiradial.PrimeStrip

noncomputable section

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **Input: transitivity on the fibres of model maps** for tfg's class `galOI` of the
presentation of `X̲_v` (`ModelFibreTransOI`, `PrimeStrip/GalFibreOI.lean`). Named unproved
input and, since WP-GFSOI, a conjunct of `Phase1StripHyp` (it implies `PivGalSurj`,
`pivGalSurj_of_pivModelFibreTrans`). Expected true; it is a statement about models and special
fibres only. Argument on paper (not formalised): for `f : G ⟶ H` in `galOI` the model map
factors through the quotient of the model of `G` by the automorphisms over `B_H`, the map from
that quotient to the (normal, semistable) model of `H` is proper and birational on each copy,
hence has connected fibres (Zariski's connectedness theorem, EGA III₁ 4.3.1 / Hartshorne III
Cor. 11.4, not in `references/`, numbering to verify), and a finite group acts transitively on
the connected components of the preimage of a connected set under the quotient map. **Not a
verbatim published statement** (a combination of these results for tfg's models). **Possibly
false as formalised**: the argument is on paper only and is not checked against tfg's definitions
line by line. It needs: tfg's models are projective over `O` (`ModelCode`, proper in tfg) and
normal (semistable after a finite extension, `IsSemistableLevel`); `R`-automorphisms of `B_G`
over `B_H` extend to the model (the condition of `galClassO`/`galClassOI` that every semilinear
automorphism of `B₁` extends to the model) compatibly with `f.ψ` (both sides agree on the dense
open `Spec B_G`); and, the level of a `galOI` object being induced (a product
of copies of a connected level indexed by a finite group, tfg's `IndData`; untwisted here, the
orbifold group `A = H/H_L` of `DGv D v` being trivial since `H_L = H`, `DGv_HL`), that these
automorphisms permute the copies over a given copy of `B_H` transitively (any two `R`-embeddings
of a subextension into the connected Galois algebra `B₁` differ by an automorphism of `B₁`). -/
def PivModelFibreTrans : Prop :=
  ModelFibreTransOI (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
    (Genuine.Ω (Xv D v).E)

/-- **`PivGalSurj` from `PivModelFibreTrans`** (proved, `galFibreSurjOI_of_modelFibreTransOI`
at `DGv D v`). -/
theorem pivGalSurj_of_pivModelFibreTrans (h : PivModelFibreTrans D v) : PivGalSurj D v := by
  haveI : Algebra.Smooth (Kv D v) (DGv D v).R := Pi1.Orbifold.GaloisData.smooth_R _
  haveI : IsDomain (DGv D v).R := inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)
  exact galFibreSurjOI_of_modelFibreTransOI h

omit D v in
/-- `H ⧸ (H_L ∩ H)` is trivial when `H_L = H` (abstract groups). -/
lemma subsingleton_quotient_subgroupOf {G : Type*} [Group G] {H HL : Subgroup G} (h : HL = H) :
    Subsingleton (H ⧸ HL.subgroupOf H) := by
  subst h
  rw [Subgroup.subgroupOf_self]
  exact QuotientGroup.subsingleton_quotient_top

/-- The orbifold group `A = H/H_L` of `DGv D v` is trivial (`H_L = H`, `DGv_HL`). -/
instance subsingleton_DGv_A : Subsingleton (DGv D v).A :=
  subsingleton_quotient_subgroupOf (DGv_HL D v)

/-- `R → Ω` is injective for `DGv D v` (`R` is a subring of `Ω`). -/
lemma injective_algebraMap_DGv :
    Function.Injective (algebraMap (DGv D v).R (Genuine.Ω (Xv D v).E)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

/-- **`PivModelFibreTrans` from the two named classical statements** (proved):
`modelFibreTransOI_of_classical` at `DGv D v` (`A` trivial, `subsingleton_DGv_A`; `R ⊆ Ω`).
**Uses** of `D`: only `K_v`, the presentation `DGv D v` of `X̲_v` and the field `Ω`. The inputs
`SteinGaloisFibreTrans`, `SemistableNormal` are named classical statements (not verbatim
published, see `PrimeStrip/ModelFibreStein.lean`). -/
theorem pivModelFibreTrans_of_classical (hS : SteinGaloisFibreTrans.{0})
    (hN : SemistableNormal.{0}) : PivModelFibreTrans D v := by
  haveI : Algebra.Smooth (Kv D v) (DGv D v).R := Pi1.Orbifold.GaloisData.smooth_R _
  haveI : IsDomain (DGv D v).R := inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)
  exact ModelFibreProof.modelFibreTransOI_of_classical hS hN (injective_algebraMap_DGv D v)

end

end Iut.Multiradial.PrimeStrip
