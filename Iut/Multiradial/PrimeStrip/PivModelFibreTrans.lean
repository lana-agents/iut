/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.GalFibreOIInd
import Iut.Multiradial.PrimeStrip.ModelFibreTransProof
import Iut.Multiradial.PrimeStrip.PivBadH3
import Iut.Multiradial.PrimeStrip.SemistableNormalProof

/-!
# `PivGalSurj` from the transitivity on the fibres of model maps (WP-GFSOI, WP-MFT)

`PivModelFibreTrans D v` is `ModelFibreTransOI` (`PrimeStrip/GalFibreOI.lean`) for the
presentation `DGv D v` of `X̲_v`. **`pivGalSurj_of_pivModelFibreTrans`** (proved): it implies
`PivGalSurj D v` (`GalFibreSurjOI` at `DGv D v`), by `galFibreSurjOI_of_modelFibreTransOI`
(`PrimeStrip/GalFibreOIInd.lean`).

**`pivModelFibreTrans_of_classical`** (proved, WP-MFT): `PivModelFibreTrans D v` follows from
the two named classical statements `SteinGaloisFibreTrans` and `SemistableNormal`
(`PrimeStrip/ModelFibreStein.lean`; both **not verbatim published statements**), by
`modelFibreTransOI_of_classical` (`PrimeStrip/ModelFibreTransProof.lean`), using that the
orbifold group `A = H/H_L` of `DGv D v` is trivial (`H_L = H`, `DGv_HL`) and that `R ⊆ Ω`. Since
WP-MFT the two statements replace `PivModelFibreTrans D v` as conjuncts of `Phase1StripHyp`
(`Input.lean`); `PivModelFibreTrans D v` is no longer a hypothesis of `thm311`.

**`pivModelFibreTrans_of_stein`** (proved, WP-SSN): since `SemistableNormal` is now **proved**
(`semistableNormal`, `PrimeStrip/SemistableNormalProof.lean`), `PivModelFibreTrans D v` follows
from `SteinGaloisFibreTrans` alone. Since WP-SGF `SteinGaloisFibreTrans` is itself **proved**
from the named published statement `SteinFactorisationAffine` ([Stacks, Tag 03H0];
`SteinGaloisProof.steinGaloisFibreTrans_of_stein`, `PrimeStrip/SteinGaloisProof.lean`), which
is the conjunct of `Phase1StripHyp` (`Input.lean`, accessor `Phase1StripHyp.pivModelFibreTrans`).

**Uses**: of `D` only through `K_v`, the presentation `DGv D v` of `X̲_v` and the field `Ω`.
-/


open CategoryTheory NumberField TemperedFundamentalGroups Iut.Anabelian Iut.Frobenioid
  Iut.Multiradial.PrimeStrip.GalFibreInd

namespace Iut.Multiradial.PrimeStrip

noncomputable section

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **Transitivity on the fibres of model maps** for tfg's class `galOI` of the presentation of
`X̲_v` (`ModelFibreTransOI`, `PrimeStrip/GalFibreOI.lean`; a statement about models and special
fibres only; not a verbatim published statement). It implies `PivGalSurj`
(`pivGalSurj_of_pivModelFibreTrans`). Since WP-MFT **proved** from the named statements
`SteinGaloisFibreTrans`, `SemistableNormal` (`pivModelFibreTrans_of_classical`; both proved
since WP-SSN, WP-SGF, the latter from `SteinFactorisationAffine`); the paper
argument recorded here before WP-MFT (quotient of the model of `G` by the automorphisms over
`B_H`) is replaced by the Stein factorisation of `f.ψ` itself (`PrimeStrip/ModelFibreStein.lean`),
and the automorphisms over `f` are tfg's twisted automorphisms of the `OrbGal` normal forms
(`ModelFibreProof.exists_autOver`). -/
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

/-- The orbifold group `A = H/H_L` of `DGv D v` is trivial (`H_L = H`, `DGv_HL`); the instance
form of `subsingleton_DGv_A` (`PrimeStrip/PivLevelCofinal.lean`), named apart from it so that the
declaration name is unique. -/
instance instSubsingletonDGvA : Subsingleton (DGv D v).A :=
  subsingleton_quotient_subgroupOf (DGv_HL D v)

/-- `R → Ω` is injective for `DGv D v` (`R` is a subring of `Ω`). -/
lemma injective_algebraMap_DGv :
    Function.Injective (algebraMap (DGv D v).R (Genuine.Ω (Xv D v).E)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

/-- **`PivModelFibreTrans` from the two named classical statements** (proved):
`modelFibreTransOI_of_classical` at `DGv D v` (`A` trivial, `instSubsingletonDGvA`; `R ⊆ Ω`).
**Uses** of `D`: only `K_v`, the presentation `DGv D v` of `X̲_v` and the field `Ω`. The inputs
`SteinGaloisFibreTrans`, `SemistableNormal` are statements which are not verbatim published (see
`PrimeStrip/ModelFibreStein.lean`); both are proved (WP-SSN; WP-SGF from the published
`SteinFactorisationAffine`). -/
theorem pivModelFibreTrans_of_classical (hS : SteinGaloisFibreTrans.{0})
    (hN : SemistableNormal.{0}) : PivModelFibreTrans D v := by
  haveI : Algebra.Smooth (Kv D v) (DGv D v).R := Pi1.Orbifold.GaloisData.smooth_R _
  haveI : IsDomain (DGv D v).R := inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)
  exact ModelFibreProof.modelFibreTransOI_of_classical hS hN (injective_algebraMap_DGv D v)

/-- **`PivModelFibreTrans` from `SteinGaloisFibreTrans` alone** (proved, WP-SSN):
`pivModelFibreTrans_of_classical` with the proved `semistableNormal`
(`PrimeStrip/SemistableNormalProof.lean`). `SteinGaloisFibreTrans` is not a verbatim published
statement (see `PrimeStrip/ModelFibreStein.lean`); it is proved from the published
`SteinFactorisationAffine` in `PrimeStrip/SteinGaloisProof.lean` (WP-SGF). -/
theorem pivModelFibreTrans_of_stein (hS : SteinGaloisFibreTrans.{0}) : PivModelFibreTrans D v :=
  pivModelFibreTrans_of_classical D v hS semistableNormal

end

end Iut.Multiradial.PrimeStrip
