/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.PivBadH3
import Iut.Util.SkipPremiseIndex

/-!
# `PivCountable` from cofinal levels with models (WP-CTBL)

`PivCountable D v` (`PrimeStrip/PivTemp.lean`) asks for a sequence of pointed orbifold Galois
objects of tfg's tempered category of `X̲_v` dominating all of them. `PrimeStrip/PivBad.lean`
already reduces this, by the Galois property, to a sequence of pointed tempered objects such that
every orbifold Galois object receives a morphism from one of them (`tempHctbl_of_cofinal`). This
file removes the covering spaces from that statement: what remains is a statement about levels
with models only (finite étale covers of `X̲_v` and projective models of them), with no
topological covering space, no universal covering and no induction data.

**Generic part (proved).** Let `Lv` be a level with a model with trivial group `H` whose special
fibre is noetherian, `T₀`, quasi-sober, connected and of dimension `≤ 1`, with a geometric point.
Let `U_Lv` be tfg's object built from the universal covering of that special fibre
(`GaloisObject.universalObj`). A morphism of levels with models `ℓ : Lv ⟶ X.Lv` is
automatically equivariant (`isEquivariant_of_subsingleton`, because `H` is trivial). So by tfg's
lifting lemma `GaloisObject.exists_hom_fibreMap`, `U_Lv` maps to `X` as soon as some geometric
point of `Lv` maps to the geometric point of a fibre element of `X` (`exists_universalObj_pt`).
Therefore (`hctbl_of_levelCofinal`) the hypothesis `hctbl` of `temperedPi1_hasONSChainO` follows
from **`LevelCofinal O R A Ω`**: a sequence of such levels `Lv n` such that every level of every
orbifold Galois object, at every geometric point, receives a morphism of levels with models from
some `Lv n` compatible with geometric points. Since WP-GALOI `LevelCofinal` only asks this for
the orbifold Galois objects with an **open-immersion** model map (tfg's `galOI`; before, for all of
tfg's `galO`, a stronger statement). The proof uses tfg's (gal) and (dom) for `galOI`
(`GaloisLimit.exists_ptGal_seq_of_cofinal` with `galoisLimitData_galOI`), the nonemptiness of the
fibres (`nonempty_fibre_galClassOI`), and extends the resulting sequence from `galOI` to `galO`
(`GaloisLimit.exists_ptGal_seq_extend`, formal, from (dom) for `galOI`). `LevelCofinal` does not
mention the base point `V`.

**At `X̲_v` (`v ∈ V^bad`).** The orbifold group `A` of the Galois presentation of `X̲_v` is
trivial (`subsingleton_DGv_A`: `X̲_v` is a curve, `H_L = H`, `DGv_HL`). So levels with trivial
`H` exist type-theoretically (tfg's `FiniteLevel` requires `H ↠ A`), and the hypothesis below is
not vacuous by its type alone. **`PivLevelCofinal D v`** is `LevelCofinal` for the Galois
presentation of `X̲_v` over `K_v`; it depends on `D` only through `X̲_v = (E_v, ℓ, M, false)` over
`K_v`, its Galois presentation `DGv D v` and the field `Ω`. **`pivCountable_of_levelCofinal`**:
`PivLevelCofinal D v → PivCountable D v` (proved).

**Status of `PivLevelCofinal` (since WP-PLC no longer a named debt).** It has **no published
source in this form**. WP-PLC (`PrimeStrip/PivLevelCofinalModels.lean`,
`pivLevelCofinal_of_classical`) proves it from named statements on connected finite étale covers
of `X̲_v` and their regular projective models: `PivEtaleCountable` (itself proved, WP-ETC),
`PivRegularModel`, `PivResolveIndet` and, since WP-PMC2, `ElimIndetBlowUp` ([Stacks, Tag 0C5H])
and `PointBlowUpModel` (`PrimeStrip/BlowUpPoint.lean`), which replace the WP-PLC statement
`PivModelsCountable` (removed). See those files for their sources and status. The sketch of
WP-CTBL follows. The proof needs two classical inputs, both outside the stack:

1. *Finitely many connected finite étale covers of `X̲_v` of each degree.* The geometric étale
   fundamental group of a hyperbolic curve in characteristic `0` is topologically finitely
   generated (Riemann existence and the comparison theorem, [SGA1] Exp. XII, XIII); `K_v` has only
   finitely many extensions of each degree inside `\bar K_v` (Krasner's lemma; e.g.
   [Serre, *Local Fields*], Ch. III, §6, Prop. 14 — numbering to be checked);
   with the exact sequence `1 → π₁(X̲_{\bar K_v}) → π₁(X̲_v) → G_{K_v} → 1` ([SGA1] Exp. IX,
   Thm. 6.1), `π₁(X̲_v)` has only finitely many open subgroups of each index. So there are
   countably many connected Galois finite étale covers `B_n`. Every level of an orbifold Galois
   object is, at each geometric point, dominated by one of them, compatibly with geometric points
   (an orbifold Galois object is `Ind_1^S Z̃` over a Galois scheme level `Lv₁`, whose algebra is
   `Π_{x : S} B₁`, `OrbGalois.lean`).
2. *Countably many models up to domination.* For each `B_n` one needs countably many projective
   `O_{K_v}`-models with connected special fibre of dimension `≤ 1`. Together they must dominate
   every model of the levels of orbifold Galois objects, compatibly with the maps `j`. Expected
   argument: semistable reduction over finite extensions of `K_v` (countably many), resolution of
   indeterminacy of rational maps from regular arithmetic surfaces by blowing up closed points
   (Liu, *Algebraic Geometry and Arithmetic Curves*, §9.2; Lichtenbaum, Shafarevich), and
   countability of the closed points of the special fibres (finite residue fields). The
   countability of models up to domination is **not stated in this form in the literature known
   to us**.

The statement is expected to be true. It is not shown to be false or ill-posed as formalised.
Its exact formal content still depends on tfg's encodings: `ModelCode`, `Level`, and `galOI` (the
open-immersion orbifold Galois objects; `galO` before WP-GALOI) as the class of Galois objects.
Comparison with the literature: [SemiAnbd] Def. 3.1 (i),
Rem. 3.1.1 and Ex. 3.10 (`references/semianbd.txt` l.1558–1581, l.2075–2185, citing [André] §4)
state that `π₁^temp(X_K)` is a tempered group, and Ex. 3.10 writes `Δ = π₁^temp(X_{\bar K})` as
the inverse limit of a sequence `Δ[i]` indexed by the positive integers. That is a statement about
André's group, not about the pointed Galois objects of tfg's category, so it does not give
`PivCountable` or `PivLevelCofinal` directly.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory NumberField TemperedFundamentalGroups TemperedFundamentalGroups.GaloisLimit
  TempObj GaloisObject Iut.Anabelian IsLocalRing

universe u

/-! ### Levels with trivial `H` -/

section Equivariant

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]

/-- **Morphisms out of a level with trivial `H` are equivariant** (the condition is only about
`h' = 1`). -/
theorem isEquivariant_of_subsingleton {Lv' Lv : Level O R A} [Subsingleton Lv'.L.H]
    (ℓ : LevelHom O R A Lv' Lv) : ℓ.IsEquivariant := by
  intro h
  rw [Subsingleton.elim h 1, map_one, map_one, map_one]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Equivariant

/-! ### The universal object of a level with trivial `H` -/

section Universal

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

/-- **A pointed tempered object mapping to everything the level dominates.** For a level `Lv`
with trivial `H`, noetherian `T₀` quasi-sober connected special fibre of dimension `≤ 1` and a
geometric point `t₀`, the universal object `U_Lv` (tfg's `universalObj`, at some point of the
special fibre), pointed over `t₀`, maps to every tempered object `X` with a fibre element `q`
whose geometric point is `t ∘ ℓ` for a morphism of levels with models `ℓ : Lv ⟶ X.Lv` and a
geometric point `t` of `Lv` (`GaloisObject.exists_hom_fibreMap`). -/
theorem exists_universalObj_pt (Lv : Level O R A) [Subsingleton Lv.L.H]
    [TopologicalSpace.NoetherianSpace Lv.Z] [T0Space Lv.Z] [QuasiSober Lv.Z] [ConnectedSpace Lv.Z]
    (hdim : topologicalKrullDim Lv.Z ≤ 1) (t₀ : Lv.L.B →ₐ[R] Ω) :
    ∃ Y : Σ T : TempObj O R A, (tempFibre O R A V hV).obj T,
      ∀ (X : TempObj O R A) (q : PreFibre Ω V hV X) (ℓ : LevelHom O R A Lv X.Lv)
        (t : Lv.L.B →ₐ[R] Ω), t.comp ℓ.φ.f = q.1.1 → Nonempty (Y.1 ⟶ X) := by
  haveI : Finite Lv.L.H := Finite.of_subsingleton
  obtain ⟨z₀⟩ : Nonempty Lv.Z := inferInstance
  have hp := universalCovering.isUniversalCovering.{u, u, u} hdim z₀
  haveI := hp.connectedSpace
  obtain ⟨e₀, he₀⟩ := hp.isCoveringMap.surjective_of_connectedSpace (Lv.sp V hV t₀)
  refine ⟨⟨universalObj Lv hdim z₀,
    Quotient.mk _ (prePt V hV (hp := hp) (hc := hp.countable_fibre) t₀ e₀ he₀)⟩,
    fun X q ℓ t ht => ?_⟩
  obtain ⟨f, -, -, -⟩ := exists_hom_fibreMap V hV (hp := hp) (hc := hp.countable_fibre) ℓ
    (isEquivariant_of_subsingleton ℓ) t q ht
  exact ⟨f⟩

end Universal

/-! ### `hctbl` from cofinal levels -/

section Cofinal

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Finite A]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]

variable (O R A Ω) in
/-- **Cofinal levels with models** (the statement behind `PivLevelCofinal`): a sequence of levels
with models `Lv n` of `[Spec R / A]` with trivial `H`, whose special fibres are noetherian, `T₀`,
quasi-sober, connected and of dimension `≤ 1`, each with a geometric point, such that every level
of every orbifold Galois object with an open-immersion model map (tfg's `galOI`; tfg's `galO`
before WP-GALOI), at every geometric point `s`, receives a morphism of
levels with models `ℓ : Lv n ⟶ X.Lv` from some `Lv n` with `s = t ∘ ℓ` for a geometric point `t`
of `Lv n`. No covering spaces occur. -/
def LevelCofinal : Prop :=
  ∃ Lv : ℕ → Level O R A,
    (∀ n, Subsingleton (Lv n).L.H ∧ TopologicalSpace.NoetherianSpace (Lv n).Z ∧
      T0Space (Lv n).Z ∧ QuasiSober (Lv n).Z ∧ ConnectedSpace (Lv n).Z ∧
      topologicalKrullDim (Lv n).Z ≤ 1 ∧ Nonempty ((Lv n).L.B →ₐ[R] Ω)) ∧
    ∀ X : TempObj O R A, galOI O R A Ω X → ∀ s : X.Lv.L.B →ₐ[R] Ω,
      ∃ n, ∃ ℓ : LevelHom O R A (Lv n) X.Lv, ∃ t : (Lv n).L.B →ₐ[R] Ω, t.comp ℓ.φ.f = s

variable (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)

include hp hR in
/-- **The hypothesis `hctbl` of `temperedPi1_hasONSChainO` from cofinal levels with models**, at
every base point `V`: a dominating sequence for `galOI` (from (gal), (dom) of tfg's
`galoisLimitData_galOI`), extended to `galO` by `exists_ptGal_seq_extend`. -/
theorem hctbl_of_levelCofinal (h : LevelCofinal O R A Ω) :
    ∃ s : ℕ → PtGal (tempFibre O R A V hV) (galO O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q) := by
  obtain ⟨Lv, hLv, hcof⟩ := h
  have hY : ∀ n, ∃ Y : Σ T : TempObj O R A, (tempFibre O R A V hV).obj T,
      ∀ (X : TempObj O R A) (q : PreFibre Ω V hV X) (ℓ : LevelHom O R A (Lv n) X.Lv)
        (t : (Lv n).L.B →ₐ[R] Ω), t.comp ℓ.φ.f = q.1.1 → Nonempty (Y.1 ⟶ X) := fun n => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, hdim, ⟨t₀⟩⟩ := hLv n
    exact exists_universalObj_pt V hV (Lv n) hdim t₀
  choose Y hY using hY
  have hOI := (galoisLimitData_galOI (R := R) (A := A) V hV hp hR)
  refine GaloisLimit.exists_ptGal_seq_extend (fun _ hG => galClassOI_le O R A Ω _ hG) hOI.2.1
    (GaloisLimit.exists_ptGal_seq_of_cofinal hOI.1 hOI.2.1 Y fun G hG => ?_)
  obtain ⟨x⟩ := nonempty_fibre_galClassOI V hV OrbGal.Unit₁.{u} G hG
  obtain ⟨n, ℓ, t, ht⟩ := hcof G hG (Quotient.out x : PreFibre Ω V hV G).1.1
  exact ⟨n, hY n G (Quotient.out x) ℓ t ht⟩

end Cofinal

/-! ### At `X̲_v` -/

section Theta

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

attribute [local instance low] Classical.propDecidable

/-- **The orbifold group of the Galois presentation of `X̲_v` is trivial** (`X̲_v` is a curve:
`H_L = H`, `DGv_HL`). So levels with trivial `H` of this presentation are not excluded by tfg's
condition `H ↠ A`. -/
theorem subsingleton_DGv_A : Subsingleton (DGv D v).A := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  exact (a⁻¹ * b).2

/-- **`PivLevelCofinal`** (WP-CTBL; **no published source in this form**; proved from the WP-PLC
and WP-PMC2 statements by `pivLevelCofinal_of_classical`, see the module docstring): cofinal levels
with models (`LevelCofinal`) for the Galois presentation of `X̲_v` over `K_v`. It depends on `D`
only through `X̲_v = (E_v, ℓ, M, false)` over `K_v` (its Galois presentation `DGv D v`) and the
field `Ω`; no tempered object, covering space or base point occurs. -/
def PivLevelCofinal : Prop :=
  LevelCofinal (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
    (Genuine.Ω (Xv D v).E)

/-- **`PivCountable D v` from `PivLevelCofinal D v`** (proved; `hctbl_of_levelCofinal` at the
base point `Vv D v` of `Π_v`, then transported to the presentation `Genuine.orbifold` of
`X̲_v` used by `tempCountable`, as in `hctbl_of_pivCountable`). -/
theorem pivCountable_of_levelCofinal (h : PivLevelCofinal D v) : PivCountable D v := by
  haveI : Algebra.Smooth (Kv D v) (DGv D v).R := Pi1.Orbifold.GaloisData.smooth_R _
  haveI : IsDomain (DGv D v).R := inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)
  haveI : Finite (DGv D v).A := inferInstanceAs (Finite (Genuine.galoisData _ _ _ false).A)
  have hc := hctbl_of_levelCofinal (Vv D v) (Vv_comap D v)
    (AdicCompletion.exists_prime_canonical (D.V.sectFin v).maximalIdeal)
    (Pi1.Orbifold.GaloisData.ringKrullDim_R _) h
  have key : ∀ X : Orbicurve (Kv D v), X.pm = false →
      (∃ s : ℕ → PtGal (tempFibre (canonicalValuationSubring (Kv D v))
          (Genuine.galoisData X.E X.level X.M false).R
          (Genuine.galoisData X.E X.level X.M false).A
          (Genuine.tempV X.E X.level X.M false) (Genuine.tempV_comap X.E X.level X.M false))
        (galO (canonicalValuationSubring (Kv D v)) (Genuine.galoisData X.E X.level X.M false).R
          (Genuine.galoisData X.E X.level X.M false).A (Genuine.Ω X.E)),
        ∀ q, ∃ n, Nonempty (s n ⟶ q)) → tempCountable X := by
    intro X hpm hX
    cases X
    rename_i pm
    change pm = false at hpm
    subst hpm
    exact hX
  exact key (Xv D v) (Xv_pm D v) hc

end Theta

end PrimeStrip

end Multiradial

end Iut

skip_premise_index
