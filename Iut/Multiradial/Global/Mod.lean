/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Global.Contracted
import Iut.Multiradial.Global.DCirc
import Iut.Multiradial.Theater.AutCK

/-!
# `M^⊛_mod(†D^⊚) ≅ F_mod^×` as a functor of the `D^⊚` (IUT I, Example 5.1; MR30 WP-C)

IUT I, Example 5.1 (i)–(iii): from a `D^⊚` (a category equivalent to `B(C̲_K)⁰`) one constructs
group-theoretically `π₁(†D^⊛) ≅ π₁(C_{F_mod})` (containing `π₁(†D^⊚) = π₁(C̲_K)` as an open
subgroup; [AbsTopII] Cor 3.3 (i), `HodgeTheater/DStarCore.lean`), the field `F̄` with its action
of `π₁(†D^⊛)` ([AbsTopIII] Thm 1.9), and `M^⊛_mod = M^⊛(†D^⊚)` at the terminal object of `†D^⊛`,
i.e. the `π₁(†D^⊛)`-invariants of `F̄^×`, which is `F_mod^×`. This file constructs this monoid as
a **functor of the `D^⊚`** (`MmodFunctor D : DCircCat D ⥤ Type`), with no input data:

* `invUnits pr`: the `P`-invariants of `E^×` for a group `P` acting on a field `E` through
  `pr : P → Gal(E/F)`, with the (restricted) Galois action of `P` (`invUnits.smul_eq`: trivial,
  since the elements are invariant); for `pr` surjective and `E/F` Galois, `invUnitsEquiv :
  F^× ≃* invUnits pr` (`InfiniteGalois.mem_bot_iff_fixed`);
* the model: `MmodModel D = invUnits (piCmodPr D)`, the `π₁(C_{F_mod})`-invariants of `F̄^×`
  (`piCmodPr : π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)`, restriction to the constants), and
  `mmodModelEquiv D : F_mod^× ≃* MmodModel D`;
* **`Mmod D A`**, for a `D^⊚` `A`: the contracted product (`Global/Contracted.lean`) of the
  identifications `A ≌ B(π₁(C̲_K))⁰` with the model, over the group `N(π₁(C̲_K)) ⊆ π₁(C_{F_mod})`
  (acting on `π₁(C̲_K)` by conjugation, `Theater.conjCK`, and on `F̄^×` through `piCmodPr`);
  **`MmodFunctor D : DCircCat D ⥤ Type`**, functorial in the isomorphisms of `D^⊚`s (IUT I, §0);
* **`Mmod.proj`** and **`Mmod.proj_map`**: the canonical map `Mmod D A → F_mod^×`, compatible with
  the transport along *every* isomorphism of `D^⊚`s. This holds **by construction** (the datum is
  the model's invariant set, on which `N(π₁(C̲_K))` acts trivially). It is **not** a proof of the
  coricity of `F_mod^×` (IUT I, Example 5.1 (v); IUT III, Theorem 3.11 (iii)(d)) for the
  reconstructed `F_mod`, which needs the reconstruction algorithms on an abstract `π₁`;
* **`Mmod.projEquiv`**: this map is a bijection, given the named Phase I inputs of
  `Theater.exists_normCK_eq` (`hEl` = [AbsTopI] Thm 1.7 (iii), `hDGC` = [LocAn] Thm A,
  `hS` = Belyi cuspidalisation, derived from `hDGC` in curves-jacobian, `hj` = the `j`-condition
  of IUT I, Def 3.1), via `Aut(π₁(C̲_K)) = conjugation by N(π₁(C̲_K))` and [Mzk2] Prop 3.2
  (`orbitEquivRecon_profinite`).

**What is not done here.** The group `π₁(C_{F_mod})`, the field `F̄` and the action
`piCmodPr` are the *model* ones, read on `A` through the identifications (transport of
structure, as for the log-shells of WP-A1, `LogShell/Frame.lean`); the reconstruction
algorithms themselves ([AbsTopII] Cor 3.3 (i), [AbsTopIII] Thm 1.9:
`Reconstruction/Thm19/RecFunctionField.lean`) are not applied to an abstract profinite group.
Their functoriality in automorphisms is exactly what the contracted product uses
(`exists_normCK_eq`), so the result is the same set.

**Kummer reading (WP-C2).** `Global/KummerMod.lean` realises `M^⊛_mod(†D^⊚)` as Kummer classes in
`H¹(π₁(†D^⊛), Ẑ(1))` (IUT I, Example 5.1 (v)), with `N(π₁(C̲_K))` acting by the transport of
cocycles. `kumFmod_map` (transport invariance) holds by construction, as `proj_map` below; the
proved content is independence of the identification (`ContH1.conjSMul_eq`). Coricity for a
reconstructed `π₁(†D^⊛)` is not proved. `Mmod.toKum` maps the present `Mmod` to it, naturally in
the `D^⊚`.
-/

noncomputable section

namespace Iut.Multiradial.Global

open CategoryTheory Iut.Frobenioid Iut.Multiradial.Theater Iut.Multiradial.PrimeStrip
  Iut.HodgeTheater Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.Thm19 Belyi.Anabelian

/-! ### Invariant units of a field with a group action -/

section Inv

variable {F E : Type} [Field F] [Field E] [Algebra F E] {P : Type} [Group P]
  (pr : P →* (E ≃ₐ[F] E))

/-- **The `P`-invariant units of `E`.** -/
def invUnits : Subgroup Eˣ where
  carrier := {u | ∀ p, pr p (u : E) = u}
  mul_mem' {a b} ha hb p := by
    change pr p ((a : E) * b) = a * b
    rw [map_mul, ha p, hb p]
  one_mem' p := by
    change pr p 1 = 1
    exact map_one _
  inv_mem' {a} ha p := by
    change pr p ((a⁻¹ : Eˣ) : E) = (a⁻¹ : Eˣ)
    rw [Units.val_inv_eq_inv_val, map_inv₀, ha p]

variable {pr}

lemma mem_invUnits_iff (u : Eˣ) : u ∈ invUnits pr ↔ ∀ p, pr p (u : E) = u := Iff.rfl

/-- The Galois action of `p` on a unit. -/
def galUnit (σ : E ≃ₐ[F] E) (u : Eˣ) : Eˣ :=
  ⟨σ (u : E), σ ((u⁻¹ : Eˣ) : E), by rw [← map_mul, Units.mul_inv, map_one],
    by rw [← map_mul, Units.inv_mul, map_one]⟩

@[simp] lemma coe_galUnit (σ : E ≃ₐ[F] E) (u : Eˣ) : (galUnit σ u : E) = σ u := rfl

variable (pr)

/-- **The Galois action of `P` on the invariant units** (restriction of the action on `E^×`). -/
instance invUnits.mulAction : MulAction P (invUnits pr) where
  smul p u := ⟨galUnit (pr p) (u : Eˣ), fun q => by
    change pr q (pr p ((u : Eˣ) : E)) = pr p ((u : Eˣ) : E)
    rw [u.2 p, u.2 q]⟩
  one_smul u := Subtype.ext (Units.ext (by
    change pr 1 ((u : Eˣ) : E) = ((u : Eˣ) : E)
    rw [map_one, AlgEquiv.one_apply]))
  mul_smul p q u := Subtype.ext (Units.ext (by
    change pr (p * q) ((u : Eˣ) : E) = pr p (pr q ((u : Eˣ) : E))
    rw [map_mul, AlgEquiv.mul_apply]))

/-- **The action on the invariants is trivial.** -/
theorem invUnits.smul_eq (p : P) (u : invUnits pr) : p • u = u :=
  Subtype.ext (Units.ext (u.2 p))

/-- The Galois action restricted to a subgroup `Q ≤ P` is trivial on the `P`-invariants. -/
theorem invUnits.trivialAction (Q : Subgroup P) : HShell.TrivialAction Q (invUnits pr) :=
  fun q u => invUnits.smul_eq pr (q : P) u

/-- `F^× → invUnits pr`. -/
def toInvUnits : Fˣ →* invUnits pr where
  toFun f := ⟨Units.map (algebraMap F E : F →* E) f, fun p => by
    change pr p (algebraMap F E f) = algebraMap F E f
    exact (pr p).commutes f⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' f g := Subtype.ext (map_mul _ f g)

/-- **`F^× ≅ (E^×)^P`** for `E/F` Galois and `P ↠ Gal(E/F)` (infinite Galois theory: the
invariants of `Gal(E/F)` are `F`). -/
def invUnitsEquiv [IsGalois F E] (hpr : Function.Surjective pr) : Fˣ ≃* invUnits pr :=
  MulEquiv.ofBijective (toInvUnits pr) ⟨fun f g h => by
      have h' := congrArg (fun u : invUnits pr => ((u : Eˣ) : E)) h
      exact Units.ext ((algebraMap F E).injective h'),
    fun u => by
      have hfix : ((u : Eˣ) : E) ∈ (⊥ : IntermediateField F E) :=
        (InfiniteGalois.mem_bot_iff_fixed _).2 fun σ => by
          obtain ⟨p, rfl⟩ := hpr σ
          exact u.2 p
      obtain ⟨f, hf⟩ := IntermediateField.mem_bot.1 hfix
      have hf0 : f ≠ 0 := by
        rintro rfl
        rw [map_zero] at hf
        exact (u : Eˣ).ne_zero hf.symm
      refine ⟨Units.mk0 f hf0, Subtype.ext (Units.ext ?_)⟩
      exact hf⟩

lemma coe_invUnitsEquiv [IsGalois F E] (hpr : Function.Surjective pr) (f : Fˣ) :
    (((invUnitsEquiv pr hpr f : invUnits pr) : Eˣ) : E) = algebraMap F E f := rfl

end Inv

/-! ### The model `M^⊛_mod` and the group `N(π₁(C̲_K))` -/

variable (D : InitialThetaData.{0})

/-- **`M^⊛_mod` at the model**: the `π₁(C_{F_mod})`-invariants of `F̄^×`, for the action through
`π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)` (IUT I, Example 5.1 (iii): `M^⊛` at the terminal object of
`†D^⊛`, "`C_{F_mod}`"). -/
abbrev MmodModel : Type := invUnits (piCmodPr D)

/-- **`F_mod^× ≅ M^⊛_mod`** at the model (infinite Galois theory; `piCmodPr` is surjective). -/
def mmodModelEquiv : (Fmod D)ˣ ≃* MmodModel D :=
  invUnitsEquiv (piCmodPr D) (piCmodPr_surjective D)

/-- The conjugation action of `N(π₁(C̲_K))` on `π₁(C̲_K)` is by homeomorphisms. -/
lemma continuous_conjCK (γ : normCK D) : Continuous (conjCK D γ) :=
  continuous_conjHom (isOpenEmbedding_iotaCK D).injective (isOpenEmbedding_iotaCK D).isEmbedding γ

/-! ### `M^⊛_mod(†D^⊚)` as a functor of the `D^⊚` -/

/-- **`M^⊛_mod(†D^⊚)`** for a `D^⊚` `A` (IUT I, Example 5.1 (iii)): the model `M^⊛_mod` read on
`A` through its identifications with `B(π₁(C̲_K))⁰`, i.e. the contracted product over
`N(π₁(C̲_K))` (conjugation on `π₁(C̲_K)`, Galois action on `F̄^×`). -/
def Mmod (A : DCircCat D) : Type :=
  HShell (conjCK D) (continuous_conjCK D) (MmodModel D) A.C

/-- **`M^⊛_mod` as a functor of the `D^⊚`**: the transport along the isomorphisms of `D^⊚`s
(classes of equivalences, IUT I, §0). -/
def MmodFunctor : DCircCat D ⥤ Type where
  obj A := Mmod D A
  map {A B} a := TypeCat.ofHom (HShell.map (X := A.C) (Y := B.C) a)
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro s
    exact HShell.map_refl_apply s
  map_comp {A B E} a b := by
    apply ConcreteCategory.hom_ext
    intro s
    exact HShell.map_trans_apply a b s

variable {D}

namespace Mmod

/-- **The canonical map `M^⊛_mod(†D^⊚) → M^⊛_mod`** (`[(e, x)] ↦ x`; well defined since
`N(π₁(C̲_K))` acts trivially on the invariants). -/
def proj (A : DCircCat D) : Mmod D A → MmodModel D :=
  HShell.proj (invUnits.trivialAction (piCmodPr D) (normCK D))

/-- **Compatibility of `proj` with every isomorphism of `D^⊚`s, by construction**: the datum is
the model's invariant set, on which `N(π₁(C̲_K))` acts trivially, so `[(e, x)] ↦ x` is unchanged
along every transport. This is **not** a proof of the coricity of `F_mod^×` (IUT I, Example 5.1
(v); IUT III, Theorem 3.11 (iii)(d)) for the reconstructed `F_mod`; that needs the reconstruction
algorithms ([AbsTopIII] Thm 1.9) on an abstract `π₁`. -/
theorem proj_map {A B : DCircCat D} (a : A ⟶ B) (s : Mmod D A) :
    proj B ((MmodFunctor D).map a s) = proj A s :=
  HShell.proj_map _ (X := A.C) (Y := B.C) a s

/-- **Every automorphism of `π₁(C̲_K)` is conjugation by `N(π₁(C̲_K))`, so any two
identifications of a `D^⊚` with `B(π₁(C̲_K))⁰` are related** (named Phase I inputs as in
`Theater.exists_normCK_eq`; [Mzk2] Prop 3.2 for profinite groups). -/
theorem allRelated (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (A : DCircCat D) :
    HShell.AllRelated (conjCK D) (continuous_conjCK D) A.C :=
  HShell.allRelated_of_surjective (orbitEquivRecon_profinite _ _)
    (exists_normCK_eq D hEl hS hDGC hj)

/-- **`M^⊛_mod(†D^⊚) ≅ F_mod^×`**, canonically (through `proj`, hence compatibly with every
isomorphism of `D^⊚`s, `proj_map`), given the named Phase I inputs of `allRelated`. -/
def projEquiv (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (A : DCircCat D) :
    Mmod D A ≃ (Fmod D)ˣ :=
  (HShell.projEquiv (invUnits.trivialAction (piCmodPr D) (normCK D))
    (allRelated hEl hS hDGC hj A) A.equiv_model).trans (mmodModelEquiv D).symm.toEquiv

theorem projEquiv_apply (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (A : DCircCat D) (s : Mmod D A) :
    projEquiv hEl hS hDGC hj A s = (mmodModelEquiv D).symm (proj A s) := rfl

end Mmod

end Iut.Multiradial.Global
