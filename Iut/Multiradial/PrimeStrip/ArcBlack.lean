/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.Black

/-!
# The archimedean `F^{⊢▶×μ}`-constituent as a functorial algorithm in `D⊢_v` (MR30 WP-ARC)

IUT II, Definition 4.9 (v) (`references/iut2.txt`, l.9568–9600): at `w ∈ V^arc`, `‡F^{⊢▶×μ}_w` is
obtained from `‡F^⊢_w` by replacing the split Frobenioid by the inductive system of its quotients
by the `N`-torsion; "`‡D^⊢_w` is an object of the category `TM^⊢` […] the units `(‡D^⊢_w)^×` of
this object of `TM^⊢` form a topological group [noncanonically isomorphic to `S¹`], which we think
of as being related to the above inductive system of units via a system of compatible surjections
`(‡D^⊢_w)^× ↠ O^{×μ_N}(A)` [i.e., where the kernel of the displayed surjection is the subgroup of
`N`-torsion]."

WP-T's archimedean constituent (`FBlackArcComp`, `fBlackArcModel = {1} ↷ (0, 1] × S¹/μ_∞`) does not
record the `TM^⊢`-object. This file builds the constituent **from** a `TM^⊢`-object `T = (C, C→)`:

* `oxMuN T N = C^× / μ_N(C)` and `kummerArcN T N : C^× ↠ C^×/μ_N` (kernel exactly `μ_N`,
  `ker_kummerArcN`, proved; surjective), compatible with `oxMuT T = C^×/(torsion)`
  (`oxMuNToOxMu`, `oxMuNToOxMu_kummerArcN`, proved);
* `blackArcOf T = {1} ↷ C→ × C^×/(torsion)`, the `F^{⊢▶×μ}`-data determined by `T`;
* `blackArcOfMap f`: every isomorphism `f : T ≅ T'` of `TM^⊢` induces an isomorphism of these
  data (functorial: `blackArcOfMap_trans`, `blackArcOfMap_refl`), compatible with the Kummer
  surjections (`kummerArcN_map`, proved);
* `blackArcOfModel : blackArcOf tmModel ≅ fBlackArcModel` (proved: `(O^▷_ℂ)^× ≅ S¹`,
  `unitsOrhdCircle`), hence `DVdashArcComp.toBlack : DVdashArcComp → FBlackArcComp` and
  `DVdashStrip.blackArc`.

**What this uses.** Only the `TM^⊢`-object (`C`, `C→`); no choice. The ray part of the constituent
is `C→` itself and the unit part is `C^×` modulo torsion, exactly as in Def. 4.9 (v). The inductive
system is recorded through the quotients `C^×/μ_N` and their maps to `C^×/(torsion)`; the
direct-limit structure (`N ∣ N'`) is not packaged. The `{±1}`-indeterminacy of the Kummer
surjections (Def. 4.9 (v), last sentence) is not formalised.
-/

noncomputable section

namespace Iut.Multiradial.PrimeStrip

open Iut.Frobenioid Angular

variable (T : TMVdash)

/-- **`O^{×μ_N}(D⊢_w) = C^×/μ_N`** for a `TM^⊢`-object `T = (C, C→)`. -/
abbrev oxMuN (N : ℕ) : Type := (T.M)ˣ ⧸ rootsOfUnity N T.M

/-- **`O^{×μ}(D⊢_w) = C^×/(torsion)`**. -/
abbrev oxMuT : Type := (T.M)ˣ ⧸ CommGroup.torsion (T.M)ˣ

/-- **The Kummer-type surjection `(D⊢_w)^× ↠ O^{×μ_N}`** (IUT II, Def. 4.9 (v)). -/
def kummerArcN (N : ℕ) : (T.M)ˣ →* oxMuN T N := QuotientGroup.mk' _

theorem kummerArcN_surjective (N : ℕ) : Function.Surjective (kummerArcN T N) :=
  QuotientGroup.mk'_surjective _

/-- **The kernel of `(D⊢_w)^× ↠ O^{×μ_N}` is the `N`-torsion** (IUT II, Def. 4.9 (v)). -/
theorem ker_kummerArcN (N : ℕ) : (kummerArcN T N).ker = rootsOfUnity N T.M :=
  QuotientGroup.ker_mk' _

theorem rootsOfUnity_le_torsion (N : ℕ) [NeZero N] :
    rootsOfUnity N T.M ≤ CommGroup.torsion (T.M)ˣ := fun u hu =>
  (CommGroup.mem_torsion u).2 (isOfFinOrder_iff_pow_eq_one.2
    ⟨N, Nat.pos_of_ne_zero (NeZero.ne N), (mem_rootsOfUnity N u).1 hu⟩)

/-- **The compatible surjections `O^{×μ_N} ↠ O^{×μ}`**. -/
def oxMuNToOxMu (N : ℕ) [NeZero N] : oxMuN T N →* oxMuT T :=
  QuotientGroup.map _ _ (MonoidHom.id _) (rootsOfUnity_le_torsion T N)

theorem oxMuNToOxMu_kummerArcN (N : ℕ) [NeZero N] (u : (T.M)ˣ) :
    oxMuNToOxMu T N (kummerArcN T N u) = (u : oxMuT T) := rfl

/-- The trivial group acts trivially. -/
instance : MulDistribMulAction PUnit (T.ray × oxMuT T) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

/-- **The archimedean `F^{⊢▶×μ}`-data determined by `D⊢_w = T`** (IUT II, Def. 4.9 (v)):
`{1} ↷ C→ × C^×/(torsion)`. -/
def blackArcOf : GMObj := ⟨PUnit, T.ray × oxMuT T⟩

variable {T} {T' T'' : TMVdash}

/-- The isomorphism of unit groups induced by an isomorphism of `TM^⊢`. -/
def unitsIso (f : T.Iso T') : (T.M)ˣ ≃* (T'.M)ˣ := Units.mapEquiv f.e.toMulEquiv

/-- The isomorphism of rays `C→ ≅ C'→` induced by an isomorphism of `TM^⊢`. -/
def rayIso (f : T.Iso T') : T.ray ≃* T'.ray where
  toFun x := ⟨f.e x, (f.ray x).1 x.2⟩
  invFun y := ⟨f.e.symm y, (f.ray _).2 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (f.e.symm_apply_apply x)
  right_inv y := Subtype.ext (f.e.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul f.e (x : T.M) (y : T.M))

/-- The isomorphism `C^×/(torsion) ≅ C'^×/(torsion)`. -/
def oxMuIso (f : T.Iso T') : oxMuT T ≃* oxMuT T' :=
  QuotientGroup.congr _ _ (unitsIso f) (MulEquiv.map_torsion _)

/-- The isomorphism `C^×/μ_N ≅ C'^×/μ_N`. -/
def oxMuNIso (f : T.Iso T') (N : ℕ) : oxMuN T N ≃* oxMuN T' N :=
  QuotientGroup.congr _ _ (unitsIso f) (by
    ext u
    simp only [Subgroup.mem_map, mem_rootsOfUnity]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← map_pow, hx, map_one]
    · intro hu
      refine ⟨(unitsIso f).symm u, ?_, (unitsIso f).apply_symm_apply u⟩
      rw [← map_pow, hu, map_one])

/-- **The Kummer surjections are natural** in isomorphisms of `TM^⊢` (proved). -/
theorem kummerArcN_map (f : T.Iso T') (N : ℕ) (u : (T.M)ˣ) :
    oxMuNIso f N (kummerArcN T N u) = kummerArcN T' N (unitsIso f u) := rfl

/-- **The isomorphism of `F^{⊢▶×μ}`-data induced by an isomorphism of `TM^⊢`** (functorial
algorithm in `D⊢_w`). -/
def blackArcOfMap (f : T.Iso T') : (blackArcOf T).Iso (blackArcOf T') :=
  ⟨ContinuousMulEquiv.refl _, (rayIso f).prodCongr (oxMuIso f), fun _ _ => rfl⟩

theorem blackArcOfMap_apply (f : T.Iso T') (x : T.ray) (u : (T.M)ˣ) :
    (blackArcOfMap f).M (x, (u : oxMuT T)) = (rayIso f x, ((unitsIso f u : (T'.M)ˣ) : oxMuT T')) :=
  rfl

/-- **Functoriality: composites** (proved). -/
theorem blackArcOfMap_trans (f : T.Iso T') (g : T'.Iso T'') (x : (blackArcOf T).M) :
    (blackArcOfMap (f.trans g)).M x = (blackArcOfMap g).M ((blackArcOfMap f).M x) := by
  obtain ⟨r, u⟩ := x
  induction u using QuotientGroup.induction_on with
  | H u => rfl

/-- **Functoriality: identities** (proved). -/
theorem blackArcOfMap_refl (x : (blackArcOf T).M) :
    (blackArcOfMap (TMVdash.Iso.refl T)).M x = x := by
  obtain ⟨r, u⟩ := x
  induction u using QuotientGroup.induction_on with
  | H u => rfl

/-! ### The model -/

/-- **`(O^▷_ℂ)^× ≅ S¹`** (the units of `O^▷_ℂ` are the elements of absolute value `1`). -/
def unitsOrhdCircle : (orhdC)ˣ ≃* Circle :=
  MulEquiv.ofBijective
    ({ toFun := fun u => ⟨((u : orhdC) : ℂ), mem_sphere_zero_iff_norm.2 (norm_units_orhdC u)⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl } : (orhdC)ˣ →* Circle)
    ⟨fun u v h => Units.ext (Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) h)), fun z => by
      have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
      have hz' : ‖((z⁻¹ : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
      refine ⟨⟨⟨(z : ℂ), mem_orhdC.2 ⟨Circle.coe_ne_zero z, hz.le⟩⟩,
        ⟨((z⁻¹ : Circle) : ℂ), mem_orhdC.2 ⟨Circle.coe_ne_zero _, hz'.le⟩⟩,
        Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
      · change (z : ℂ) * ((z⁻¹ : Circle) : ℂ) = 1
        rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      · change ((z⁻¹ : Circle) : ℂ) * (z : ℂ) = 1
        rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]⟩

/-- **`blackArcOf tmModel ≅ fBlackArcModel`** (proved): the algorithm applied to the model
`D⊢_w = (O^▷_ℂ, (0, 1])` gives WP-T's archimedean model `{1} ↷ (0, 1] × S¹/μ_∞`. -/
def blackArcOfModel : (blackArcOf tmModel).Iso fBlackArcModel :=
  ⟨ContinuousMulEquiv.refl _, (MulEquiv.refl rayC).prodCongr
    (QuotientGroup.congr _ _ unitsOrhdCircle (MulEquiv.map_torsion _)), fun _ _ => rfl⟩

/-- **The `F^{⊢▶×μ}`-constituent of a `D⊢`-constituent** at `w ∈ V^arc` (IUT II, Def. 4.9 (v),
read as an algorithm in `D⊢_w`; depends only on the `TM^⊢`-object). -/
def DVdashArcComp.toBlack (X : DVdashArcComp) : FBlackArcComp :=
  ⟨blackArcOf X.T, X.equiv_model.map fun f => (blackArcOfMap f).trans blackArcOfModel⟩

variable {D : InitialThetaData.{0}}

/-- **The archimedean part of the `F^{⊢▶×μ}`-prime-strip determined by a `D⊢`-prime-strip**. -/
def DVdashStrip.blackArc (P : DVdashStrip D) (w : Varc D) : FBlackArcComp :=
  (P.arc w).toBlack

end Iut.Multiradial.PrimeStrip
