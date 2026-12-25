/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Theater.AutXK
import Iut.Multiradial.Theater.LabCuspModel
import Iut.Multiradial.Theater.Pull
import Iut.Multiradial.PrimeStrip.Full

/-!
# Object-level `D-Θ^{±ell}NF`-Hodge theaters, the `D`-part (MR30 Phase I, WP-H1)

IUT I, Definitions 4.6 (ii), 6.11 (ii), 6.13 (ii), Examples 4.3, 6.3 (**verify** the exact
numbering against the text; the paper texts were not available in this session, the numbers follow
`Plans/MR30Phase1.md` and the label layer `Iut/HodgeTheater/HodgeTheater.lean`).

The label layer `HodgeTheater.DThetaPmEllNFHT` records index sets and labels only; its object
version `HodgeTheater.ThetaPmEllNFHT` attaches strips and global categories as *independent*
fields (shell #9). This file builds the `D`-part at the level of objects, with the bridges as
genuine poly-morphisms of Galois categories (`GalMor`, IUT I, §0) between the constituents
`†D_v ≅ B(Π_v)⁰` of `D`-prime-strips and `†D^⊚ ≅ B(C̲_K)⁰`, `†D^⊚± ≅ B(X̲_K)⁰`:

* `actEll D b`: the poly-automorphism of `D^⊚±` given by the automorphisms of `X̲_K` acting on its
  cusps by the translation `z ↦ z + b` (`psiXK`); `actEll_comp` (every translation is induced by an
  automorphism, `psiXK_map_autPm`);
* **`phiEllT D t v`**, the model `φ^Θell_t : D_t → D^⊚±` (IUT I, Example 6.3 (i)): `φ^Θell_0`
  (`phiEllCsp`, stabilised by `Aut_csp`) followed by the translation by `t`; `phiEllT_zero_subset`,
  `phiEllT_comp_subset`, `phiEllT_comp`;
* **`DHT D`, a `D-Θ^{±ell}NF`-Hodge theater (`D`-part, objects)**: an `F_ℓ^±`-group `T`, the
  capsule `†D_T` of `D`-prime-strips of the `D-Θ^ell`-bridge, the capsule `†D_J` of the
  `D-NF`-bridge indexed by `J = |T| ∖ {0} ≅ F_ℓ^⋇` (Proposition 6.7, the index set of the
  glued `D-ΘNF`-Hodge theater), a `†D^⊚` and a `†D^⊚±` (`DCircCat`, `DCircPmCat`), and the
  bridges `†φ^NF_⋇ = {†φ^NF_{j,v}}` and `†φ^Θell_± = {†φ^Θell_{t,v}}` as poly-morphisms. The
  defining condition of a bridge (Definitions 4.6 (ii), 6.11 (ii): "there exist isomorphisms with
  the model that conjugate `†φ` to `φ`") is the `Prop` field `isNF` / `isEll`: equivalences of
  all constituents with the model categories transporting the model bridge
  (`phiNFStarEps`, `phiEllT`; transport `PolyMor.pull`, `Theater/Pull.lean`) to the given one. The
  model component used for `j ∈ J` is the one of `nonzeroAbsEquiv j ∈ F_ℓ^⋇`, for `t ∈ T` the one
  of the chart value of `t` (one chart of the `{±1}`-orbit of charts of `T`);
* **isomorphisms** `DHT.Iso` (`refl`, `trans`, `symm`): an isomorphism of `F_ℓ^±`-groups
  `T ≅ T'`, isomorphisms of the
  `D`-prime-strips of both capsules along it (on `J = |T| ∖ {0}` the induced map is the identity),
  equivalences `†D^⊚ ≌ ‡D^⊚`, `†D^⊚± ≌ ‡D^⊚±`, **compatible with both bridges** (the bridges of
  the source are the transports of those of the target);
* **`DHT.ofThetaData D`**, the theater built from `D` (Examples 4.3, 4.4, 6.2, 6.3): `T` is the
  `F_ℓ^±`-torsor of the cusps of `X̲_K` (`labCuspPmCirc`, `LabCusp^±(D^⊚±)`, computed from the
  orbicurve), the strips are the tautological `D`-prime-strips, the global categories are
  `B(C̲_K)⁰`, `B(X̲_K)⁰` and the bridges are `phiNFStarEps`, `phiEllT`;
* **`DHT.nonempty_iso`**: any two such theaters are isomorphic (through the model);
* cusp labels (`labCuspCirc`, `labCuspPmCirc`): `labNF`, `DHT.labEll`; in the model the index
  `t ∈ T` *is* its cusp of `X̲_K` (`ofThetaData_labEll`) and `1 ∈ F_ℓ^⋇` labels the class of the
  cusp `ϵ` (`labNF_one`);
* **equivariance of the bridges** of any theater, transported from the model: the
  `F_ℓ^⋇`-poly-action on `†D^⊚` (`DHT.phiNF_equivariant`; from `actStar_comp`, i.e.
  `Aut(C̲_K)/Aut_ϵ(C̲_K) ≅ F_ℓ^⋇`, with the named inputs `hEl`, `hS`, `hDGC`, `hj` of
  `exists_normCK_eq`) and the translations of `†D^⊚±` (`DHT.phiEll_equivariant`, unconditional,
  an equality, for the explicit action transported from `actEll`; `actEll_comp`, `phiEllT_comp`).

**Not done here (remaining for WP-H1/H2).** Only the constituents at `V^non` carry bridges (the
model `φ^NF_v`, `φ^Θell_v` exist only at `V^non`, `Capsule.lean`); the `D-Θ^±`-bridge
`†D_T → †D_≻` (`+`-full poly-isomorphisms) is in `Theater/ThetaPmBridge.lean` (WP-H2e, separate
structures `DPmBridge`, `DPmEllHT`; not a field of `DHT`), the `D-Θ`-bridge of Proposition 6.7 in
`Theater/ThetaBridge.lean` (proved at `V^good` only); the object-level gluing of `†D_J` with `†D_T`
is recorded only in the label layer; the conditions `isNF`, `isEll` refer to one
chart of `T`; their independence of the chart (the automorphism of `D^⊚±` acting by `-1` on the
cusps, `psiXK_map_autPm`) and the computation of the automorphism group of a theater (IUT I,
Proposition 6.6 (iii), Remark 6.12.2) are not proved at object level.
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory Topology NumberField Iut.HodgeTheater PmTorsor Iut.Anabelian
  Pi1.Profinite CurvesJacobian.Cusp Iut.Frobenioid Belyi.Anabelian PrimeStrip
  Iut.Reconstruction Iut.Reconstruction.Thm19

variable (D : InitialThetaData.{0})

/-- The prime `ℓ` of initial Θ-data is an odd prime. -/
local instance oddPrimeEllDHT : HodgeTheater.OddPrime D.ℓ :=
  ⟨D.prime.ℓ_prime, by have := D.prime.five_le; change 2 < D.prime.ℓ; omega⟩

/-! ### The model `φ^Θell_t` -/

/-- **The translation by `b` on `D^⊚±`**: the poly-automorphism of `B(X̲_K)⁰` given by the
automorphisms of `X̲_K` acting on its cusps `F_ℓ` by `z ↦ z + b` (`psiXK`). -/
def actEll (b : ZMod D.ℓ) : PolyMor (dCircPmModel D) (dCircPmModel D) (PiXK D) (PiXK D) :=
  autPolyN (isOpenEmbedding_iotaXK D).injective (isOpenEmbedding_iotaXK D).isEmbedding
    (psiXK D ⁻¹' {affPerm D.ℓ 1 b})

/-- The translations compose. -/
theorem actEll_comp_subset (b b' : ZMod D.ℓ) :
    (actEll D b).comp (actEll D b') ⊆ actEll D (b + b') := by
  rintro c ⟨a, ⟨γ, hγ, rfl⟩, d, ⟨δ, hδ, rfl⟩, hcomp⟩
  refine ⟨δ * γ, ?_, isComp_unique (hasONSBasis_profinite D.orb.XKu.genuinePi1)
    (isONSComplete_profinite D.orb.XKu.genuinePi1)
    (isComp_autMorN (isOpenEmbedding_iotaXK D).injective (isOpenEmbedding_iotaXK D).isEmbedding
      γ δ) hcomp⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hγ hδ ⊢
  rw [QuotientGroup.mk_mul, map_mul, hγ, hδ, affPerm_mul, one_mul, sgn_one, one_mul]

/-- Every translation of the cusps of `X̲_K` is induced by an automorphism of `X̲_K`
(`psiXK_map_autPm`). -/
lemma exists_psiN_eq_trans (b : ZMod D.ℓ) : ∃ γ : normXK D, psiN D γ = affPerm D.ℓ 1 b := by
  have hb : affPerm D.ℓ 1 b ∈ (AutPm D).map (psiXK D) := by
    rw [psiXK_map_autPm]
    exact ⟨1, b, rfl⟩
  obtain ⟨a, -, ha⟩ := hb
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨γ, ha⟩

/-- **The translations compose exactly**: `actEll b ∘ actEll b' = actEll (b + b')` (every
translation is induced by an automorphism of `X̲_K`, `exists_psiN_eq_trans`). -/
theorem actEll_comp (b b' : ZMod D.ℓ) :
    (actEll D b).comp (actEll D b') = actEll D (b + b') := by
  refine (actEll_comp_subset D b b').antisymm ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨γ₀, h₀⟩ := exists_psiN_eq_trans D b
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hγ
  refine ⟨_, ⟨γ₀, h₀, rfl⟩, _,
    ⟨γ * γ₀⁻¹, ?_, rfl⟩, ?_⟩
  · simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [QuotientGroup.mk_mul, map_mul, hγ, QuotientGroup.mk_inv, map_inv, psiXK_mk, h₀,
      affPerm_inv, affPerm_mul, sgn_one, one_mul, one_mul, one_mul]
    congr 1
    ring
  · have h := isComp_autMorN (isOpenEmbedding_iotaXK D).injective
      (isOpenEmbedding_iotaXK D).isEmbedding γ₀ (γ * γ₀⁻¹)
    rwa [inv_mul_cancel_right] at h

/-- The translation by `0` is `Aut_csp(D^⊚±)`. -/
theorem actEll_zero : actEll D 0 = autCspPoly D := by
  unfold actEll autCspPoly
  congr 1
  ext a
  simp [AutCsp, affPerm_one]

/-- **The model `φ^Θell_t : D_t → D^⊚±`** at `v ∈ V^non` (IUT I, Example 6.3 (i), **verify**):
`φ^Θell_0 = phiEllCsp` followed by the automorphisms of `D^⊚±` translating the cusps by `t`
(so that the zero label of `D_t` goes to the label `t` of `D^⊚±`, as in the label layer,
`DThetaPmEllHT.θ_zero`). -/
def phiEllT (t : ZMod D.ℓ) (v : Vnon D) :
    PolyMor (Dv D v) (dCircPmModel D) (Piv D v).carrier (PiXK D) :=
  (phiEllCsp D v).comp (actEll D t)

/-- The component at `0` lies in `φ^Θell_0`. -/
theorem phiEllT_zero_subset (v : Vnon D) : phiEllT D 0 v ⊆ phiEllCsp D v := by
  rw [phiEllT, actEll_zero]
  exact phiEllCsp_comp_subset D v

/-- **Equivariance of the model `φ^Θell`**: translating the component at `t` by `t'` lands in the
component at `t + t'`. -/
theorem phiEllT_comp_subset (t t' : ZMod D.ℓ) (v : Vnon D) :
    (phiEllT D t v).comp (actEll D t') ⊆ phiEllT D (t + t') v := by
  have hr := orbitEquivRecon_profinite D.orb.XKu.genuinePi1 D.orb.XKu.genuinePi1
  have hb := hasONSBasis_profinite D.orb.XKu.genuinePi1
  have hc := isONSComplete_profinite D.orb.XKu.genuinePi1
  rw [phiEllT, PolyMor.comp_assoc hr hr hb hc hb hc]
  exact PolyMor.comp_mono subset_rfl (actEll_comp_subset D t t')

/-- **Equivariance of the model `φ^Θell`**, exactly: translating the component at `t` by `t'`
gives the component at `t + t'`. -/
theorem phiEllT_comp (t t' : ZMod D.ℓ) (v : Vnon D) :
    (phiEllT D t v).comp (actEll D t') = phiEllT D (t + t') v := by
  have hr := orbitEquivRecon_profinite D.orb.XKu.genuinePi1 D.orb.XKu.genuinePi1
  have hb := hasONSBasis_profinite D.orb.XKu.genuinePi1
  have hc := isONSComplete_profinite D.orb.XKu.genuinePi1
  rw [phiEllT, PolyMor.comp_assoc hr hr hb hc hb hc, actEll_comp]
  rfl

/-! ### `D-Θ^{±ell}NF`-Hodge theaters (objects, `D`-part) -/

/-- The index set `J = |T| ∖ {0} ≅ F_ℓ^⋇` of the `D-NF`-bridge (IUT I, Proposition 6.7; the index
set of the glued `D-ΘNF`-Hodge theater, `DThetaPmEllNFHT.toThetaNF`). -/
abbrev JStar : Type := {a : AbsFl D.ℓ // a ≠ 0}

/-- **A `D-Θ^{±ell}NF`-Hodge theater, `D`-part, at the level of objects** (IUT I, Definition
6.13 (ii), with the `D-NF`-bridge of Definition 4.6 (ii) and the `D-Θ^ell`-bridge of Definition
6.11 (ii); see the module docstring for what is and is not recorded). -/
structure DHT : Type 1 where
  /-- The index set `T`, an `F_ℓ^±`-group. -/
  T : PmGroup D.ℓ
  /-- The capsule `†D_T` of `D`-prime-strips of the `D-Θ^ell`-bridge. -/
  DT : T.carrier → DStrip D
  /-- The capsule `†D_J` of `D`-prime-strips of the `D-NF`-bridge, `J = |T| ∖ {0}`. -/
  DJ : JStar D → DStrip D
  /-- `†D^⊚`, a category equivalent to `B(C̲_K)⁰`. -/
  Dcirc : DCircCat D
  /-- `†D^⊚±`, a category equivalent to `B(X̲_K)⁰`. -/
  DcircPm : DCircPmCat D
  /-- **The `D-NF`-bridge** `†φ^NF_⋇ : †D_J → †D^⊚`, at `v ∈ V^non`. -/
  phiNF : ∀ (j : JStar D) (v : Vnon D),
    PolyMor ((DJ j).non.comp v).C Dcirc.C (Piv D v).carrier (PiCK D)
  /-- **The `D-Θ^ell`-bridge** `†φ^Θell_± : †D_T → †D^⊚±`, at `v ∈ V^non`. -/
  phiEll : ∀ (t : T.carrier) (v : Vnon D),
    PolyMor ((DT t).non.comp v).C DcircPm.C (Piv D v).carrier (PiXK D)
  /-- The defining condition of a `D-NF`-bridge: isomorphisms with the model conjugating
  `†φ^NF_⋇` to `φ^NF_⋇` (IUT I, Definition 4.6 (ii)). -/
  isNF : ∃ (f : ∀ j v, ((DJ j).non.comp v).C ≌ Dv D v) (E : Dcirc.C ≌ dCircModel D),
    ∀ j v, phiNF j v = (phiNFStarEps D (nonzeroAbsEquiv D.ℓ j) v).pull (f j v) E
  /-- The defining condition of a `D-Θ^ell`-bridge: isomorphisms with the model conjugating
  `†φ^Θell_±` to `φ^Θell_±` (IUT I, Definition 6.11 (ii)). -/
  isEll : ∃ (f : ∀ t v, ((DT t).non.comp v).C ≌ Dv D v) (E : DcircPm.C ≌ dCircPmModel D),
    ∀ t v, phiEll t v = (phiEllT D (T.chart t) v).pull (f t v) E

variable {D}

/-- **An isomorphism of `D-Θ^{±ell}NF`-Hodge theaters** (objects, `D`-part): an isomorphism of the
index groups, isomorphisms of the `D`-prime-strips of the capsules along it (the induced map on
`J = |T| ∖ {0}` is the identity), and equivalences of `†D^⊚`, `†D^⊚±`, compatible with the
bridges. -/
structure DHT.Iso (A B : DHT D) where
  /-- The isomorphism of `F_ℓ^±`-groups `T ≅ T'`. -/
  σ : GrpIso A.T B.T
  /-- The isomorphisms of the capsule `†D_T`. -/
  DT : ∀ t, (A.DT t).Iso (B.DT (σ.1 t))
  /-- The isomorphisms of the capsule `†D_J`. -/
  DJ : ∀ j, (A.DJ j).Iso (B.DJ j)
  /-- `†D^⊚ ≌ ‡D^⊚`. -/
  Dcirc : A.Dcirc.C ≌ B.Dcirc.C
  /-- `†D^⊚± ≌ ‡D^⊚±`. -/
  DcircPm : A.DcircPm.C ≌ B.DcircPm.C
  /-- Compatibility with the `D-NF`-bridges. -/
  compat_NF : ∀ j v, A.phiNF j v = (B.phiNF j v).pull ((DJ j).1 v) Dcirc
  /-- Compatibility with the `D-Θ^ell`-bridges. -/
  compat_Ell : ∀ t v, A.phiEll t v = (B.phiEll (σ.1 t) v).pull ((DT t).1 v) DcircPm

namespace DHT

/-- The identity isomorphism. -/
def Iso.refl (A : DHT D) : A.Iso A where
  σ := GrpIso.refl A.T
  DT t := DStrip.Iso.refl (A.DT t)
  DJ j := DStrip.Iso.refl (A.DJ j)
  Dcirc := CategoryTheory.Equivalence.refl
  DcircPm := CategoryTheory.Equivalence.refl
  compat_NF _ _ := (PolyMor.pull_refl _).symm
  compat_Ell _ _ := (PolyMor.pull_refl _).symm

/-- The composite isomorphism. -/
def Iso.trans {A B C : DHT D} (f : A.Iso B) (g : B.Iso C) : A.Iso C where
  σ := f.σ.trans g.σ
  DT t := (f.DT t).trans (g.DT (f.σ.1 t))
  DJ j := (f.DJ j).trans (g.DJ j)
  Dcirc := f.Dcirc.trans g.Dcirc
  DcircPm := f.DcircPm.trans g.DcircPm
  compat_NF j v := (f.compat_NF j v).trans
    ((congrArg (fun P => PolyMor.pull ((f.DJ j).1 v) f.Dcirc P) (g.compat_NF j v)).trans
      (PolyMor.pull_pull _ _ _ _ _))
  compat_Ell t v := (f.compat_Ell t v).trans
    ((congrArg (fun P => PolyMor.pull ((f.DT t).1 v) f.DcircPm P) (g.compat_Ell (f.σ.1 t) v)).trans
      (PolyMor.pull_pull _ _ _ _ _))

/-- Isomorphism of capsule members along an equality of indices. -/
def castIso {X : Type} (P : X → DStrip D) {a b : X} (h : a = b) : (P a).Iso (P b) :=
  h ▸ DStrip.Iso.refl (P a)

/-- The capsule part of the inverse isomorphism. -/
def Iso.symmDT {A B : DHT D} (f : A.Iso B) (s : B.T.carrier) :
    (B.DT s).Iso (A.DT (f.σ.symm.1 s)) :=
  (castIso B.DT (f.σ.1.toEquiv.apply_symm_apply s).symm).trans (f.DT (f.σ.symm.1 s)).symm

lemma Iso.compat_symm_Ell {A B : DHT D} (f : A.Iso B) (t : A.T.carrier) (s : B.T.carrier)
    (h : f.σ.1 t = s) (v : Vnon D) :
    B.phiEll s v = (A.phiEll t v).pull (((castIso B.DT h.symm).trans (f.DT t).symm).1 v)
      f.DcircPm.symm := by
  subst h
  rw [f.compat_Ell t v, PolyMor.pull_pull]
  refine (PolyMor.pull_refl _).symm.trans (PolyMor.pull_congr ?_ ?_ _)
  · exact (Functor.associator _ _ _ ≪≫ Functor.leftUnitor _ ≪≫ ((f.DT t).1 v).counitIso).symm
  · exact f.DcircPm.counitIso.symm

/-- The inverse isomorphism. -/
def Iso.symm {A B : DHT D} (f : A.Iso B) : B.Iso A where
  σ := f.σ.symm
  DT := f.symmDT
  DJ j := (f.DJ j).symm
  Dcirc := f.Dcirc.symm
  DcircPm := f.DcircPm.symm
  compat_NF j v := by
    rw [f.compat_NF j v, PolyMor.pull_pull]
    refine (PolyMor.pull_refl _).symm.trans (PolyMor.pull_congr ?_ ?_ _)
    · exact ((f.DJ j).1 v).counitIso.symm
    · exact f.Dcirc.counitIso.symm
  compat_Ell s v :=
    f.compat_symm_Ell (f.σ.symm.1 s) s (f.σ.1.toEquiv.apply_symm_apply s) v

variable (D)

/-- **The `D-Θ^{±ell}NF`-Hodge theater built from `D`** (`D`-part; IUT I, Examples 4.3, 4.4, 6.2,
6.3): the index group is `LabCusp^±(D^⊚±)`, the cusps of `X̲_K` (`labCuspPmCirc`), the strips are
the tautological `D`-prime-strips, the global categories are `B(C̲_K)⁰`, `B(X̲_K)⁰`, and the
bridges are the model bridges `phiNFStarEps`, `phiEllT`. -/
def ofThetaData : DHT D where
  T := labCuspPmCirc D
  DT _ := DStrip.ofThetaData D
  DJ _ := DStrip.ofThetaData D
  Dcirc := DCircCat.ofThetaData D
  DcircPm := DCircPmCat.ofThetaData D
  phiNF j v := phiNFStarEps D (nonzeroAbsEquiv D.ℓ j) v
  phiEll t v := phiEllT D ((labCuspPmCirc D).chart t) v
  isNF := ⟨fun _ _ => CategoryTheory.Equivalence.refl, CategoryTheory.Equivalence.refl,
    fun _ _ => (PolyMor.pull_refl _).symm⟩
  isEll := ⟨fun _ _ => CategoryTheory.Equivalence.refl, CategoryTheory.Equivalence.refl,
    fun _ _ => (PolyMor.pull_refl _).symm⟩

/-- The isomorphism of `F_ℓ^±`-groups given by the charts. -/
def chartIso (A B : PmGroup D.ℓ) : GrpIso A B := ⟨PmTorsor.Iso.mk' A B 1 0, rfl⟩

lemma chart_chartIso (A B : PmGroup D.ℓ) (t : A.carrier) :
    B.chart ((chartIso D A B).1 t) = A.chart t := by
  rw [(chartIso D A B).1.chart_apply]
  change sgn D.ℓ 1 * A.chart t + 0 = A.chart t
  simp

variable {D}

/-- **Any two `D-Θ^{±ell}NF`-Hodge theaters (objects, `D`-part) are isomorphic**, by an
isomorphism inducing the chart isomorphism of the index groups. -/
theorem nonempty_iso (A B : DHT D) : Nonempty (A.Iso B) := by
  obtain ⟨fA, EA, hA⟩ := A.isNF
  obtain ⟨gA, FA, kA⟩ := A.isEll
  obtain ⟨fB, EB, hB⟩ := B.isNF
  obtain ⟨gB, FB, kB⟩ := B.isEll
  refine ⟨⟨chartIso D A.T B.T,
    fun t => ⟨fun v => (gA t v).trans (gB ((chartIso D A.T B.T).1 t) v).symm,
      (DStrip.nonempty_iso (A.DT t) (B.DT ((chartIso D A.T B.T).1 t))).some.2⟩,
    fun j => ⟨fun v => (fA j v).trans (fB j v).symm,
      (DStrip.nonempty_iso (A.DJ j) (B.DJ j)).some.2⟩,
    EA.trans EB.symm, FA.trans FB.symm, fun j v => ?_, fun t v => ?_⟩⟩
  · rw [hA, hB]
    exact (PolyMor.pull_trans_symm_pull _ _ _ _ _).symm
  · rw [kA, kB, chart_chartIso]
    exact (PolyMor.pull_trans_symm_pull _ _ _ _ _).symm

/-! ### Cusp labels -/

variable (D) in
/-- **The cusp label of `j ∈ J`** (IUT I, Example 4.3 (iv), Definition 4.6 (ii)): the element of
`LabCusp(D^⊚)` (`labCuspCirc`, the nonzero cusps of `C̲_K` up to `±1`) with chart value
`nonzeroAbsEquiv j ∈ F_ℓ^⋇`, i.e. the label of the model component used for `j`. -/
def labNF (j : JStar D) : (labCuspCirc D).carrier :=
  (labCuspCirc D).chart.symm (nonzeroAbsEquiv D.ℓ j)

variable (D) in
/-- The index `1 ∈ F_ℓ^⋇` is labelled by the class of the cusp `ϵ` (IUT I, Example 4.5 (ii)). -/
theorem labNF_one : labNF D ((nonzeroAbsEquiv D.ℓ).symm 1) = epsClass D := by
  rw [labNF, Equiv.apply_symm_apply, Equiv.symm_apply_eq, chart_epsClass]

/-- **The `±`-cusp label of `t ∈ T`**: the cusp of `X̲_K` (`labCuspPmCirc`, `LabCusp^±(D^⊚±)`)
with the chart value of `t`, i.e. the label of the model component used for `t`. -/
def labEll (A : DHT D) (t : A.T.carrier) : (labCuspPmCirc D).carrier :=
  (labCuspPmCirc D).chart.symm (A.T.chart t)

variable (D) in
/-- In the theater built from `D`, the index `t` of the `D-Θ^ell`-capsule is its own cusp label:
the capsule is indexed by the cusps of `X̲_K`. -/
theorem ofThetaData_labEll (c : (labCuspPmCirc D).carrier) : (ofThetaData D).labEll c = c :=
  (labCuspPmCirc D).chart.symm_apply_apply c

/-- Isomorphisms preserve the `±`-cusp labels up to the sign of the isomorphism of index groups:
`chart (labEll (σ t)) = sign(σ) · chart (labEll t)`. -/
theorem Iso.chart_labEll {A B : DHT D} (f : A.Iso B) (t : A.T.carrier) :
    (labCuspPmCirc D).chart (B.labEll (f.σ.1 t)) =
      sgn D.ℓ f.σ.1.sign * (labCuspPmCirc D).chart (A.labEll t) := by
  simp only [labEll, Equiv.apply_symm_apply]
  rw [f.σ.1.chart_apply, f.σ.2, add_zero]

/-! ### Equivariance of the bridges -/

/-- **The `F_ℓ^⋇`-equivariance of the `D-NF`-bridge** of any theater (IUT I, Example 4.3 (iv),
transported along the isomorphisms of `isNF`): there is a poly-action of `F_ℓ^⋇` on `†D^⊚`
(`act c ∘ act c' = act (c c')`, from `Aut(C̲_K)/Aut_ϵ(C̲_K) ≅ F_ℓ^⋇`, `actStar_comp`) such that
post-composing the component at `j` with `act c` gives the component at `j c`, up to an
isomorphism of the `D`-prime-strips `†D_j ≅ †D_{jc}`. Named inputs as in `exists_normCK_eq`. -/
theorem phiNF_equivariant (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (A : DHT D) :
    ∃ act : FlStar D.ℓ → PolyMor A.Dcirc.C A.Dcirc.C (PiCK D) (PiCK D),
      (∀ c c', (act c).comp (act c') = act (c * c')) ∧
      ∀ (j j' : JStar D) (c : FlStar D.ℓ),
        nonzeroAbsEquiv D.ℓ j' = nonzeroAbsEquiv D.ℓ j * c →
        ∃ g : ∀ v, ((A.DJ j).non.comp v).C ≌ ((A.DJ j').non.comp v).C,
          ∀ v, (A.phiNF j v).comp (act c) =
            (A.phiNF j' v).pull (g v) CategoryTheory.Equivalence.refl := by
  obtain ⟨f, E, h⟩ := A.isNF
  have h1 : ∀ c c', ((actStar D c).pull E E).comp ((actStar D c').pull E E) =
      (actStar D (c * c')).pull E E := fun c c' => by
    rw [← PolyMor.pull_comp, actStar_comp D hEl hS hDGC hj]
  have h2 : ∀ (j j' : JStar D) (c : FlStar D.ℓ),
      nonzeroAbsEquiv D.ℓ j' = nonzeroAbsEquiv D.ℓ j * c → ∀ v,
        (A.phiNF j v).comp ((actStar D c).pull E E) =
          (A.phiNF j' v).pull ((f j v).trans (f j' v).symm) CategoryTheory.Equivalence.refl := by
    intro j j' c hc v
    have e : (phiNFStarEps D (nonzeroAbsEquiv D.ℓ j) v).comp (actStar D c) =
        phiNFStarEps D (nonzeroAbsEquiv D.ℓ j * c) v :=
      congrFun (phiNFStarEps_postcomp D hEl hS hDGC hj (nonzeroAbsEquiv D.ℓ j) c) v
    rw [h, h, ← PolyMor.pull_comp, e, hc, PolyMor.pull_pull]
    exact PolyMor.pull_congr (E₁ := f j v) (E₁' := ((f j v).trans (f j' v).symm).trans (f j' v))
      (E₂ := E) (E₂' := CategoryTheory.Equivalence.refl.trans E)
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (f j' v).counitIso ≪≫
        Functor.rightUnitor _).symm (Functor.leftUnitor _).symm _
  exact ⟨fun c => (actStar D c).pull E E, h1,
    fun j j' c hc => ⟨fun v => (f j v).trans (f j' v).symm, h2 j j' c hc⟩⟩

/-- **The translation-equivariance of the `D-Θ^ell`-bridge** of any theater (transported along the
isomorphisms of `isEll`): for isomorphisms `f`, `E` with the model conjugating `†φ^Θell_±` to
`φ^Θell_±`, the transports `act b` of the cusp translations `actEll D b` along `E` form an
action of `F_ℓ` on `†D^⊚±` (`act b ∘ act b' = act (b + b')`, `act 0` the transport of
`Aut_csp(D^⊚±)`, `actEll_zero`), and post-composing the component at `t` with `act b` **is** the
component at `t'` whenever `chart t' = chart t + b`, up to the isomorphism `f t ⋙ (f t')⁻¹` of the
`D`-prime-strips `†D_t ≅ †D_{t'}` (from `phiEllT_comp`). -/
theorem phiEll_equivariant (A : DHT D) :
    ∃ (f : ∀ t v, ((A.DT t).non.comp v).C ≌ Dv D v) (E : A.DcircPm.C ≌ dCircPmModel D),
      (∀ t v, A.phiEll t v = (phiEllT D (A.T.chart t) v).pull (f t v) E) ∧
      (∀ b b', ((actEll D b).pull E E).comp ((actEll D b').pull E E) =
        (actEll D (b + b')).pull E E) ∧
      ∀ (t t' : A.T.carrier) (b : ZMod D.ℓ), A.T.chart t' = A.T.chart t + b → ∀ v,
        (A.phiEll t v).comp ((actEll D b).pull E E) =
          (A.phiEll t' v).pull ((f t v).trans (f t' v).symm) CategoryTheory.Equivalence.refl := by
  obtain ⟨f, E, h⟩ := A.isEll
  refine ⟨f, E, h, fun b b' => by rw [← PolyMor.pull_comp, actEll_comp], ?_⟩
  intro t t' b hb v
  rw [h, h, ← PolyMor.pull_comp, phiEllT_comp, ← hb, PolyMor.pull_pull]
  exact PolyMor.pull_congr (E₁ := f t v) (E₁' := ((f t v).trans (f t' v).symm).trans (f t' v))
    (E₂ := E) (E₂' := CategoryTheory.Equivalence.refl.trans E)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (f t' v).counitIso ≪≫
      Functor.rightUnitor _).symm (Functor.leftUnitor _).symm _

end DHT

end Iut.Multiradial.Theater
