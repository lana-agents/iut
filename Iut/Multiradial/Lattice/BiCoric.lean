/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Lattice.Lattice
import Iut.Multiradial.LogShell.Kummer

/-!
# Bi-coricity of the `D⊢`-prime-strips of the log-theta-lattice (MR30 Phase I, WP-Λ2)

IUT III, Theorem 1.5 (iii) (`references/iut3.txt`, l.2786–2876): "the poly-isomorphisms of (i)
[…], (ii) induce, respectively, poly-isomorphisms of `F⊢×μ`-prime-strips
`… ⥲ F⊢×μ_△(n,mD_≻) ⥲ F⊢×μ_△(n,m+1D_≻) ⥲ …`, `… ⥲ F⊢×μ_△(n,mD⊢_△) ⥲ F⊢×μ_△(n+1,mD⊢_△) ⥲ …`
[…] In particular, by composing these isomorphisms, one obtains poly-isomorphisms of
`F⊢×μ`-prime-strips `F⊢×μ_△(n,mD⊢_△) ⥲ F⊢×μ_△(n′,m′D⊢_△)` for arbitrary `n′, m′ ∈ ℤ`."
IUT III, Theorem 3.11 (i), last clause (l.9040–9053): the étale-picture poly-isomorphisms
`Prc(n,∘D⊢_T) ⥲ Prc(n′,∘D⊢_T)`, `n,∘R^LGP ⥲ n′,∘R^LGP` "are, moreover, compatible with the
bi-coricity poly-isomorphisms `n,∘D⊢_0 ⥲ n′,∘D⊢_0` of Theorem 1.5, (iii) [cf. also [IUTchII],
Corollaries 4.10, (iv); 4.11, (i)]". IUT II, Cor. 4.10 (iv), last sentence (`references/iut2.txt`,
l.9804–9812): the full poly-isomorphism of `F⊢×μ`-prime-strips "induces […] the full
poly-isomorphism `†D⊢_△ ⥲ ‡D⊢_△` between the associated `D⊢`-prime-strips".

Everything here is at the level of the **`V^non`-parts of the `D⊢`-prime-strips** (the
poly-isomorphisms of `D⊢_△` induced by those of the `F⊢×μ`-prime-strips; IUT II, Def. 4.9 (vii)).
`V^arc` is not covered: WP-T's `F^{⊢×μ}`-strips do not record the `TM^⊢`-objects at `V^arc`, so
the horizontal arrows induce nothing there.

## What is constructed, and from which inputs

* **`liftFmu D v α`**: the automorphism `(α, liftUnits (kumFmu L_v) α)` of the
  `F^{⊢×μ}`-constituent `G_v ↷ O^{×μ}_{\bar{ℚ}_p}` (`fmuModel D v`) lifting `α ∈ Aut(G_v)`. Uses
  the group-theoretic `O^{×μ}(G_v)` of WP-A1 (`LogShell.OxMuG`, functorial in `Aut(G_v)`) and its
  `G_v`-equivariant identification `kumFmu` with `O^{×μ}_{\bar{ℚ}_p}` (local class field theory,
  `oxMuGalEquiv`). No named hypothesis.
* **`TriIso D`**: the isomorphisms of the `V^non`-part of `n,mD⊢_△`. The `D⊢`-prime-strip
  `n,mD⊢_△` of every vertex is the tautological `DVdashStrip.ofThetaData D`, **by construction**:
  WP-T's strips (on which the horizontal arrows act) are built from `D`, not from the vertices.
* **`horizVdash L`**: the isomorphism of `D⊢_△` induced by an element `L` of a horizontal arrow.
  It depends on `L` only through its `G_v`-parts `dLink L`.
* **`vertVdash h L`**: the isomorphism of `D⊢_△` induced by an element `L` of a vertical arrow.
  It depends on `L` only through the class `(HTLogLink.toD L).1 : †D_> ⥲ ‡D_>` it lies over. That
  class is mono-analyticised (`isoClassToVdash`, a descent of `DComp.isoToVdash` to classes) and
  read on `D⊢_△` through the identification `vdashTaut`, which involves no choice. The paper goes
  through `Ψ_cns(n,mD_≻)` and the identification `F⊢_△(n,mD_≻) ≅ F⊢_>(n,mD_>)`. The Lean Hodge
  theaters have no `D_≻`, so the `D_>`-side is used directly. It needs the inputs of `h` (Lemma
  1.3.8 for `Π_v` and `Π_v ↠ G_v`), as WP-Λ's `dVdash` does.
* **`biCoric h a b`**: the bi-coricity poly-isomorphism `n,mD⊢_△ ⥲ n′,m′D⊢_△`. It is the set of
  composites, along paths of the lattice from `a` to `b` (`Path`), of the isomorphisms that the
  elements of the arrows induce (`Step`: vertical, horizontal, inverses).
* **`restrict0 f`**: the isomorphism `n,∘D⊢_0 ⥲ n′,∘D⊢_0` induced by an isomorphism of processions.
  It is the component at the unique label `0` of the first capsule `S^±_1 = {0}`.
* **`triLogShell c`, `biCoricLogShell h a b`**: the bijections of WP-A1's log-shells
  `I_{n,mD⊢_△} = ∏_{v ∈ V^non} 𝓘(D⊢_v)` induced by the bi-coricity poly-isomorphisms
  (Thm. 1.5 (iv), `D⊢` row).

## Results, and how they hold

* `horiz_dLink_surjective`: IUT II, Cor. 4.10 (iv), last sentence, at the level of the `G_v`.
  **Proved**: WP-T's `dLink_surjective_onto` reduces it to `liftFmu`.
* `horizVdash_surjective`: a horizontal arrow induces the **full** poly-isomorphism of `D⊢_△`
  (IUT II, Cor. 4.10 (iv), `V^non`). **Proved** from `horiz_dLink_surjective` and [Mzk2],
  Prop. 3.2 (`orbitEquivRecon_of_profinite`).
* `vertVdash_image`: the isomorphisms induced by a vertical arrow are the mono-analyticisations of
  **all** isomorphisms of `D`-prime-strips `n,mD_> ⥲ n,m+1D_>`. From `vertCoric` (WP-Λ, IUT I,
  Cor. 5.3 (ii) under `h`). The comparison "strictly smaller" of Thm. 1.5 (iii) (non-geometric
  automorphisms of `G_v`, [AbsTopIII] §I3) is **not** stated.
* `biCoric_eq_univ`: the bi-coricity poly-isomorphisms of `D⊢_△` are **full** (IUT II, Cor. 4.11
  (i)). **Proved** from `horizVdash_surjective` and the existence of paths (`exists_path`, which
  uses `vert_nonempty`). The vertical arrows enter only through the existence of paths, because
  one horizontal arrow already induces the full poly-isomorphism.
* `restrict0_etalePicture` (IUT III, Thm. 3.11 (i), last clause, `D⊢` level): the étale-picture
  poly-isomorphism induces on `n,∘D⊢_0` exactly `biCoric h (n, 0) (n′, 0)`. **Proved**, from
  `biCoric_eq_univ` and the surjectivity of `restrict0`. Since both sides are full, the content
  is `biCoric_eq_univ`. `Main.lean` (`thm311_i`) adds the compatibility with `n,∘R^LGP`.
* `biCoricLogShell_eq`, `biCoricLogShell_trans` (Thm. 1.5 (iv), `D⊢` row): the induced
  poly-isomorphisms of log-shells are those induced by all isomorphisms of `D⊢_△`, and they
  compose. This is functoriality of WP-A1's log-shells together with `biCoric_eq_univ`.

## Not done

The `F⊢×μ`-level of Thm. 1.5 (iii) is not done: the strips `F⊢×μ_△(n,mD⊢_△)` as a functorial
algorithm in `D⊢`, the Kummer isomorphisms `n,mF⊢×μ_△ ⥲ F⊢×μ_△(n,mD⊢_△)`, and "strictly
smaller". The `F^{⊢×μ}` row of (iv) and its compatibility with Prop. 1.2 (viii) are not done.
Neither are `V^arc` and Thm. 1.5 (v). Prop. 1.3 (iii) is only restated for (viii)
(`prop13_iii_viii`).
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory Iut.Frobenioid Iut.Reconstruction PrimeStrip Theater ThetaLink LogShell

/-! ### Lifting automorphisms of a group to its group-theoretic `O^{×μ}` -/

section Lift

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type} [CommMonoid M] [MulDistribMulAction G M]

/-- **The automorphism of `M` induced by `α ∈ Aut(G)`** through an identification
`e : O^{×μ}(G) ≅ M` of the group-theoretic `O^{×μ}(G)` (`LogShell.OxMuG`, constructed from `G`
alone) with `M`: `e ∘ O^{×μ}(α) ∘ e⁻¹`. -/
def liftUnits (e : OxMuG G ≃* M) (α : G ≃ₜ* G) : M ≃* M :=
  e.symm.trans ((oxMuMap α).trans e)

/-- **The induced automorphism is `α`-equivariant** if `e` is `G`-equivariant (functoriality of
`O^{×μ}(−)`, `oxMuMap_conj`). -/
theorem liftUnits_smul (e : OxMuG G ≃* M)
    (he : ∀ g a, e (oxMuMap (conjCont g) a) = g • e a) (α : G ≃ₜ* G) (g : G) (m : M) :
    liftUnits e α (g • m) = α g • liftUnits e α m := by
  obtain ⟨a, rfl⟩ := e.surjective m
  simp only [liftUnits, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [← he, MulEquiv.symm_apply_apply, oxMuMap_conj, he]

end Lift

section Kum

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] K]

/-- **`O^{×μ}(G_K) ≅ O^{×μ}_{\bar{ℚ}_p}`** for `G_K = Gal(\bar{ℚ}_p/K)`: local class field theory
(`oxMuGalEquiv`, from `unitsBarEquiv`) followed by the identification of the two models of
`O^{×μ}_{\bar{ℚ}_p}` (`LogLink.oxMuEquiv`). -/
def kumFmu : OxMuG (PAdicGalois.GK p K) ≃* OxMuBar p :=
  (oxMuGalEquiv p K (PadicAlgCl p)).trans (LogLink.oxMuEquiv p).symm

/-- **`kumFmu` is `G_K`-equivariant** (`oxMuGalEquiv_conj`, `LogLink.oxMuEquiv_smul`). -/
theorem kumFmu_conj (σ : PAdicGalois.GK p K) (a : OxMuG (PAdicGalois.GK p K)) :
    kumFmu K (oxMuMap (conjCont σ) a) = σ • kumFmu K a := by
  apply (LogLink.oxMuEquiv p).injective
  have h1 := LogLink.oxMuEquiv_smul p K σ
    ((LogLink.oxMuEquiv p).symm (oxMuGalEquiv p K (PadicAlgCl p) a))
  have h2 : oxMuGalEquiv p K (PadicAlgCl p) (oxMuMap (conjCont σ) a) =
      galMu σ (oxMuGalEquiv p K (PadicAlgCl p) a) := oxMuGalEquiv_conj σ a
  change LogLink.oxMuEquiv p ((LogLink.oxMuEquiv p).symm
      (oxMuGalEquiv p K (PadicAlgCl p) (oxMuMap (conjCont σ) a))) =
    LogLink.oxMuEquiv p (σ • (LogLink.oxMuEquiv p).symm (oxMuGalEquiv p K (PadicAlgCl p) a))
  refine ((MulEquiv.apply_symm_apply _ _).trans h2).trans (Eq.trans ?_ h1.symm)
  exact congrArg (galMu σ) (MulEquiv.apply_symm_apply _ _).symm

end Kum

variable (D : InitialThetaData.{0})

section Horiz

attribute [local instance] finiteDimensional_Lv_rigid

/-- **Every automorphism of `G_v` lifts to an automorphism of the `F^{⊢×μ}`-constituent
`G_v ↷ O^{×μ}_{\bar{ℚ}_p}`** (`fmuModel D v`): `α ↦ (α, liftUnits (kumFmu L_v) α)`. -/
def liftFmu (v : Vnon D) (α : Gv D v ≃ₜ* Gv D v) : (fmuModel D v).Iso (fmuModel D v) :=
  ⟨α, liftUnits (kumFmu (Lv D v)) α, liftUnits_smul _ (kumFmu_conj (Lv D v)) α⟩

variable {D}

/-- **IUT II, Corollary 4.10 (iv), last sentence, at the level of the groups `G_v`, `v ∈ V^non`**:
the `G_v`-parts (`dLink`) of the elements of a horizontal arrow of the log-theta-lattice are
**all** families of automorphisms of the `G_v`. Proved: WP-T's `dLink_surjective_onto` reduces
this to lifting automorphisms of `G_v` to `O^{×μ}`, which is `liftFmu`. -/
theorem horiz_dLink_surjective (a : ℤ × ℤ) (α : ∀ v, Gv D v ≃ₜ* Gv D v) :
    ∃ L ∈ horiz D a, ∀ v, dLink L v = α v :=
  (dLink_surjective_onto 1 α).2 fun v => ⟨liftFmu D v (α v), rfl⟩

end Horiz

/-! ### The `D⊢`-prime-strip `n,mD⊢_△` and the isomorphisms induced by the arrows -/

/-- **The isomorphisms of the `V^non`-part of `n,mD⊢_△`**, the `D⊢`-prime-strip of the
`F⊢`-prime-strip `n,mF⊢_△` of a vertex (IUT II, Cor. 4.10 (i); IUT III, Thm. 1.5 (iii)): classes
of equivalences of the constituents `D⊢_v = B(G_v)⁰`, `v ∈ V^non` (IUT I, §0). WP-T's
`F^{⊩▶×μ}`-strips are built from `D`, so the `D⊢`-prime-strip of every vertex is the tautological
one `DVdashStrip.ofThetaData D` (**by construction**, as for `coricProc`). -/
abbrev TriIso : Type := (DVdashStripNon.ofThetaData D).IsoClass (DVdashStripNon.ofThetaData D)

namespace TriIso

variable {D}

/-- The identity. -/
def refl : TriIso D := fun _ => CatIsom.refl _

/-- The composite. -/
def trans (a b : TriIso D) : TriIso D := fun v => (a v).trans (b v)

/-- The inverse. -/
def symm (a : TriIso D) : TriIso D := fun v => (a v).symm

theorem refl_trans (a : TriIso D) : refl.trans a = a :=
  funext fun v => CatIsom.refl_trans (a v)

theorem trans_refl (a : TriIso D) : a.trans refl = a :=
  funext fun v => CatIsom.trans_refl (a v)

theorem trans_assoc (a b c : TriIso D) : (a.trans b).trans c = a.trans (b.trans c) :=
  funext fun v => CatIsom.trans_assoc (a v) (b v) (c v)

theorem trans_symm (a : TriIso D) : a.trans a.symm = refl :=
  funext fun v => CatIsom.trans_symm (a v)

theorem symm_trans (a : TriIso D) : a.symm.trans a = refl :=
  funext fun v => CatIsom.symm_trans (a v)

theorem symm_refl : (refl : TriIso D).symm = refl := by
  rw [← trans_refl (refl : TriIso D).symm, symm_trans]

end TriIso

variable {D}

/-- **The isomorphism of `D⊢`-prime-strips induced by an element `L` of a horizontal arrow**
(IUT II, Cor. 4.10 (iv), last sentence; `V^non`-part): at `v`, the class of the equivalence
`B(G_v)⁰ ≌ B(G_v)⁰` induced by the `G_v`-part `dLink L v` of `L`. Depends on `L` only through
`dLink L`. -/
def horizVdash {C : NNRealˣ} (L : (thetaPilotData D C).SIso (qPilotData D)) : TriIso D :=
  fun v => CatIsom.mk (OrbitObj.equivOfIso (dLink L v))

/-- **IUT II, Cor. 4.10 (iv), last sentence (`V^non`-part)**: a horizontal arrow of the
log-theta-lattice induces the **full** poly-isomorphism of the `D⊢`-prime-strips `n,mD⊢_△ ⥲
n+1,mD⊢_△`. Proved: every class of equivalences of `B(G_v)⁰` comes from an automorphism of `G_v`
([Mzk2], Prop. 3.2, `orbitEquivRecon_of_profinite`), and every family of automorphisms of the
`G_v` is the `G_v`-part of an element of the arrow (`horiz_dLink_surjective`). -/
theorem horizVdash_surjective (a : ℤ × ℤ) (c : TriIso D) :
    ∃ L ∈ horiz D a, horizVdash L = c := by
  have hc : ∀ v, ∃ σ : Gv D v ≃ₜ* Gv D v, c v = CatIsom.mk (OrbitObj.equivOfIso σ) := by
    intro v
    obtain ⟨e, he⟩ := CatIsom.mk_surjective (c v)
    obtain ⟨σ, ⟨i⟩⟩ := orbitEquivRecon_of_profinite (G₁ := Gv D v) (G₂ := Gv D v) e
    exact ⟨σ, he.symm.trans (CatIsom.mk_eq_mk.2 ⟨i⟩)⟩
  choose σ hσ using hc
  obtain ⟨L, hL, hLσ⟩ := horiz_dLink_surjective a σ
  refine ⟨L, hL, funext fun v => ?_⟩
  change CatIsom.mk (OrbitObj.equivOfIso (dLink L v)) = c v
  rw [hLσ v, hσ v]

/-! ### The vertical arrows: mono-analyticisation of the induced isomorphisms of `†D_>` -/

/-- **The mono-analyticisation on classes of equivalences** (IUT I, Def. 4.1 (iv); IUT I, §0):
`DComp.isoToVdash` (the restriction `†D_v ≌ ‡D_v ↦ †D⊢_v ≌ ‡D⊢_v`) respects natural isomorphism
of functors, hence descends to classes. -/
def isoClassToVdash {v : Vnon D} {X Y : DComp D v} :
    CatIsom X.C Y.C → CatIsom X.vdashCat Y.vdashCat :=
  Quotient.map (sa := equivSetoid _ _) (sb := equivSetoid _ _) DComp.isoToVdash
    fun _ _ ⟨i⟩ => ⟨((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft (ObjectProperty.ι _) i)⟩

section Vert

variable (h : Phase1StripHyp D)

/-- **The natural identification `D⊢_>(n,mD_>) ≅ n,mD⊢_△` at `v ∈ V^non`** (IUT III, Thm. 1.5
(iii): "natural identification isomorphism `F⊢_△(n,mD_≻) ⥲ F⊢_>(n,mD_>)`"): the mono-analyticisation
of the `D`-prime-strip `†D_>` of the vertex (`dVdash h a`, WP-Λ) is identified with the tautological
`D⊢_v = B(G_v)⁰` through the equivalences of its definition (`transportModelEquiv` at the identity
of `D_v = B^temp(Π_v)⁰`, then `vdashModelEquiv`, the pull-back along `Π_v ↠ G_v`). No choice.
Uses the inputs at `v` of `h` (Lemma 1.3.8 for `Π_v`, `Π_v ↠ G_v`), as `dVdash` does. -/
def vdashTaut (a : ℤ × ℤ) (v : Vnon D) : ((dVdash h a).non.comp v).C ≌ DVdash D v :=
  (transportModelEquiv (isVdashObj_autoInvariant D v ⟨h.1 v, fun hv => (h.2 v hv).1⟩)
    CategoryTheory.Equivalence.refl).trans (vdashModelEquiv D v (h.piToGQuotient v))

/-- **The isomorphism of `D⊢`-prime-strips induced by an element `L` of a vertical arrow**
(IUT III, Thm. 1.5 (iii), first line of the fifth display, at the level of `D⊢`-prime-strips;
`V^non`-part): the class `Ξ_>` of isomorphisms `†D_> ⥲ ‡D_>` that `L` lies over
(`HTLogLink.toD`, IUT III, Prop. 1.3 (ii)), mono-analyticised (`isoClassToVdash`) and read on
`n,mD⊢_△` through `vdashTaut`. Depends on `L` only through `(HTLogLink.toD L).1`. The paper goes
through `Ψ_cns(n,mD_≻)` (IUT II, Cor. 4.5 (iii)); the Lean Hodge theaters have no `D_≻`, and the
identification `≻ ↦ >` (IUT II, Cor. 4.10 (i), Remark 3.8.2 (ii)) is used instead. -/
def vertVdash {a : ℤ × ℤ} (L : HTLogLink (ht D a) (ht D (a.1, a.2 + 1))) : TriIso D :=
  fun v => (CatIsom.mk (vdashTaut h a v)).symm.trans
    ((isoClassToVdash ((HTLogLink.toD L).1.1 v)).trans (CatIsom.mk (vdashTaut h (a.1, a.2 + 1) v)))

/-- **The `D⊢`-isomorphisms induced by a vertical arrow are the mono-analyticisations of all
isomorphisms of `D`-prime-strips** `n,mD_> ⥲ n,m+1D_>` (IUT III, Thm. 1.5 (i), (iii)): from the
vertical coricity `vertCoric` (IUT I, Cor. 5.3 (ii)). -/
theorem vertVdash_image (a : ℤ × ℤ) :
    vertVdash h '' vert D a =
      {c | ∃ Ξ : (ht D a).theta.toD.IsoClass (ht D (a.1, a.2 + 1)).theta.toD,
      c = fun v => (CatIsom.mk (vdashTaut h a v)).symm.trans
        ((isoClassToVdash (Ξ.1 v)).trans (CatIsom.mk (vdashTaut h (a.1, a.2 + 1) v)))} := by
  ext c
  constructor
  · rintro ⟨L, -, rfl⟩
    exact ⟨(HTLogLink.toD L).1, rfl⟩
  · rintro ⟨Ξ, rfl⟩
    obtain ⟨d⟩ := nonempty_toD (ht D a) (ht D (a.1, a.2 + 1))
    obtain ⟨L, hL, hLΞ⟩ := (vertCoric h a).1.symm ▸ Set.mem_univ (Ξ, d.2)
    refine ⟨L, hL, ?_⟩
    unfold vertVdash
    rw [hLΞ]
    rfl

/-! ### The bi-coricity poly-isomorphisms (IUT III, Thm. 1.5 (iii)) -/

/-- **One arrow of the log-theta-lattice, read on `D⊢_△`**: the isomorphisms `n,mD⊢_△ ⥲ ‡D⊢_△`
induced by an element of a vertical arrow (`vertVdash`) or of a horizontal arrow (`horizVdash`),
and their inverses (poly-isomorphisms are invertible). -/
inductive Step : ℤ × ℤ → ℤ × ℤ → TriIso D → Prop
  | vert {a : ℤ × ℤ} (L : HTLogLink (ht D a) (ht D (a.1, a.2 + 1))) (hL : L ∈ vert D a) :
      Step a (a.1, a.2 + 1) (vertVdash h L)
  | horiz {a : ℤ × ℤ} (L : (thetaPilotData D 1).SIso (qPilotData D)) (hL : L ∈ horiz D a) :
      Step a (a.1 + 1, a.2) (horizVdash L)
  | symm {a b : ℤ × ℤ} {c : TriIso D} : Step a b c → Step b a c.symm

/-- **Composites along paths of the log-theta-lattice** of the isomorphisms induced by the
arrows. -/
inductive Path : ℤ × ℤ → ℤ × ℤ → TriIso D → Prop
  | nil (a : ℤ × ℤ) : Path a a TriIso.refl
  | cons {a b b' : ℤ × ℤ} {c d : TriIso D} : Path a b c → Step h b b' d → Path a b' (c.trans d)

/-- **The bi-coricity poly-isomorphism `n,mD⊢_△ ⥲ n′,m′D⊢_△`** (IUT III, Thm. 1.5 (iii): "by
composing these isomorphisms, one obtains poly-isomorphisms … for arbitrary `n′, m′ ∈ ℤ`"; at the
level of the `D⊢`-prime-strips, `V^non`-part): the set of all composites, along paths of the
lattice from `a` to `b`, of isomorphisms induced by the vertical and horizontal arrows. -/
def biCoric (a b : ℤ × ℤ) : Set (TriIso D) := {c | Path h a b c}

theorem Step.horiz' (b : ℤ × ℤ) (c : TriIso D) : Step h b (b.1 + 1, b.2) c := by
  obtain ⟨L, hL, rfl⟩ := horizVdash_surjective b c
  exact Step.horiz L hL

theorem Step.vert' (b : ℤ × ℤ) : ∃ c, Step h b (b.1, b.2 + 1) c := by
  obtain ⟨L, hL⟩ := vert_nonempty h b
  exact ⟨_, Step.vert L hL⟩

/-- Every vertex can be reached from every other one. -/
theorem exists_path (a b : ℤ × ℤ) : ∃ c, Path h a b c := by
  let R : ℤ × ℤ → Prop := fun b => ∃ c, Path h a b c
  have h1 : ∀ b, R b → R (b.1 + 1, b.2) := fun b ⟨c, p⟩ =>
    ⟨_, Path.cons p (Step.horiz' h b TriIso.refl)⟩
  have h1' : ∀ b, R b → R (b.1 - 1, b.2) := fun b ⟨c, p⟩ => by
    have s := Step.symm (Step.horiz' h (b.1 - 1, b.2) TriIso.refl)
    have e : ((b.1 - 1, b.2).1 + 1, (b.1 - 1, b.2).2) = b := by ext <;> simp
    rw [e] at s
    exact ⟨_, Path.cons p s⟩
  have h2 : ∀ b, R b → R (b.1, b.2 + 1) := fun b ⟨c, p⟩ =>
    let ⟨d, s⟩ := Step.vert' h b
    ⟨_, Path.cons p s⟩
  have h2' : ∀ b, R b → R (b.1, b.2 - 1) := fun b ⟨c, p⟩ => by
    obtain ⟨d, s⟩ := Step.vert' h (b.1, b.2 - 1)
    have s := Step.symm s
    have e : ((b.1, b.2 - 1).1, (b.1, b.2 - 1).2 + 1) = b := by ext <;> simp
    rw [e] at s
    exact ⟨_, Path.cons p s⟩
  have hx : ∀ n : ℤ, R (a.1 + n, a.2) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨_, by simpa using Path.nil a⟩
    | succ k ih => simpa [add_assoc] using h1 _ ih
    | pred k ih => simpa [sub_eq_add_neg, add_assoc] using h1' _ ih
  have hy : ∀ n m : ℤ, R (a.1 + n, a.2 + m) := by
    intro n m
    induction m using Int.induction_on with
    | zero => simpa using hx n
    | succ k ih => simpa [add_assoc] using h2 _ ih
    | pred k ih => simpa [sub_eq_add_neg, add_assoc] using h2' _ ih
  simpa using hy (b.1 - a.1) (b.2 - a.2)

/-- **The bi-coricity poly-isomorphisms of `D⊢`-prime-strips are full** (`V^non`-part; IUT II,
Cor. 4.11 (i): "a chain of full poly-isomorphisms `… ⥲ nD⊢_△ ⥲ (n+1)D⊢_△ ⥲ …`"; IUT III,
Thm. 1.5 (iii)). Proved from the fullness of the horizontal arrows on `D⊢_△`
(`horizVdash_surjective`) and the existence of paths (which uses `vert_nonempty`, i.e. IUT I,
Cor. 5.3 (ii) under `h`). The vertical arrows enter only through the existence of paths: since
one horizontal arrow already induces the full poly-isomorphism, the composites are all
isomorphisms; this is also the paper's situation (the `D⊢_△` are horizontally coric). -/
theorem biCoric_eq_univ (a b : ℤ × ℤ) : biCoric h a b = Set.univ := by
  refine Set.eq_univ_of_forall fun c => ?_
  obtain ⟨c₀, p⟩ := exists_path h a b
  have s₁ := Step.horiz' h b (c₀.symm.trans c)
  have s₂ := Step.symm (Step.horiz' h b TriIso.refl)
  have q := Path.cons (Path.cons p s₁) s₂
  rwa [TriIso.symm_refl, TriIso.trans_refl, ← TriIso.trans_assoc, TriIso.trans_symm,
    TriIso.refl_trans] at q


/-! ### `n,∘D⊢_0` and the étale-picture (IUT III, Thm. 3.11 (i), last clause) -/

/-- The capsule `S^±_1 = {0}` of a procession (the first capsule, with one component). -/
def capsule0 (D : InitialThetaData.{0}) : Fin (lstar D + 1) := ⟨0, Nat.succ_pos _⟩

/-- The label `0` of the capsule `S^±_1 = {0}`. -/
def label0 (D : InitialThetaData.{0}) : Fin ((capsule0 D : ℕ) + 1) := ⟨0, Nat.succ_pos _⟩

/-- **The isomorphism `n,∘D⊢_0 ⥲ n′,∘D⊢_0` induced by an isomorphism of processions**
`Prc(n,∘D⊢_T) ⥲ Prc(n′,∘D⊢_T)` (`V^non`-part): its component at the unique label `0` of the first
capsule `S^±_1 = {0}` (IUT I, Prop. 6.9). Every isomorphism of processions fixes this label (the
capsule has one element), so the restriction is defined for all of them. The component strips of
`coricProc D n` are the tautological `D⊢`-prime-strip, which is `n,mD⊢_△` (see `TriIso`). -/
def restrict0 {n n' : ℤ} (f : coricProc D n ⟶ coricProc D n') : TriIso D :=
  (Procession.Hom.iso f (capsule0 D) (label0 D)).hom.1

/-- **Every isomorphism of `n,∘D⊢_0` is the restriction of an isomorphism of processions**
(the one that is this isomorphism at every component, with trivial bijections of labels). -/
theorem restrict0_surjective (n n' : ℤ) (c : TriIso D) :
    ∃ f : coricProc D n ⟶ coricProc D n', restrict0 f = c := by
  let g : DVdashStrip.ofThetaData D ⟶ DVdashStrip.ofThetaData D :=
    (show (DVdashStrip.ofThetaData D).IsoClass (DVdashStrip.ofThetaData D) from
      (c, fun _ => TMVdash.Iso.refl _))
  let f : Procession.Hom (coricProc D n) (coricProc D n') :=
    ⟨fun _ => Equiv.refl _, fun _ _ => (Groupoid.isoEquivHom _ _).symm g⟩
  exact ⟨f, rfl⟩

/-- **IUT III, Thm. 3.11 (i), last clause, at the level of `D⊢`-prime-strips (`V^non`-part)**:
the étale-picture poly-isomorphisms `Prc(n,∘D⊢_T) ⥲ Prc(n′,∘D⊢_T)` induce on `n,∘D⊢_0` exactly
the bi-coricity poly-isomorphism `n,∘D⊢_0 ⥲ n′,∘D⊢_0` of Thm. 1.5 (iii) (here for the vertices
`(n, 0)`, `(n′, 0)`; by `biCoric_eq_univ` it does not depend on the heights). Proved from
`biCoric_eq_univ` and `restrict0_surjective`. -/
theorem restrict0_etalePicture (n n' : ℤ) :
    restrict0 '' etalePicture D n n' = biCoric h (n, 0) (n', 0) := by
  rw [biCoric_eq_univ]
  exact Set.eq_univ_of_forall fun c =>
    let ⟨f, hf⟩ := restrict0_surjective n n' c
    ⟨f, Set.mem_univ _, hf⟩

/-! ### Theorem 1.5 (iv): the bi-coric mono-analytic log-shells (`D⊢` row) -/

variable (D) in
/-- **The mono-analytic log-shell `I_{n,mD⊢_△}`** (IUT III, Thm. 1.5 (iv); Prop. 1.2 (ix)):
WP-A1's `∏_{v ∈ V^non} 𝓘(D⊢_v)` of the `D⊢`-prime-strip `n,mD⊢_△` (the tautological one, see
`TriIso`; the same type for every vertex). -/
abbrev TriLogShell : Type := ∀ v : Vnon D, LogShellV ((DVdashStrip.ofThetaData D).non.comp v)

/-- **The bijection of log-shells induced by an isomorphism of `D⊢_△`** (functoriality of WP-A1's
log-shells, `Shell.mapEquivOfClass`). -/
def triLogShell (c : TriIso D) : TriLogShell D ≃ TriLogShell D :=
  Equiv.piCongrRight fun v => Shell.mapEquivOfClass (c v)

/-- Compatibility with composition. -/
theorem triLogShell_trans (c d : TriIso D) :
    triLogShell (c.trans d) = (triLogShell c).trans (triLogShell d) := by
  ext s v
  exact Shell.map_trans_apply (c v) (d v) (s v)

/-- **IUT III, Thm. 1.5 (iv), `D⊢` row** (`V^non`): the poly-isomorphisms
`I_{n,mD⊢_△} ⥲ I_{n′,m′D⊢_△}` induced by the bi-coricity poly-isomorphisms of (iii). -/
def biCoricLogShell (a b : ℤ × ℤ) : Set (TriLogShell D ≃ TriLogShell D) :=
  triLogShell '' biCoric h a b

/-- **The induced poly-isomorphisms of log-shells are induced by all isomorphisms of `D⊢_△`**
(from `biCoric_eq_univ`), and they compose along the lattice: a member for `a → b` followed by a
member for `b → c` is a member for `a → c`. Not done: the `F^{⊢×μ}` row of (iv) (the full horizontal
poly-isomorphisms of `F^{⊢×μ}`-strips act on `ℚ ⊗ O^{×μ}`, and WP-T's `F^{⊢×μ}`-strips carry no
`×μ`-Kummer structure, IUT II Def. 4.9 (vi), which would make them preserve `𝓘`), the
compatibility with Prop. 1.2 (viii), and the holomorphic `I_{n,mF_△}`. -/
theorem biCoricLogShell_eq (a b : ℤ × ℤ) :
    biCoricLogShell h a b = Set.range triLogShell := by
  rw [biCoricLogShell, biCoric_eq_univ, Set.image_univ]

theorem biCoricLogShell_trans {a b c : ℤ × ℤ} {e e' : TriLogShell D ≃ TriLogShell D}
    (he : e ∈ biCoricLogShell h a b) (he' : e' ∈ biCoricLogShell h b c) :
    e.trans e' ∈ biCoricLogShell h a c := by
  obtain ⟨x, -, rfl⟩ := he
  obtain ⟨y, -, rfl⟩ := he'
  rw [biCoricLogShell_eq, ← triLogShell_trans]
  exact ⟨_, rfl⟩

end Vert

/-! ### Proposition 1.3 (iii), log-shell part (a restatement) -/

open Iut.Reconstruction.PadicSub in
attribute [local instance] finiteDimensional_Lv_rigid in
/-- **IUT III, Prop. 1.3 (iii), the properties of Prop. 1.2 (viii) (Kummer theory and log-shells),
for every `F`-prime-strip of a Hodge theater**: for `†F_>` and the constituents of `†F_T`, `†F_J`
of `A`, the group-theoretic log-shell `𝓘(G_v)` is carried onto the log-shell of `log(†F_□)_v`
(first equality), and this onto the holomorphic log-shell `ι(𝓘_{K_v})` (second equality, by the
Kummer isomorphism `log(†F)_v ≅ C_v`). **A restatement**: both equalities are
`LogLink.logLink_prop12_viii`, applied to each of these strips. Since `LogLink.logLinkShell P v` is
defined as `logShellTilde (pv D v) (Lv D v)` and does not depend on `P`, the quantification over
the strips holds by construction. The log-links of Hodge theaters (`HTLogLink`) are built from
WP-L's `logLink` of these strips. The other properties of Prop. 1.2 ((ii)–(vii), (ix)) are likewise
available for every strip in `LogLink/` and are not restated. -/
theorem prop13_iii_viii (A : HT D) (v : Vnon D) :
    ((galoisMonoLog (p := pv D v) (ContinuousMulEquiv.refl (Gv D v)) '' monoLogShell (Gv D v) =
        LogLink.logLinkShell A.theta.F v ∧
      LogLink.logRingEquiv (pv D v) '' LogLink.logLinkShell A.theta.F v =
        LogLink.iotaV v '' Iut.logShell (Kv D v) (pv D v)) ∧
      ∀ t, galoisMonoLog (p := pv D v) (ContinuousMulEquiv.refl (Gv D v)) ''
          monoLogShell (Gv D v) = LogLink.logLinkShell (A.FT t) v ∧
        LogLink.logRingEquiv (pv D v) '' LogLink.logLinkShell (A.FT t) v =
          LogLink.iotaV v '' Iut.logShell (Kv D v) (pv D v)) ∧
      ∀ j, galoisMonoLog (p := pv D v) (ContinuousMulEquiv.refl (Gv D v)) ''
          monoLogShell (Gv D v) = LogLink.logLinkShell (A.FJ j) v ∧
        LogLink.logRingEquiv (pv D v) '' LogLink.logLinkShell (A.FJ j) v =
          LogLink.iotaV v '' Iut.logShell (Kv D v) (pv D v) :=
  ⟨⟨LogLink.logLink_prop12_viii v A.theta.F, fun t => LogLink.logLink_prop12_viii v (A.FT t)⟩,
    fun j => LogLink.logLink_prop12_viii v (A.FJ j)⟩

end Iut.Multiradial
