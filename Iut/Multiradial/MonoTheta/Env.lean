/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Frobenioid.Tempered
import Iut.Frobenioid.Tempered.ThetaEnvModel
import Iut.EtaleTheta.Env.CycTransport
import Iut.EtaleTheta.Env.Inputs

/-!
# Mono-theta environments of a tempered Frobenioid and of `Π` (IUT II, Prop. 1.1–1.3; MR23)

IUT II, §1 attaches to the data at `v ∈ V^bad` two kinds of mono-theta environments:

* **IUT II, Prop. 1.1** (étale-like): the mono-theta environment `M^Θ_*(Π_v)` constructed
  group-theoretically from the tempered fundamental group `Π_v` ([EtTh], Cor. 2.18, 2.19);
* **IUT II, Prop. 1.2** (Frobenius-like): the mono-theta environment `M^Θ_*(F_v)` constructed
  from the tempered Frobenioid `F_v` ([EtTh], Lemma 5.9(iv), Prop. 5.5);
* **IUT II, Prop. 1.3** (Kummer theory): the Kummer isomorphism `M^Θ_*(F_v) ≅ M^Θ_*(Π_v)`, and the
  compatibility of the cyclotomic rigidity isomorphisms of [EtTh], Cor. 2.19(i) with it; on the
  Frobenius-like side the cyclotomic rigidity isomorphism is the Kummer class of the theta
  function ([EtTh], Prop. 5.5; `Model.deltaE_eq_kummer`).

This file is the first step of MR23 (`Iut/Multiradial/ROADMAP.md` §6.4): it assembles these from
MR15's model environments (`Env.modelEnv`, `Env/Model.lean`), MR15's cyclotomic rigidity algorithm
(`MonoThetaEnv.IsCyc`, `Env/CycRigidity.lean`) and MR18's Frobenioid-theoretic environments
(`Model.frobEnv`, `Frobenioid/Tempered/ThetaEnvModel.lean`), for **one** tempered Frobenioid
`C₀ = T.Frob` of tempered Frobenioid data `T : TemperedFrobenioidData G` (e.g.
`HodgeTheater.tempFrob T v`, `G = Π_v`, see `HodgeTheater/TempEnv.lean`).

## Contents

* (`Iut/EtaleTheta/Env/CycTransport.lean`) `Env.modelEnvCycIso`, the change of cyclotome of
  model environments, and `Env.modelEnvIsoOfCohomologous`.
* `TemperedFrobenioidData.FrobThetaData T`: the Frobenioid-theoretic theta data on `C₀` of
  [EtTh], §5 (the `N`-th root `s⊓, s⊔ : X → Y` of a right fraction-pair of an `l`-th root of the
  theta function, a base-Frobenius section `σ`, the outer homomorphism `π : G → Aut(X)/O^×(X)`,
  `Π^tp_Ÿ ⊆ Π^tp_Y ⊆ G`, the image `Kcst` of `K^×`). Its `Prop` fields specify the data.
* **`envF Θ htf`** (IUT II, Prop. 1.2): the Frobenius-like mono-theta environment of `C₀`.
* **`envD`** (IUT II, Prop. 1.1): the étale-like mono-theta environment of the theta setting on
  `G` (augmentation `aug : G → G_K`, cyclotome `μ` with `ψ`, Kummer cocycles, étale theta cocycle
  `η`), with its inputs `envDInputs L Kθ` of the cyclotomic rigidity algorithm.
* **`envFInputs`**: the inputs of the cyclotomic rigidity algorithm of `envF`, defined
  intrinsically on `E^Π_N ⊆ Aut_C(Y) × G` as preimages under the projection `(e, p) ↦ p`.
* **`kummer`** (IUT II, Prop. 1.3): the Kummer isomorphism `envF ≅ envD`, for an identification
  `ι : μ_N(Y) ≃* μ` of the Frobenius-like with the étale-like cyclotome.
* **`kummer_respects`**: `kummer` maps `envFInputs` onto `envDInputs` (`kummer` commutes with
  the projections to `G`, `kummer_e_right`).
* **`isCyc_envF_iff_envD`**: `cyclotomicRigidity envF = cyclotomicRigidity envD ∘ kummer` (the
  algorithm of [EtTh], Cor. 2.19(i) on `envF` with its intrinsic inputs is the one of `envD`
  composed with `kummer`).
* **`isCyc_envF_iff`**, **`isCyc_envF_iff_kummerUnit`**: the cyclotomic rigidity isomorphism of
  `envF` sends `s⊓-Π_N(l)` (`l ∈ l·Δ_Θ`) to `δ(l)`, the inverse of the Kummer unit of the theta
  function ([EtTh], Prop. 5.5, Lemma 5.9(v)); under `kummer` this is `s^alg(l) ↦ η(l)⁻¹`.

## Debts (MR23)

The hypotheses of `kummer` and of the rigidity theorems are not new:
* `STATUS` §2c debts: `hKummer` ([EtTh], Prop. 5.2(iii), MR18) and `FISlim` (`hPY`, MR13);
* pre-existing hypotheses of `Model.frobEnvIso` (MR18), not §2c rows: `hact` (Galois
  compatibility of `ι`) and `hKumF`, `hKumF'` (Kummer theory of `(K^×)^{1/N}`);
* pre-existing hypotheses of `Env.cyclotomicRigidity_env` (MR15's Layer-B obligations), not §2c
  rows: `hG`, `hsurj`, `hL`, `hη13`.

The data `T` and `Θ` are parameters; constructing
`Θ` on the genuine `tempFrobV` (MR18) and taking the projective system over `N` (IUT II,
Prop. 1.1–1.2, `M^Θ_*`) are the next MR23 steps.
-/

noncomputable section

namespace Iut

open CategoryTheory SemidirectProduct

universe u

/-! ### Frobenius-like and étale-like environments of one tempered Frobenioid -/

namespace Frobenioid

namespace TemperedFrobenioidData

open Iut.EtaleTheta Iut.EtaleTheta.Env Model

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Frobenioid-theoretic theta data** on the tempered Frobenioid `C₀ = T.Frob` ([EtTh], §5,
discussion after Remark 5.7.1; the input of IUT II, Prop. 1.2): the `N`-th root
`s⊓ = s, s⊔ = t : X → Y` of a right fraction-pair (base-equivalent pre-steps), a section `σ` of
`Aut(X) → Aut(X)/O^×(X)` from a base-Frobenius pair (fixing `Div(s⊓)`), the homomorphism
`π : G → Aut(X)/O^×(X)` with open kernel standing for the outer homomorphism
`Π^tp_X → Aut_D(A^bs_N)`, the subgroups `Π^tp_Ÿ ⊆ Π^tp_Y ⊆ G` (`PYdd ≤ PY`, `PY` normal), and
the image `Kcst ⊆ B(Y_D)` of `K^×`, fixed by the base automorphisms. The `Prop` fields specify
the data; they are the hypotheses of `Model.frobEnv`. -/
structure FrobThetaData (T : TemperedFrobenioidData G) where
  /-- The source `A_N` of the `N`-th root of the fraction-pair. -/
  X : T.Frob
  /-- The target `B_N`. -/
  Y : T.Frob
  /-- `s⊓_N`. -/
  s : X ⟶ Y
  /-- `s⊔_N`. -/
  t : X ⟶ Y
  [isIso_s : IsIso s.base]
  [isIso_t : IsIso t.base]
  hs : IsPreStep (toElem T.Φ₀ T.B₀ T.div₀) s
  ht : IsPreStep (toElem T.Φ₀ T.B₀ T.div₀) t
  hb : s.base = t.base
  /-- The section of the base-Frobenius pair. -/
  σ : Aut X ⧸ unitsAut X →* Aut X
  hsec : ∀ q, (QuotientGroup.mk (σ q) : Aut X ⧸ unitsAut X) = q
  hsfix : ∀ q, T.Φ₀.pb (σ q).hom.base s.div = s.div
  /-- `Π^tp_X → Aut_C(X)/O^×(X)`. -/
  π : G →* Aut X ⧸ unitsAut X
  hπ : IsOpen (π.ker : Set G)
  /-- `Π^tp_Y`. -/
  PY : Subgroup G
  /-- `Π^tp_Ÿ`. -/
  PYdd : Subgroup G
  [normal : PY.Normal]
  hle : PYdd ≤ PY
  /-- The level `N`. -/
  N : ℕ
  htfix : ∀ p : PYdd, T.Φ₀.pb (σ (π p)).hom.base t.div = t.div
  hFN : ∀ p : PYdd, T.B₀.pb (σ (π p)).hom.base (N • (s.u - t.u)) = N • (s.u - t.u)
  /-- The image of `K^×` in `B(Y_D)`. -/
  Kcst : AddSubgroup (T.B₀.obj Y.base)
  hKfix : ∀ k ∈ Kcst, ∀ p : G, T.B₀.pb (sgp hs π hsfix p).hom.base k = k

namespace FrobThetaData

attribute [instance] isIso_s isIso_t normal

variable {T : TemperedFrobenioidData G} (Θ : FrobThetaData T)

/-- `μ_N(Y)`, the Frobenius-like cyclotome. -/
abbrev mu : Subgroup (Aut Θ.Y) := muN Θ.Y Θ.N

/-- The hypothesis of `Model.frobEnv` that `Φ^gp(Y_D)` has no `N`-torsion (for the genuine data
on the elliptic prime set it holds: `PrimeDivAut.torsionFree_divMonoid`). -/
abbrev NoTorsion : Prop := ∀ a : T.Φ₀.obj Θ.Y.base, Θ.N • a = 0 → a = 0

/-- `E^Π_N ⊆ Aut_C(Y) × G` ([EtTh], §5). -/
abbrev EPi : Subgroup (Aut Θ.Y × G) := thetaEPi Θ.hs Θ.π Θ.hsfix Θ.PY Θ.N

/-- The algebraic section `s⊓-Π_N : Π^tp_Ÿ → E^Π_N`. -/
abbrev sPi : Θ.PYdd →* Θ.EPi := Model.sPi Θ.hs Θ.π Θ.hsfix Θ.N Θ.hle

/-- `μ_N(Y) ↪ E^Π_N`. -/
abbrev inlE : Θ.mu →* Θ.EPi := Model.inlE Θ.hs Θ.π Θ.hsfix Θ.PY Θ.N

/-- **The Frobenioid theta cocycle** `δ(q) = s⊔-gp(q) · s⊓-gp(q)^{-1} ∈ μ_N(Y)`. -/
abbrev delta : Θ.PYdd → Θ.mu := deltaE Θ.hs Θ.ht Θ.hb Θ.π Θ.hsfix Θ.N Θ.htfix Θ.hFN

/-- **The Kummer unit** of `q` ([EtTh], Prop. 4.3(iii)): `(1, id, 0, kummerUnit s⊓ s⊔ σπ(q))`. -/
abbrev kummerUnitAut (q : Θ.PYdd) : Aut Θ.Y :=
  unitAut Θ.Y (kummerUnit Θ.s Θ.t (Θ.σ (Θ.π q)))
    (divB_kummerUnit Θ.hs Θ.ht Θ.hb _ (Θ.hsfix _) (Θ.htfix q))

end FrobThetaData

variable {T : TemperedFrobenioidData G} (Θ : FrobThetaData T) (htf : Θ.NoTorsion)

/-- The discrete topology on `Aut_C(Y)` ([EtTh], Lemma 5.9(iv)). -/
abbrev autTop : TopologicalSpace (Aut Θ.Y) := ⊥

-- TODO(MR23): `Θ` is a parameter; build it from the theta function on MR18's genuine
-- `tempFrobV` (`PrimeStrip/PivTateFrob.lean`) and form the projective system `M^Θ_*` over `N`.
/-- **The Frobenius-like mono-theta environment** `M^Θ(C₀)` of the tempered Frobenioid `C₀`
(IUT II, Prop. 1.2; [EtTh], Lemma 5.9(iv)): `E^Π_N` with the subgroup `D` generated by the outer
actions of `l·ℤ` and `K^×`, and the `μ_N`-conjugates of the image of `s⊔-Π_N`. -/
def envF : MonoThetaEnv.{u} :=
  letI := autTop Θ
  haveI : DiscreteTopology (Aut Θ.Y) := ⟨rfl⟩
  frobEnv Θ.hs Θ.ht Θ.hb Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf Θ.hle Θ.htfix Θ.hFN

lemma envF_G : (envF Θ htf).G = Θ.EPi := rfl

variable {Gk μ : Type u} [Group Gk] [CommGroup μ] [TopologicalSpace μ] [DiscreteTopology μ]
  (aug : G →* Gk) (ψ : Gk →* MulAut μ) (Kum : Subgroup (Gk → μ))
  (hψ : IsOpen ((act aug ψ).ker : Set G)) (hKum : ∀ κ ∈ Kum, IsCocycle ψ κ)

variable (G) in
/-- **The étale-like mono-theta environment** `M^Θ(Π)` (IUT II, Prop. 1.1; [EtTh], Def. 2.13(ii))
of the theta setting on `G = Π^tp_X`: augmentation `aug : G → G_K`, cyclotome `μ` with the
action `ψ` of `G_K`, Kummer cocycles `Kum`, `Π^tp_Ÿ ⊆ Π^tp_Y ⊆ G` and the étale theta cocycle
`η` (the model environment `Env.modelEnv`). -/
abbrev envD {PY PYdd : Subgroup G} (hle : PYdd ≤ PY) {η : PYdd → μ}
    (hη : IsCocycle (actDD aug ψ PYdd) η) : MonoThetaEnv.{u} :=
  modelEnv aug ψ Kum hle hψ hKum hη

variable (G) in
/-- **The inputs of the cyclotomic rigidity algorithm of `envD`** ([EtTh], Cor. 2.18(i)): the
preimages of `L = l·Δ_Θ`, of `Kθ = Ker(Π_Y ↠ (Π_Y)^Θ)` and of `Δ_Y`. -/
def envDInputs {PY PYdd : Subgroup G} (hle : PYdd ≤ PY) {η : PYdd → μ}
    (hη : IsCocycle (actDD aug ψ PYdd) η) (L Kθ : Subgroup G) :
    MonoThetaEnv.Inputs (envD G aug ψ Kum hψ hKum hle hη) where
  L := rightSub aug ψ PY L
  K := rightSub aug ψ PY Kθ
  D := geomSub aug ψ PY

/-- **The inputs of the cyclotomic rigidity algorithm of `envF`** ([EtTh], Cor. 2.18(i), on the
Frobenius-like side), defined intrinsically on `E^Π_N ⊆ Aut_C(Y) × G`: the preimages of
`L = l·Δ_Θ` and of `Kθ` under the projection `(e, p) ↦ p`, and the geometric part
`Ker(aug ∘ pr₂)`. -/
def envFInputs (L Kθ : Subgroup G) : MonoThetaEnv.Inputs (envF Θ htf) where
  L := L.comap ((MonoidHom.snd (Aut Θ.Y) G).comp Θ.EPi.subtype)
  K := Kθ.comap ((MonoidHom.snd (Aut Θ.Y) G).comp Θ.EPi.subtype)
  D := (aug.comp ((MonoidHom.snd (Aut Θ.Y) G).comp Θ.EPi.subtype)).ker

lemma mem_envFInputs_L (L Kθ : Subgroup G) (x : (envF Θ htf).G) :
    x ∈ (envFInputs Θ htf aug L Kθ).L ↔ (show Θ.EPi from x : Aut Θ.Y × G).2 ∈ L := Iff.rfl

lemma mem_envFInputs_K (L Kθ : Subgroup G) (x : (envF Θ htf).G) :
    x ∈ (envFInputs Θ htf aug L Kθ).K ↔ (show Θ.EPi from x : Aut Θ.Y × G).2 ∈ Kθ := Iff.rfl

lemma mem_envFInputs_D (L Kθ : Subgroup G) (x : (envF Θ htf).G) :
    x ∈ (envFInputs Θ htf aug L Kθ).D ↔ aug (show Θ.EPi from x : Aut Θ.Y × G).2 = 1 := Iff.rfl

/-! #### The Kummer isomorphism (IUT II, Prop. 1.3) -/

section Kummer

-- The identification `ι : μ_N(Y) ≃* μ` of the Frobenius-like with the étale-like cyclotome.
variable (ι : Θ.mu ≃* μ)

/-- The action of `G_K` on `μ_N(Y)` transported along `ι`. -/
abbrev psiF : Gk →* MulAut Θ.mu := (MulAut.congr ι.symm).toMonoidHom.comp ψ

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
lemma psiF_apply (σ : Gk) (m : Θ.mu) : psiF Θ ψ ι σ m = ι.symm (ψ σ (ι m)) := rfl

/-- The Kummer cocycles transported to `μ_N(Y)` along `ι`. -/
abbrev kumF : Subgroup (Gk → Θ.mu) := Kum.comap (MonoidHom.compLeft ι.toMonoidHom Gk)

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
lemma mem_kumF (κ : Gk → Θ.mu) : κ ∈ kumF Θ Kum ι ↔ (fun σ => ι (κ σ)) ∈ Kum := Iff.rfl

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
lemma ι_psiF (σ : Gk) (m : Θ.mu) : ι (psiF Θ ψ ι σ m) = ψ σ (ι m) := by
  rw [psiF_apply, MulEquiv.apply_symm_apply]

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
include hKum in
lemma isCocycle_kumF : ∀ κ ∈ kumF Θ Kum ι, IsCocycle (psiF Θ ψ ι) κ := by
  intro κ hκ σ τ
  have h := hKum _ ((mem_kumF Θ Kum ι κ).1 hκ) σ τ
  apply ι.injective
  simp only [map_mul, ι_psiF] at h ⊢
  exact h

variable
  /- **Compatibility of `ι` with the Galois actions**: conjugation by `s⊓-gp(x)` on `μ_N(Y)` is
  the étale action `ψ(aug x)` transported by `ι`. -/
  (hact : ∀ (x : G) (m : Θ.mu), ((psiF Θ ψ ι (aug x) m : Θ.mu) : Aut Θ.Y) =
    sgp Θ.hs Θ.π Θ.hsfix x * m * (sgp Θ.hs Θ.π Θ.hsfix x)⁻¹)
  /- **Kummer theory** ([EtTh], Lemma 5.8): the Kummer cocycles of `(K^×)^{1/N}` are exactly the
  étale Kummer cocycles, transported by `ι`. -/
  (hKumF : ∀ c : constRoots Θ.N Θ.Kcst, ∃ κ ∈ kumF Θ Kum ι,
    ∀ x, κ (aug x) = kapC Θ.hs Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf c x)
  (hKumF' : ∀ κ ∈ kumF Θ Kum ι, ∃ c : constRoots Θ.N Θ.Kcst,
    ∀ x, κ (aug x) = kapC Θ.hs Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf c x)

omit [TopologicalSpace μ] [DiscreteTopology μ] in
include hact in
lemma isOpen_ker_psiF : IsOpen ((act aug (psiF Θ ψ ι)).ker : Set G) :=
  isOpen_ker_act Θ.hs Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact Θ.hπ

/-- The Frobenioid theta cocycle `δ⁻¹` transported to `μ` along `ι`. -/
abbrev etaF (g : Θ.PYdd) : μ :=
  ι (etaModel Θ.hs Θ.ht Θ.hb Θ.π Θ.hsfix Θ.N Θ.htfix Θ.hFN g)

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
include hact in
lemma isCocycle_etaF : IsCocycle (actDD aug ψ Θ.PYdd) (etaF Θ ι) := by
  have h := isCocycle_etaModel Θ.hs Θ.ht Θ.hb Θ.hsec Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact Θ.hle
    Θ.htfix Θ.hFN
  intro g g'
  change ι _ = ι _ * ψ (aug g) (ι _)
  rw [h g g', map_mul]
  congr 1
  exact ι_psiF Θ ψ ι (aug g) _

-- TODO(MR18/MR23): `hKummer` ([EtTh], Prop. 5.2(iii)) and `hKumF`, `hKumF'` (Kummer theory of
-- `(K^×)^{1/N}`) are inputs; discharge them for the genuine tempered Frobenioid of `X̲_v`.
variable {η : Θ.PYdd → μ} (hη : IsCocycle (actDD aug ψ Θ.PYdd) η)
  /- **[EtTh], Proposition 5.2(iii)** (named input `hKummer`, MR18): the Frobenioid theta cocycle
  is cohomologous to the étale theta cocycle `η`. -/
  (hKummer : Cohomologous (actDD aug ψ Θ.PYdd) (etaF Θ ι) η)

/-- **The Kummer isomorphism** `M^Θ(C₀) ≅ M^Θ(Π)` (IUT II, Prop. 1.3; [EtTh], Lemma 5.9(iv),
Prop. 5.5): `E^Π_N ≅ Π_Y[μ_N(Y)]` (`Model.frobEnvIso`), followed by the change of cyclotome
`ι : μ_N(Y) ≃* μ` (`Env.modelEnvCycIso`) and the identity for the cohomologous étale theta
cocycle (`hKummer`, `Env.modelEnvIsoOfCohomologous`). -/
def kummer : MonoThetaEnv.Iso (envF Θ htf) (envD G aug ψ Kum hψ hKum Θ.hle hη) :=
  letI := autTop Θ
  haveI : DiscreteTopology (Aut Θ.Y) := ⟨rfl⟩
  ((frobEnvIso Θ.hs Θ.ht Θ.hb Θ.hsec Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf aug (psiF Θ ψ ι) hact
      (kumF Θ Kum ι) (isCocycle_kumF Θ ψ Kum hKum ι) hKumF hKumF' Θ.hle Θ.htfix Θ.hFN
      Θ.hπ).trans
    (modelEnvCycIso ι (ι_psiF Θ ψ ι) (kumF Θ Kum ι) Kum (fun κ => Iff.rfl) Θ.hle
      (isOpen_ker_psiF Θ aug ψ ι hact) hψ (isCocycle_kumF Θ ψ Kum hKum ι) hKum
      (isCocycle_etaModel Θ.hs Θ.ht Θ.hb Θ.hsec Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact Θ.hle
        Θ.htfix Θ.hFN) (isCocycle_etaF Θ aug ψ ι hact) fun _ => rfl)).trans
    (modelEnvIsoOfCohomologous aug ψ Kum Θ.hle hψ hKum (isCocycle_etaF Θ aug ψ ι hact) hη
      hKummer)

/-- The underlying map of `kummer`: `(e, p) ↦ (ι(e · s⊓-gp(p)^{-1}), p)`. -/
lemma kummer_e_apply (x : (envF Θ htf).G) :
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e x =
      envYCyc aug (psiF Θ ψ ι) ψ ι (ι_psiF Θ ψ ι) Θ.PY
        (toEnvY Θ.hs Θ.hsec Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact x) := rfl

/-- `kummer` maps the algebraic section `s⊓-Π_N` to the algebraic section `s^alg`. -/
theorem kummer_sPi (q : Θ.PYdd) :
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e (Θ.sPi q) =
      algSection aug ψ Θ.hle q := by
  rw [kummer_e_apply]
  erw [toEnvY_sPi Θ.hs Θ.hsec Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact Θ.hle q]
  exact envYCyc_algSection ι (ι_psiF Θ ψ ι) Θ.hle q

/-- `kummer` is `ι` on the cyclotomes. -/
theorem kummer_inlE (m : Θ.mu) :
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e (Θ.inlE m) =
      inlY aug ψ Θ.PY (ι m) := by
  rw [kummer_e_apply]
  erw [toEnvY_inlE Θ.hs Θ.hsec Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact m]
  exact envYCyc_inlY ι (ι_psiF Θ ψ ι) m

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
include hKummer in
/-- **The Frobenioid cyclotomic map is the étale one on the geometric part** ([EtTh],
Prop. 5.5): for `q` with `aug q = 1`, `ι(δ(q)) = η(q)⁻¹`. -/
theorem ι_delta_eq (q : Θ.PYdd) (hq : aug q = 1) : ι (Θ.delta q) = (η q)⁻¹ := by
  obtain ⟨ζ, hζ⟩ := hKummer
  have h := deltaE_eq_of_kummer (hs := Θ.hs) (ht := Θ.ht) (hb := Θ.hb) (π := Θ.π)
    (hsfix := Θ.hsfix) (N := Θ.N) (htfix := Θ.htfix) (hFN := Θ.hFN) (aug := aug)
    (ψ := psiF Θ ψ ι) (ηθ := fun g => ι.symm (η g)) (q := q) (hq := hq)
    (hKummer := ⟨ι.symm ζ, fun g => ι.injective (by
      change ι (ι.symm (η g)) = ι (ι.symm ζ *
        etaModel Θ.hs Θ.ht Θ.hb Θ.π Θ.hsfix Θ.N Θ.htfix Θ.hFN g *
          (psiF Θ ψ ι (aug g) (ι.symm ζ))⁻¹)
      rw [MulEquiv.apply_symm_apply, hζ g, map_mul, map_mul, map_inv, ι_psiF,
        MulEquiv.apply_symm_apply] <;> rfl)⟩)
  have h' : Θ.delta q = (ι.symm (η q))⁻¹ := h
  rw [h', map_inv, MulEquiv.apply_symm_apply]

/-! #### Cyclotomic rigidity (IUT II, Prop. 1.3; [EtTh], Cor. 2.19(i), Lemma 5.9(v)) -/

/-- `kummer` commutes with the projections to `G`: the `G`-component of `kummer (e, p)` is `p`. -/
lemma kummer_e_right (x : (envF Θ htf).G) :
    (((kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e x : envY aug ψ Θ.PY) :
        EnvX aug ψ).right =
      (show Θ.EPi from x : Aut Θ.Y × G).2 := by
  rw [kummer_e_apply, coe_envYCyc, envXCyc_right]
  exact toEnvHom_right Θ.hs Θ.hsec Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact x

/-- The intrinsic inputs `envFInputs` are the preimages of the inputs `envDInputs` under
`kummer` (by `kummer_e_right`). -/
theorem envFInputs_eq_comap (L Kθ : Subgroup G) :
    (envFInputs Θ htf aug L Kθ).L = (envDInputs G aug ψ Kum hψ hKum Θ.hle hη L Kθ).L.comap
        (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).hom ∧
      (envFInputs Θ htf aug L Kθ).K = (envDInputs G aug ψ Kum hψ hKum Θ.hle hη L Kθ).K.comap
        (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).hom ∧
      (envFInputs Θ htf aug L Kθ).D = (envDInputs G aug ψ Kum hψ hKum Θ.hle hη L Kθ).D.comap
        (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).hom := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> rw [Subgroup.mem_comap]
  · rw [mem_envFInputs_L, envDInputs, mem_rightSub]
    erw [kummer_e_right Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer x]
  · rw [mem_envFInputs_K, envDInputs, mem_rightSub]
    erw [kummer_e_right Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer x]
  · rw [mem_envFInputs_D, envDInputs, mem_geomSub]
    erw [kummer_e_right Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer x]

/-- **`kummer` respects the inputs** of the cyclotomic rigidity algorithm ([EtTh], Cor. 2.18(i)):
it maps the intrinsic Frobenius-like inputs `envFInputs` onto the étale-like inputs
`envDInputs`. -/
lemma kummer_respects (L Kθ : Subgroup G) :
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).Respects
      (envFInputs Θ htf aug L Kθ) (envDInputs G aug ψ Kum hψ hKum Θ.hle hη L Kθ) := by
  have hsj : Function.Surjective
      (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).hom :=
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e.surjective
  obtain ⟨hL, hK, hD⟩ :=
    envFInputs_eq_comap Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ
  exact ⟨hL ▸ Subgroup.map_comap_eq_self_of_surjective hsj _,
    hK ▸ Subgroup.map_comap_eq_self_of_surjective hsj _,
    hD ▸ Subgroup.map_comap_eq_self_of_surjective hsj _⟩

/-- **`cyclotomicRigidity envF = cyclotomicRigidity envD ∘ kummer`** (IUT II, Prop. 1.3): the
cyclotomic rigidity isomorphism of [EtTh], Cor. 2.19(i) computed on the Frobenius-like
environment is the one computed on the étale-like environment, composed with the Kummer
isomorphism. -/
theorem isCyc_envF_iff_envD (L Kθ : Subgroup G) (t m : (envF Θ htf).G) :
    (envFInputs Θ htf aug L Kθ).IsCyc t m ↔
      (envDInputs G aug ψ Kum hψ hKum Θ.hle hη L Kθ).IsCyc
        ((kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e t)
        ((kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e m) :=
  ((kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).isCyc_inputs_iff
    (kummer_respects Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ) t m).symm

include ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer in
open scoped commutatorElement in
/-- **Cyclotomic rigidity of the Frobenius-like environment** (IUT II, Prop. 1.3; [EtTh],
Cor. 2.19(i), Lemma 5.9(v), Prop. 5.5): the cyclotomic rigidity isomorphism of `envF` (with its
intrinsic inputs `envFInputs`) sends `s⊓-Π_N(l)`, `l ∈ L = l·Δ_Θ`, to `δ(l) ∈ μ_N(Y)`; under
`kummer` this is the étale-like `s^alg(l) ↦ η(l)⁻¹`. The hypotheses are those of
`Env.cyclotomicRigidity_env` (MR15's Layer-B obligations, `FISlim` = MR13). -/
theorem isCyc_envF_iff [Finite μ] (hPY : Envelope.FISlim Θ.PY)
    (hG : ∀ τ : Gk, (∀ σ, τ * σ = σ * τ) → τ = 1) (hsurj : ∀ σ : Gk, ∃ h ∈ Θ.PY, aug h = σ)
    (L Kθ : Subgroup G) (hKL : Kθ ≤ L) (hLdd : L ≤ Θ.PYdd) (hLg : ∀ l ∈ L, aug l = 1)
    (hη13 : ∀ k (hk : k ∈ Θ.PYdd), k ∈ Kθ → η ⟨k, hk⟩ = 1)
    (hL : Subgroup.closure {c | c ∈ L ∧ ∃ a b, aug a = 1 ∧ b ∈ Θ.PY ∧ aug b = 1 ∧ c = ⁅a, b⁆} ⊔
      Kθ = L)
    (t m : (envF Θ htf).G) :
    (envFInputs Θ htf aug L Kθ).IsCyc t m ↔
      ∃ l : Θ.PYdd, (l : G) ∈ L ∧ t = Θ.sPi l ∧ m = Θ.inlE (Θ.delta l) := by
  set k := kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer
  have hr := kummer_respects Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ
  refine (cyclotomicRigidity_env aug ψ Kum Θ.hle hψ hKum hη hPY hG hsurj L Kθ hKL hLdd hLg hη13
    hL k hr.1 hr.2.1 hr.2.2 t m).trans ?_
  refine exists_congr fun l => and_congr_right fun hl => and_congr ?_ ?_
  · rw [← kummer_sPi Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer l]
    exact k.e.injective.eq_iff
  · rw [← ι_delta_eq Θ aug ψ ι hKummer l (hLg _ hl),
      ← kummer_inlE Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer]
    exact k.e.injective.eq_iff

include ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer in
open scoped commutatorElement in
/-- **The cyclotomic rigidity isomorphism of `envF` is the Kummer class of the theta function**
([EtTh], Prop. 4.3(iii), Prop. 5.5): `s⊓-Π_N(l) ↦ δ(l)`, and `δ(l)` is the inverse of the Kummer
unit `kummerUnit s⊓ s⊔ (σ π l)` of `l`. -/
theorem isCyc_envF_iff_kummerUnit [Finite μ] (hPY : Envelope.FISlim Θ.PY)
    (hG : ∀ τ : Gk, (∀ σ, τ * σ = σ * τ) → τ = 1) (hsurj : ∀ σ : Gk, ∃ h ∈ Θ.PY, aug h = σ)
    (L Kθ : Subgroup G) (hKL : Kθ ≤ L) (hLdd : L ≤ Θ.PYdd) (hLg : ∀ l ∈ L, aug l = 1)
    (hη13 : ∀ k (hk : k ∈ Θ.PYdd), k ∈ Kθ → η ⟨k, hk⟩ = 1)
    (hL : Subgroup.closure {c | c ∈ L ∧ ∃ a b, aug a = 1 ∧ b ∈ Θ.PY ∧ aug b = 1 ∧ c = ⁅a, b⁆} ⊔
      Kθ = L)
    (t m : (envF Θ htf).G) :
    (envFInputs Θ htf aug L Kθ).IsCyc t m ↔
      ∃ l : Θ.PYdd, (l : G) ∈ L ∧ t = Θ.sPi l ∧ m = Θ.inlE (Θ.delta l) ∧
        ((Θ.delta l : Θ.mu) : Aut Θ.Y) = (Θ.kummerUnitAut l)⁻¹ := by
  rw [isCyc_envF_iff Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer hPY hG hsurj L Kθ hKL
    hLdd hLg hη13 hL]
  refine exists_congr fun l => ⟨fun ⟨hl, ht, hm⟩ => ⟨hl, ht, hm, ?_⟩,
    fun ⟨hl, ht, hm, _⟩ => ⟨hl, ht, hm⟩⟩
  exact deltaE_eq_kummer Θ.hs Θ.ht Θ.hb Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact Θ.htfix Θ.hFN l
    (hLg _ hl)

end Kummer

end TemperedFrobenioidData

end Frobenioid

end Iut

end
