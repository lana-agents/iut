/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.Packet

/-!
# Mono-analytic (semi-simplified) Gaussian monoids of `D^⊢`-strips and processions
(IUT II, Prop. 4.1 (ii), (iv), Cor. 4.5 (ii), (iv); MR30 WP-B2b)

IUT II, Prop. 4.1 (ii) attaches to the topological group `G_v` the "semi-simplified version"

  `Ψ^ss_cns(G_v) = Ψ_cns(G_v)^× × R_{≥0}(G_v)`

with a distinguished element `log_{G_v}(p_v) ∈ R_{≥0}(G_v)`, and Prop. 4.1 (iv) writes

  `Ψ_env(Π_v) = Ψ_cns(Π_v)^× × (R_{≥0} · log_{Π_v}(p_v) · log_{Π_v}(Θ))`,
  `Ψ_gau(Π_v) = Ψ_cns(Π_v)^×_{⟨F^⋇_l⟩} × (R_{≥0} · (…, j² · log_{Π_v}(p_v), …))
    ⊆ ∏_{j ∈ F^⋇_l} Ψ^ss_cns(Π_v)_j`

"where the notation `log_{Π_v}(p_v)·log_{Π_v}(Θ)` is to be understood as a formal symbol", with "the
formal evaluation isomorphism `Ψ_env(Π_v) ⥲ Ψ_gau(Π_v)`, `log_{Π_v}(p_v) · log_{Π_v}(Θ) ↦
(…, j² · log_{Π_v}(p_v), …)` — which restricts to the identity on the respective copies of
`Ψ_cns(Π_v)^×` and is compatible with [...] the natural splittings on the domain and codomain".
(Prop. 4.1 is stated for `v ∈ V^good ∩ V^non`; IUT II Remark 4.1.1 (i) calls it "somewhat
tautological and, for the most part, 'vacuous'".) Cor. 4.5 (ii) makes `Ψ^ss_cns(‡D^⊢)_v` "a
functorial algorithm in the `D^⊢`-prime-strip `‡D^⊢`", and Cor. 4.5 (v) uses the realified
`Ψ_gau(†D^⊢_≻)^R_v`, "completely determined by `†D^⊢_≻`", at **all** `v` (bad primes included).

## What is constructed, and from which inputs

* For a topological group `G` (generic; instantiated at `G_v`): `Ψ^×_cns(G) := unitsBar G`, the
  group `O^×_{k̄}(G)` *constructed from `G` alone* ([AbsTopIII] Cor. 1.10, formalised in
  `Reconstruction/Local/UnitsColimit.lean`, used by WP-A1), and `log p_G := log (recPrime G)`,
  with `recPrime G` the group-theoretic residue characteristic (`Reconstruction/Local/Invariants`).
  `Aut(G)` acts on `unitsBar G` by `unitsBarMap` and trivially on the real factor.
* `EnvSS G = unitsBar G × ℝ_{≥0}` (the second factor: the coefficient of the formal symbol
  `log(p)·log(Θ)`), and `gaussSS G J wt ⊆ (J → unitsBar G) × (J → ℝ)`: diagonal units times
  `ℝ_{≥0} · (wt(j)² · log p_G)_j`; for `D`, `J = Fin ℓ*` and `wt j = j + 1` (`F^⋇_l = {1, …, ℓ*}`).
* `formalEval : EnvSS G →* gaussSS G J wt`, `(u, c) ↦ (diag u, c · (j² log p)_j)` — the formal
  evaluation isomorphism, **a definition** (as in the paper, the theta side is a formal symbol).
  It is the identity on units and respects the splittings **by construction**
  (`formalEval_units`, `formalEval_real`: `rfl`). **Proved**: it is bijective when
  `1 < recPrime G` and some `wt j ≠ 0` (`formalEval_bijective`); its image has the "vector of
  ratios `(…, j², …)`" (`gaussSS_ratio`); it is `Aut(G)`-equivariant (`formalEval_equivariant`,
  by `rfl`: the action is componentwise).
* **Functoriality in `D^⊢`-prime-strips and processions.** With WP-A1's contracted products
  (`Shell`, `stripFunctor`; a strip constituent `P_v` is read through its identifications
  `P_v ≌ B(G_v)⁰`) and WP-A3's `Procession.capsuleProd`:
  `envSSFunctor D`, `gaussSSFunctor D : DVdashStrip D ⥤ Type` (at `V^non`),
  `formalEvalNat D : envSSFunctor D ⟶ gaussSSFunctor D` (natural; naturality is the
  equivariance through `shellLift_map`), and on the input groupoid
  `gaussSSProc D, envSSProc D : Input D ⥤ Type` (`P ↦ ∏_{j,t} Ψ(P_{j,t})`) with
  `formalEvalProc D`. **Proved**: `formalEvalNat_app_bijective` at every strip, with
  `1 < recPrime G_v` proved from `recPrime_gal` (`one_lt_recPrime_Gv`); `0 < ℓ*` is proved
  from `D.prime.five_le` (`lstar_pos`, `ℓ ≥ 5`, so `ℓ* ≥ 2`).
  The functors depend on a strip `P` only through its `D^⊢`-constituents at `V^non` (via the
  identifications with `B(G_v)⁰`); the `Ψ`-data are those of `G_v` read through them.

## What is not done (honest scope)

* `Ψ_cns(G)` itself (the ind-topological monoid `≅ O^▷`, Prop. 4.1 (i)) and its `G`-action are not
  constructed; only the units `Ψ^×_cns(G) = unitsBar G` and the real factor (the realification
  `(Ψ_cns/Ψ^×_cns)^rlf ≅ R_{≥0}(G)` of Prop. 4.1 (ii) is *replaced* by `ℝ_{≥0}` with the element
  `log p_G`; the isomorphism with the realification is not formalised).
* `V^arc` (Prop. 4.3, 4.4), the symmetrizing isomorphisms of Prop. 4.1 (iii) / Cor. 4.5 (iii), and
  the Frobenioid-theoretic Prop. 4.2, 4.4, Cor. 4.6–4.8 are not treated. At `V^bad` the
  non-mono-analytic Gaussian monoid of Cor. 3.5 is `MonoTheta/GaussMonoid.lean`; its comparison
  with the semi-simplification here is not done.
* At the procession level the Gaussian monoid is attached to **every** strip of every capsule
  (`capsuleProd`); IUT III assembles the label-`j` factors from the capsule with label `j`. That
  assembly (and its use in `RawOutput`) is WP-T/WP-RAW.
-/

noncomputable section

namespace Iut.Multiradial.MonoTheta

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.Multiradial.LogShell

/-! ### Transport of equivariant maps through the contracted products -/

section ShellLift

variable {G : Type} [Group G] [TopologicalSpace G] {S S' : Type} {A : AutAction G S}
  {A' : AutAction G S'} {X Y : Type} [Category.{0} X] [Category.{0} Y]

/-- **An `Aut(G)`-equivariant map `φ : S → S'` read on `X`**: `[(e, x)] ↦ [(e, φ x)]`. -/
def shellLift (φ : S → S') (hφ : ∀ σ x, φ (A.act σ x) = A'.act σ (φ x)) :
    Shell A X → Shell A' X :=
  Quotient.map (sa := Shell.setoid A X) (sb := Shell.setoid A' X) (fun a => (a.1, φ a.2))
    fun _ _ ⟨σ, i, hx⟩ => ⟨σ, i, by rw [hx, hφ]⟩

@[simp] theorem shellLift_mk (φ : S → S') (hφ : ∀ σ x, φ (A.act σ x) = A'.act σ (φ x))
    (e : X ≌ OrbitObj G) (x : S) :
    shellLift (X := X) φ hφ (Shell.mk e x) = Shell.mk e (φ x) := rfl

/-- **`shellLift` commutes with transport along isomorphisms** (naturality). -/
theorem shellLift_map (φ : S → S') (hφ : ∀ σ x, φ (A.act σ x) = A'.act σ (φ x))
    (c : CatIsom X Y) (s : Shell A X) :
    shellLift φ hφ (Shell.map c s) = Shell.map c (shellLift φ hφ s) := by
  obtain ⟨f, rfl⟩ := Quotient.mk_surjective c
  obtain ⟨e, x, rfl⟩ := Shell.mk_surjective s
  rfl

/-- **`shellLift` of a bijective equivariant map is bijective.** -/
theorem shellLift_bijective (φ : S → S') (hφ : ∀ σ x, φ (A.act σ x) = A'.act σ (φ x))
    (hb : Function.Bijective φ) : Function.Bijective (shellLift (X := X) φ hφ) := by
  let e := Equiv.ofBijective φ hb
  have hψ : ∀ σ y, e.symm (A'.act σ y) = A.act σ (e.symm y) := fun σ y => by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change A'.act σ y = φ (A.act σ (e.symm y))
    rw [hφ]
    exact congrArg _ (e.apply_symm_apply y).symm
  refine Function.bijective_iff_has_inverse.2 ⟨shellLift (X := X) e.symm hψ, ?_, ?_⟩
  · intro s
    obtain ⟨e', x, rfl⟩ := Shell.mk_surjective s
    exact congrArg (Shell.mk e') (e.symm_apply_apply x)
  · intro s
    obtain ⟨e', x, rfl⟩ := Shell.mk_surjective s
    exact congrArg (Shell.mk e') (e.apply_symm_apply x)

end ShellLift

/-! ### Semi-simplified monoids of constants, theta and Gaussian monoids of a topological group -/

section Group

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **`log_G(p)`**: the logarithm of the group-theoretic residue characteristic `recPrime G`
(IUT II Prop. 4.1 (ii): the distinguished element `log_{G_v}(p_v) ∈ R_{≥0}(G_v)`). -/
def logPG : ℝ := Real.log (recPrime G)

variable {G} in
theorem unitsBarMap_refl (z : unitsBar G) : unitsBarMap (ContinuousMulEquiv.refl G) z = z :=
  Subtype.ext (by rw [coe_unitsBarMap, barMap_refl, MonoidHom.id_apply])

variable {G} in
theorem unitsBarMap_trans (σ τ : G ≃ₜ* G) (z : unitsBar G) :
    unitsBarMap (σ.trans τ) z = unitsBarMap τ (unitsBarMap σ z) :=
  Subtype.ext (by rw [coe_unitsBarMap, coe_unitsBarMap, coe_unitsBarMap, barMap_trans,
    MonoidHom.comp_apply])

/-- **`Ψ^ss_env(G) = Ψ^×_cns(G) × ℝ_{≥0} · log(p)·log(Θ)`** (IUT II Prop. 4.1 (iv)): a unit and the
coefficient of the formal symbol `log(p)·log(Θ)` (the real factor written multiplicatively). -/
abbrev EnvSS : Type := unitsBar G × Multiplicative NNReal

variable (J : Type) (wt : J → ℕ)

/-- **The Gaussian vector** `(…, wt(j)² · log p_G, …)` (for `D`: `(…, j² · log p_v, …)`).
Normalisation: at `V^bad` the paper's values are `q_v^{j²}`, i.e. `j² · log q_v`; here the
`ℝ_{≥0}`-factor is spanned by `log p_v` (group-theoretic), which differs from `log q_v` by a
positive scalar, so the generated rays agree. -/
def gaussVec : J → ℝ := fun j => ((wt j : ℝ) ^ 2) * logPG G

/-- **`Ψ^ss_gau(G) ⊆ ∏_{j ∈ J} Ψ^ss_cns(G)_j`** (IUT II Prop. 4.1 (iv)): diagonal units times
`ℝ_{≥0} · (…, wt(j)² · log p_G, …)` (the real factors written multiplicatively). -/
def gaussSS : Submonoid ((J → unitsBar G) × Multiplicative (J → ℝ)) where
  carrier := {x | (∃ u : unitsBar G, x.1 = fun _ => u) ∧
    ∃ c : NNReal, Multiplicative.toAdd x.2 = (c : ℝ) • gaussVec G J wt}
  mul_mem' := by
    rintro a b ⟨⟨u, hu⟩, c, hc⟩ ⟨⟨u', hu'⟩, c', hc'⟩
    refine ⟨⟨u * u', ?_⟩, c + c', ?_⟩
    · rw [Prod.fst_mul, hu, hu']
      rfl
    · rw [Prod.snd_mul, toAdd_mul, hc, hc', NNReal.coe_add, add_smul]
  one_mem' := ⟨⟨1, rfl⟩, 0, by simp⟩

/-- **The formal evaluation isomorphism** `Ψ^ss_env(G) → Ψ^ss_gau(G)`,
`(u, c) ↦ (diag u, c · (…, wt(j)² log p, …))` (IUT II Prop. 4.1 (iv): "`log(p)·log(Θ) ↦
(…, j²·log(p), …)`"). A definition (the theta side is a formal symbol). -/
def formalEval : EnvSS G →* gaussSS G J wt where
  toFun y := ⟨(fun _ => y.1, Multiplicative.ofAdd
      (((Multiplicative.toAdd y.2 : NNReal) : ℝ) • gaussVec G J wt)),
    ⟨y.1, rfl⟩, Multiplicative.toAdd y.2, rfl⟩
  map_one' := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change Multiplicative.ofAdd (((0 : NNReal) : ℝ) • gaussVec G J wt) = 1
    simp
  map_mul' a b := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change Multiplicative.ofAdd (((Multiplicative.toAdd a.2 + Multiplicative.toAdd b.2 : NNReal) :
      ℝ) • gaussVec G J wt) = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
    rw [NNReal.coe_add, add_smul, ofAdd_add]

/-- **`formalEval` is the identity on the units** (the diagonal copy) — *by construction*. -/
theorem formalEval_units (y : EnvSS G) (j : J) : (formalEval G J wt y).1.1 j = y.1 := rfl

/-- **`formalEval` respects the splittings**: the real part of the image is
`c · (…, wt(j)² log p, …)` — *by construction*. -/
theorem formalEval_real (y : EnvSS G) :
    Multiplicative.toAdd (formalEval G J wt y).1.2 =
      ((Multiplicative.toAdd y.2 : NNReal) : ℝ) • gaussVec G J wt := rfl

/-- **The vector of ratios `(…, j², …)`** (IUT II Cor. 4.5 (v)): the real components of an
element of `Ψ^ss_gau(G)` are in the ratios `wt(j)² : wt(j')²`. -/
theorem gaussSS_ratio {x : (J → unitsBar G) × Multiplicative (J → ℝ)} (hx : x ∈ gaussSS G J wt)
    (j j' : J) :
    Multiplicative.toAdd x.2 j * (wt j' : ℝ) ^ 2 =
      Multiplicative.toAdd x.2 j' * (wt j : ℝ) ^ 2 := by
  obtain ⟨-, c, hc⟩ := hx
  rw [hc]
  simp only [Pi.smul_apply, gaussVec, smul_eq_mul]
  ring

/-- **The formal evaluation is bijective** if `1 < recPrime G` (so `log p_G ≠ 0`) and some label
has nonzero weight. -/
theorem formalEval_bijective (hp : 1 < recPrime G) {j₀ : J} (hj₀ : wt j₀ ≠ 0) :
    Function.Bijective (formalEval G J wt) := by
  have hlog : logPG G ≠ 0 := by
    unfold logPG
    exact (Real.log_pos (by exact_mod_cast hp)).ne'
  have hg : gaussVec G J wt j₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hj₀)) hlog
  constructor
  · intro a b hab
    have h1 := congrArg (fun x : gaussSS G J wt => x.1.1 j₀) hab
    have h2 := congrArg (fun x : gaussSS G J wt => Multiplicative.toAdd x.1.2 j₀) hab
    simp only [formalEval_units] at h1
    simp only [formalEval_real, Pi.smul_apply, smul_eq_mul] at h2
    refine Prod.ext h1 ?_
    have : ((Multiplicative.toAdd a.2 : NNReal) : ℝ) = (Multiplicative.toAdd b.2 : NNReal) :=
      mul_right_cancel₀ hg h2
    exact congrArg Multiplicative.ofAdd (NNReal.coe_injective this)
  · rintro ⟨x, ⟨u, hu⟩, c, hc⟩
    refine ⟨(u, Multiplicative.ofAdd c), Subtype.ext (Prod.ext hu.symm ?_)⟩
    change Multiplicative.ofAdd ((c : ℝ) • gaussVec G J wt) = x.2
    rw [← hc]
    rfl

/-- **The action of `Aut(G)` on `Ψ^ss_env(G)`**: `unitsBarMap` on the units, trivial on the real
factor (`log p_G` is group-theoretic). -/
def envSSAct : AutAction G (EnvSS G) where
  act σ y := (unitsBarMap σ y.1, y.2)
  act_refl y := Prod.ext (unitsBarMap_refl y.1) rfl
  act_trans σ τ y := Prod.ext (unitsBarMap_trans σ τ y.1) rfl

/-- **The action of `Aut(G)` on `Ψ^ss_gau(G)`**: componentwise. -/
def gaussSSAct : AutAction G (gaussSS G J wt) where
  act σ x := ⟨(fun j => unitsBarMap σ (x.1.1 j), x.1.2), by
    obtain ⟨⟨u, hu⟩, c, hc⟩ := x.2
    exact ⟨⟨unitsBarMap σ u, by funext j; rw [hu]⟩, c, hc⟩⟩
  act_refl x := Subtype.ext (Prod.ext (funext fun j => unitsBarMap_refl _) rfl)
  act_trans σ τ x := Subtype.ext (Prod.ext (funext fun j => unitsBarMap_trans σ τ _) rfl)

/-- **The formal evaluation is `Aut(G)`-equivariant** (by `rfl`: the actions are
componentwise). -/
theorem formalEval_equivariant (σ : G ≃ₜ* G) (y : EnvSS G) :
    formalEval G J wt ((envSSAct G).act σ y) = (gaussSSAct G J wt).act σ (formalEval G J wt y) :=
  rfl

end Group

/-! ### Functoriality in `D^⊢`-prime-strips and processions -/

section Strip

variable (D : InitialThetaData.{0})

/-- The labels `F^⋇_l = {1, …, ℓ*}` as `Fin ℓ*`, `j ↦ j + 1`. -/
def gaussWt : Fin (lstar D) → ℕ := fun j => j.val + 1

/-- **`Ψ^ss_env` of a `D^⊢`-prime-strip at `V^non`** (IUT II Cor. 4.5 (ii), (iv)):
`P ↦ ∏_{v ∈ V^non} Ψ^ss_env(G_v)` read on `P_v` through `P_v ≌ B(G_v)⁰`. -/
def envSSFunctor : DVdashStrip D ⥤ Type :=
  stripFunctor D fun v => envSSAct (Gv D v)

/-- **`Ψ^ss_gau` of a `D^⊢`-prime-strip at `V^non`** (IUT II Prop. 4.1 (iv), Cor. 4.5 (iv), (v), the
semi-simplified, mono-analytic form): `P ↦ ∏_{v ∈ V^non} Ψ^ss_gau(G_v)` read on `P_v`. -/
def gaussSSFunctor : DVdashStrip D ⥤ Type :=
  stripFunctor D fun v => gaussSSAct (Gv D v) (Fin (lstar D)) (gaussWt D)

/-- **The formal evaluation isomorphism as a natural transformation** of functors of
`D^⊢`-prime-strips (natural by `shellLift_map` and `formalEval_equivariant`). -/
def formalEvalNat : envSSFunctor D ⟶ gaussSSFunctor D where
  app P := TypeCat.ofHom fun s v =>
    shellLift (formalEval (Gv D v) (Fin (lstar D)) (gaussWt D))
      (formalEval_equivariant (Gv D v) (Fin (lstar D)) (gaussWt D)) (s v)
  naturality P Q f := by
    apply ConcreteCategory.hom_ext
    intro s
    funext v
    exact shellLift_map (formalEval (Gv D v) (Fin (lstar D)) (gaussWt D))
      (formalEval_equivariant (Gv D v) (Fin (lstar D)) (gaussWt D)) ((f : P.IsoClass Q).1 v) (s v)

/-- **`1 < recPrime G_v`**: the group-theoretic residue characteristic of `G_v` is `p_v`
(`recPrime_gal`, through `G_v ≅ Gal(\bar{ℚ}_p/K_v)`, `gvEquivKv`). -/
theorem one_lt_recPrime_Gv (v : Vnon D) : 1 < recPrime (Gv D v) := by
  letI := padicAlg D v
  haveI := LogLink.finiteDimensional_Kv v
  haveI := isAlgebraic_padicAlg D v
  letI := LogLink.algKv v
  have h : recPrime (Gv D v) = pv D v :=
    (isGroupTheoretic_recPrime _ _ (LogLink.gvEquivKv v)).trans
      (recPrime_gal (pv D v) (K := Kv D v) (Ω := PadicAlgCl (pv D v)))
  rw [h]
  exact (Fact.out : (pv D v).Prime).one_lt

/-- `0 < ℓ*`: `ℓ ≥ 5` (`D.prime.five_le`), so `ℓ* = (ℓ - 1) / 2 ≥ 2`. -/
lemma lstar_pos : 0 < lstar D := by
  have := D.prime.five_le
  unfold lstar InitialThetaData.ℓ
  omega

/-- **The formal evaluation is bijective at every `D^⊢`-prime-strip** (`0 < ℓ*` by `lstar_pos`). -/
theorem formalEvalNat_app_bijective (P : DVdashStrip D) :
    Function.Bijective ((formalEvalNat D).app P) := by
  have hl := lstar_pos D
  have hb : ∀ v : Vnon D, Function.Bijective (shellLift (X := (P.non.comp v).C)
      (formalEval (Gv D v) (Fin (lstar D)) (gaussWt D))
      (formalEval_equivariant (Gv D v) (Fin (lstar D)) (gaussWt D))) := fun v =>
    shellLift_bijective _ _ (formalEval_bijective (Gv D v) (Fin (lstar D)) (gaussWt D)
      (one_lt_recPrime_Gv D v) (j₀ := ⟨0, hl⟩) (Nat.succ_ne_zero 0))
  exact ⟨fun s s' h => funext fun v => (hb v).1 (congrFun h v),
    fun t => ⟨fun v => ((hb v).2 (t v)).choose, funext fun v => ((hb v).2 (t v)).choose_spec⟩⟩

/-- A natural transformation `L ⟶ L'` induces one on the capsule products. -/
def capsuleProdMap {C : Type*} [Category C] {n : ℕ} {L L' : C ⥤ Type} (α : L ⟶ L') :
    Procession.capsuleProd (n := n) L ⟶ Procession.capsuleProd L' where
  app P := TypeCat.ofHom fun x j t => α.app _ (x j t)
  naturality P Q f := by
    apply ConcreteCategory.hom_ext
    intro x
    funext j t
    change α.app (Q.obj j t) (L.map (Procession.Hom.isoAt f j t).hom (x j _)) =
      L'.map (Procession.Hom.isoAt f j t).hom (α.app _ (x j _))
    exact NatTrans.naturality_apply α _ _

/-- **`Ψ^ss_env` on the input groupoid** (processions of `D^⊢`-prime-strips):
`P ↦ ∏_{j, t} Ψ^ss_env(P_{j,t})`. -/
def envSSProc : Input D ⥤ Type := Procession.capsuleProd (envSSFunctor D)

/-- **`Ψ^ss_gau` on the input groupoid**: `P ↦ ∏_{j, t} Ψ^ss_gau(P_{j,t})`, functorial in
isomorphisms of processions (label permutations included). -/
def gaussSSProc : Input D ⥤ Type := Procession.capsuleProd (gaussSSFunctor D)

/-- **The formal evaluation isomorphisms of all strips of a procession**, natural in the
procession. -/
def formalEvalProc : envSSProc D ⟶ gaussSSProc D := capsuleProdMap (formalEvalNat D)

/-- **Bijective at every procession** (`0 < ℓ*` by `lstar_pos`), in particular at `Prc(n, ∘D^⊢_T)`
(`coricProc D n`). -/
theorem formalEvalProc_app_bijective (P : Input D) :
    Function.Bijective ((formalEvalProc D).app P) := by
  have hb := fun j t => formalEvalNat_app_bijective D (P.obj j t)
  exact ⟨fun s s' h => funext fun j => funext fun t => (hb j t).1 (congrFun (congrFun h j) t),
    fun y => ⟨fun j t => ((hb j t).2 (y j t)).choose,
      funext fun j => funext fun t => ((hb j t).2 (y j t)).choose_spec⟩⟩

end Strip

end Iut.Multiradial.MonoTheta
