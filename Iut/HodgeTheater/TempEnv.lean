/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.HodgeTheater.TempSlotModel
import Iut.Multiradial.MonoTheta.Env

/-!
# Mono-theta environments of the tempered Frobenioid `tempFrob T v` (IUT II, Prop. 1.1–1.3; MR23)

The constructions of `Iut/Multiradial/MonoTheta/Env.lean` for the tempered Frobenioid
`tempFrob T v` of the tempered slot (`HodgeTheater/TempSlotModel.lean`) over
`D_v = B^temp(Π_v)⁰`, `v ∈ V^bad`:

* `tempEnvF T v Θ htf`: the Frobenius-like mono-theta environment of `tempFrob T v` (IUT II,
  Prop. 1.2) of Frobenioid-theoretic theta data `Θ` on `tempFrob T v`;
* `tempEnvD`: the étale-like mono-theta environment of a theta setting on `Π_v` (IUT II,
  Prop. 1.1);
* `tempKummer`: the Kummer isomorphism `tempEnvF ≅ tempEnvD` (IUT II, Prop. 1.3), and
  `tempEnvF_isCyc_iff_envD`, `tempEnvF_isCyc_iff_kummerUnit`: cyclotomic rigidity of
  `tempEnvF` is that of `tempEnvD` composed with `tempKummer`, and it is the Kummer class of the
  theta function.
-/

-- TODO(MR23): construct `Θ` from the theta function on the genuine data `tempFrobV` (MR18 T10,
-- `PrimeStrip/PivTateFrob.lean`) and discharge `hKummer` ([EtTh], Prop. 5.2(iii)); take the
-- projective system over `N` (`M^Θ_*`, IUT II, Prop. 1.1, 1.2); replace `MonoThetaKummer.envF`,
-- `envD`, `kum` (`LogLink/Thm311Rest.lean`, shell #25) by these.

namespace Iut

namespace HodgeTheater

open CategoryTheory Iut.Frobenioid Iut.Frobenioid.TemperedFrobenioidData Iut.EtaleTheta
  Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip

variable {D : InitialThetaData.{0}} (T : ∀ v : Vnon D, TemperedFrobenioidData (Piv D v).carrier)
  (v : Vnon D)

/-- The category of `tempFrob T v` is the tempered Frobenioid `(T v).Frob`, so Frobenioid-theoretic
theta data on `tempFrob T v` are `FrobThetaData (T v)`. -/
lemma tempFrob_C : (tempFrob T v).C = Cat.of (T v).Frob := rfl

/-- **The Frobenius-like mono-theta environment of `tempFrob T v`** (IUT II, Prop. 1.2). -/
abbrev tempEnvF (Θ : FrobThetaData (T v)) (htf : Θ.NoTorsion) : MonoThetaEnv.{0} :=
  envF Θ htf

variable {Gk μ : Type} [Group Gk] [CommGroup μ] [TopologicalSpace μ] [DiscreteTopology μ]
  (aug : (Piv D v).carrier →* Gk) (ψ : Gk →* MulAut μ) (Kum : Subgroup (Gk → μ))
  (hψ : IsOpen ((act aug ψ).ker : Set (Piv D v).carrier)) (hKum : ∀ κ ∈ Kum, IsCocycle ψ κ)

/-- **The étale-like mono-theta environment of `Π_v`** (IUT II, Prop. 1.1). -/
abbrev tempEnvD {PY PYdd : Subgroup (Piv D v).carrier} (hle : PYdd ≤ PY) {η : PYdd → μ}
    (hη : IsCocycle (actDD aug ψ PYdd) η) : MonoThetaEnv.{0} :=
  envD (Piv D v).carrier aug ψ Kum hψ hKum hle hη

variable {T v} (Θ : FrobThetaData (T v)) (htf : Θ.NoTorsion) (ι : Θ.mu ≃* μ)
  (hact : ∀ (x : (Piv D v).carrier) (m : Θ.mu), ((psiF Θ ψ ι (aug x) m : Θ.mu) : Aut Θ.Y) =
    sgp Θ.hs Θ.π Θ.hsfix x * m * (sgp Θ.hs Θ.π Θ.hsfix x)⁻¹)
  (hKumF : ∀ c : constRoots Θ.N Θ.Kcst, ∃ κ ∈ kumF Θ Kum ι,
    ∀ x, κ (aug x) = kapC Θ.hs Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf c x)
  (hKumF' : ∀ κ ∈ kumF Θ Kum ι, ∃ c : constRoots Θ.N Θ.Kcst,
    ∀ x, κ (aug x) = kapC Θ.hs Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf c x)
  {η : Θ.PYdd → μ} (hη : IsCocycle (actDD aug ψ Θ.PYdd) η)
  (hKummer : Cohomologous (actDD aug ψ Θ.PYdd) (etaF Θ ι) η)

/-- **The Kummer isomorphism `tempEnvF ≅ tempEnvD`** (IUT II, Prop. 1.3). -/
def tempKummer :
    MonoThetaEnv.Iso (tempEnvF T v Θ htf) (tempEnvD v aug ψ Kum hψ hKum Θ.hle hη) :=
  kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer

/-- **`cyclotomicRigidity (tempEnvF) = cyclotomicRigidity (tempEnvD) ∘ tempKummer`** (IUT II,
Prop. 1.3; `isCyc_envF_iff_envD`). -/
theorem tempEnvF_isCyc_iff_envD (L Kθ : Subgroup (Piv D v).carrier) (t m : (tempEnvF T v Θ htf).G) :
    (envFInputs Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ).IsCyc t m ↔
      (envDInputs (Piv D v).carrier aug ψ Kum hψ hKum Θ.hle hη L Kθ).IsCyc
        ((tempKummer aug ψ Kum hψ hKum Θ htf ι hact hKumF hKumF' hη hKummer).e t)
        ((tempKummer aug ψ Kum hψ hKum Θ htf ι hact hKumF hKumF' hη hKummer).e m) :=
  isCyc_envF_iff_envD Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ t m

open scoped commutatorElement in
/-- **Cyclotomic rigidity of `tempEnvF` is the Kummer class of the theta function** (IUT II,
Prop. 1.3; [EtTh], Cor. 2.19(i), Prop. 5.5; `isCyc_envF_iff_kummerUnit`). -/
theorem tempEnvF_isCyc_iff_kummerUnit [Finite μ] (hPY : Envelope.FISlim Θ.PY)
    (hG : ∀ τ : Gk, (∀ σ, τ * σ = σ * τ) → τ = 1) (hsurj : ∀ σ : Gk, ∃ h ∈ Θ.PY, aug h = σ)
    (L Kθ : Subgroup (Piv D v).carrier) (hKL : Kθ ≤ L) (hLdd : L ≤ Θ.PYdd)
    (hLg : ∀ l ∈ L, aug l = 1) (hη13 : ∀ k (hk : k ∈ Θ.PYdd), k ∈ Kθ → η ⟨k, hk⟩ = 1)
    (hL : Subgroup.closure {c | c ∈ L ∧ ∃ a b, aug a = 1 ∧ b ∈ Θ.PY ∧ aug b = 1 ∧ c = ⁅a, b⁆} ⊔
      Kθ = L)
    (t m : (tempEnvF T v Θ htf).G) :
    (envFInputs Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ).IsCyc t m ↔
      ∃ l : Θ.PYdd, (l : (Piv D v).carrier) ∈ L ∧ t = Θ.sPi l ∧ m = Θ.inlE (Θ.delta l) ∧
        ((Θ.delta l : Θ.mu) : Aut Θ.Y) = (Θ.kummerUnitAut l)⁻¹ :=
  isCyc_envF_iff_kummerUnit Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer hPY hG hsurj
    L Kθ hKL hLdd hLg hη13 hL t m

end HodgeTheater

end Iut
