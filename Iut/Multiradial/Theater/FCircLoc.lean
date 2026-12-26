/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.HodgeTheater.DStarCKu
import Iut.HodgeTheater.DStarCore
import Iut.Multiradial.PrimeStrip.Transport
import Iut.Multiradial.Theater.DecompEmb
import Iut.Multiradial.Theater.LocalCompletion
import Iut.Multiradial.Theater.LocalToGlobal

/-!
# The localisations `F^⊚|δ` at `v ∈ V^non` (MR30 Phase I, WP-H2f)

IUT I, Example 5.4 (iv) (`references/iut1.txt`, l.9051–9084): "by localizing at each of the
`δ`-valuations `∈ V(†D^⊚)`, one may construct, in a natural way, an `F`-prime-strip `†F^⊚|δ` —
which is well-defined up to isomorphism — from `†F^⊚` [i.e. […] from `O^{⊛×}`, equipped with its
natural `π₁(†D^⊚)`-action]. Indeed, at a nonarchimedean `δ`-valuation `v`, this follows by
considering the `p_v`-adic Frobenioids […] associated to the restrictions to suitable open
subgroups of `Π_{p₀} ⊆ π₁(†D^⊚)` […] of the pairs `Π_{p₀} ↷ O^▷_{F̄_{p₀}}`."

This file builds the non-archimedean part of `F^⊚|δ` for the model `F^⊚ = fCircFrob D`
(`Theater/NFBridge.lean`) at the `δ`-valuations of the model, i.e. at the places `v̲ = sectFin v`
of `K` over `v ∈ V_mod^non` whose decomposition groups are the images of `Π_v → π₁(C̲_K)`
(`piToCK`, IUT I, Example 4.3 (ii)).

## Contents

* **`decompGal D v : Π_v → Gal(F̄/F_mod)`**: `Π_v → π₁(C̲_K) → π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)`
  (`piToCK`, `piCKuCmod`, `piCmodPr`). The group `π₁(C̲_K)` acts on the rational functions
  `F̄^×` of `F^⊚` through this projection (`bCirc D` is `bStar D` pulled back along
  `π₁(C̲_K) ↪ π₁(C_{F_mod})`, and `bStar D` is `(F̄^×)^{(−)}` along `piCmodPr`).
* **`LocEmb D v`**: the embeddings `ι : F̄ ↪ \bar{ℚ}_{p_v}` that are equivariant for
  `decompGal D v` and `piToG D v : Π_v → G_v` (`ι(ρ(g) y) = π(g) ι(y)`). Such an `ι` is the
  datum "the place `p₀` of `F̄` over `v̲`, with `F̄_{p₀} ⊆ \bar{ℚ}_{p_v}`" of IUT I.
* **`decompEmbExists D : DecompEmbExists D`**: `LocEmb D v` is nonempty for every `v ∈ V^non`.
  **Proved**, no named hypotheses (`exists_decompEmb`, `Theater/DecompEmb.lean`: every map is
  followed on the fields of constants).
* **`fCircLocFrob D v ι`**: the localisation `F^⊚|_v` at `v ∈ V^non`, the Galois model Frobenioid
  over `D_v = B^{(temp)}(Π_v)⁰` of the `Π_v`-module `L_v(ι(F̄))^×` (the completion of `F̄` along
  `ι`,
  `LocMul`) with `Φ = ord(O^▷)^{pf} ≅ ℚ_{≥0}`.
* **`fCircLoc_level`**: its rational functions at level `Π_v/U` are exactly the units of
  `L_v(ι(F̄^{ρ(U)}))`, **the completion of the fixed field `F̄^{ρ(U)}`**; the fixed fields
  `F̄^{ρ(U)}` are where the rational functions of `F^⊚` live (`bGalNF`). Proved
  (`LocMul.fixed_iff_mem_locField`, from the generic `locField_eq_fixedField`).
* **`fCircLocIso D v ι : F^⊚|_v ≅ C_v`**: the identification with `C_v = cvFrob D v` (IUT I,
  Examples 3.2 (iii), 3.3 (i)), from `L_v(ι(F̄)) = \bar{ℚ}_{p_v}` (`locUnion_eq_top`). Together
  with `fCircLoc_level` and `locField_eq_fixedField` this is the statement "completions of the
  fixed fields identified with `C_v`" of the plan.
* **`fCircLocComp`**, **`fCircLocNon D ι`**: the constituent `F_v`-part and the non-archimedean
  part (`FStripNon`) of the `F`-prime-strip `F^⊚|δ`.

## What the construction uses (honesty)

`fCircLocFrob D v ι` depends on `F^⊚` only through the `π₁(C̲_K)`-module `F̄` from which the
model `fCircFrob D` is built (not through the category `fCircFrob D`), and on the local data
`Π_v`, `π : Π_v → G_v`, `L_v`, and the chosen `ι ∈ LocEmb D v`. The `Π_v`-module and the level
statement use the decomposition map `decompGal D v` only through the equivariance of `ι`. The
isomorphism with `C_v` is a theorem (`L_v(ι(F̄)) = \bar{ℚ}_p`, from the density of `\bar{ℚ}` and
infinite Galois theory), not a definitional equality: `F^⊚|_v` is not defined as `C_v`.

## Deviations and what is not done

* The completion of `F̄^{ρ(U)}` is defined as the compositum `L_v · ι(F̄^{ρ(U)})`; that it is the
  topological closure of `ι(F̄^{ρ(U)})` (it contains `ι(K)`, dense in `L_v = ι(K_v)`) is not
  formalised.
* Only the localisation at the model's `δ`-valuations (the places `sectFin v`, through
  `piToCK`) is built. Other `δ`-valuations (Example 5.4 (iii): the fibre of `V^{±un} → V_mod`)
  would use the decomposition groups of other places; IUT I regards `F^⊚|δ` as defined only up to
  isomorphism for this reason.
* At `v ∈ V^bad` the paper uses "tempered analogues" of the open subgroups ([SemiAnbd] Thm 6.6).
  Here `Π_v` is the tempered group and `decompGal`, `piToG` factor through `π₁^temp → π₁^et`
  (`piToXK`, `piToG`); the localised Frobenioid is the base-field-theoretic hull `C_v`, as for
  the constituents of `F`-prime-strips (IUT I, Definition 5.2 (i)(a)). It does **not** use the
  tempered Frobenioid `tempFrobVF` or its rigidity (#67, #69).
* `V^arc` is not done: IUT I uses [AbsTopIII] Cor 2.8, 2.9 (the Aut-holomorphic orbispace of
  `v`). WP-ARC (`PrimeStrip/ArcLattice.lean`, `PrimeStrip/ArcLoc.lean`) makes the archimedean
  model `E_{Λ_v}` depend on `v` (formerly the fixed `E_{Λ₀}`, caveat H5) and proves the
  field-theoretic steps (equivariant `ι : F̄ ↪ ℂ`, `ι(F̄)` dense, the curve along `ι` is `E_v`);
  WP-ARC2 (`Theater/FCircLocArc.lean`) builds the Aut-holomorphic space of the localisation (the
  points of `E_v` with the analytic structure of `ℂ²`) and `F^⊚|_v ≅ F_v`, under the named debt
  `WeierstrassAnalyticIso`; `ψ^NF` at `V^arc` is `Theater/NFBridgePsiArc.lean`.
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory NumberField Iut.Frobenioid Iut.Anabelian Iut.HodgeTheater PrimeStrip

variable (D : InitialThetaData.{0})

variable (v : Vnon D)

/-- **The decomposition map `Π_v → Gal(F̄/F_mod)`**:
`Π_v → π₁(C̲_K) → π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)`
(`piToCK`, IUT I, Example 4.3 (ii); `piCKuCmod`; `piCmodPr`). -/
def decompGal : (Piv D v).carrier →* GalG (Fmod D) D.Fbar :=
  (piCmodPr D).comp ((piCKuCmod D).toMonoidHom.comp (piToCK D v).toMonoidHom)

/-- **Equivariant embeddings `ι : F̄ ↪ \bar{ℚ}_{p_v}`**: `ι(ρ(g) y) = π(g) ι(y)` for the
decomposition map `ρ = decompGal D v` and `π = piToG D v : Π_v → G_v`. Such an `ι` is the place
`p₀` of `F̄` over `v̲` of IUT I, Example 5.4 (iv), together with `F̄_{p₀} ⊆ \bar{ℚ}_{p_v}`. -/
def LocEmb : Type :=
  {ι : D.Fbar →+* PadicAlgCl (pv D v) // ∀ g y, ι (decompGal D v g y) = piToG D v g (ι y)}

/-- **Equivariant embeddings exist** at every `v ∈ V^non` (the statement; proved below as
`decompEmbExists`). -/
def DecompEmbExists : Prop := ∀ v : Vnon D, Nonempty (LocEmb D v)

/-- **Equivariant embeddings exist** at every `v ∈ V^non`; no named hypotheses. Every map in
`decompGal D v` and in `piToG D v` is induced on the fields of constants by restriction along a
field embedding (`genuinePi1BaseChange`: `resGal` along `ιΩ`; the coverings `genuinePi1Cover`;
`piCKToCmod`: the ring isomorphism of `PiCKConstCompat`; `piCmodPr`: `galConstEquiv`; `piToG`:
`kbarEquiv`), and the composite of these embeddings is an element of `LocEmb D v`
(`exists_decompEmb`, `Theater/DecompEmb.lean`). -/
theorem decompEmbExists : DecompEmbExists D := fun v => by
  obtain ⟨ι, hι⟩ := exists_decompEmb D v
  exact ⟨⟨ι, hι⟩⟩

variable {D v}

/-- The `Π_v`-module `L_v(ι(F̄))^×`. -/
abbrev LocMulV (ι : LocEmb D v) : Type := LocMul (Lv D v) (piToG D v) ι.1

variable (D v) in
/-- **The localisation `F^⊚|_v` at `v ∈ V^non`** (IUT I, Example 5.4 (iv)): the Galois model
Frobenioid over `D_v = B^{(temp)}(Π_v)⁰` of `L_v(ι(F̄))^×` with `ord` and `Φ = ℚ_{≥0}`. -/
def fCircLocFrob (ι : LocEmb D v) : FrobCat :=
  FrobCat.ofModel (GaloisModel (Piv D v).carrier (LocMul.ord (piToG D v) ι.1) LocMul.ord_smul
      PAdicGalois.gammaQ)
    (Model.toElem (constPhi (OrbitObj (Piv D v).carrier) PAdicGalois.gammaQ)
      (bGal (Piv D v).carrier (LocMul.ord (piToG D v) ι.1) LocMul.ord_smul PAdicGalois.gammaQ)
      (divGal (Piv D v).carrier (LocMul.ord (piToG D v) ι.1) LocMul.ord_smul PAdicGalois.gammaQ))

/-- **The rational functions of `F^⊚|_v` at level `Π_v/U` are the units of the completion of
`F̄^{ρ(U)}`**: an element of `L_v(ι(F̄))^×` is fixed by `U` iff it lies in `L_v(ι(F̄^{ρ(U)}))`,
`ρ = decompGal D v`. -/
theorem fCircLoc_level (ι : LocEmb D v) (U : Subgroup (Piv D v).carrier) (x : LocMulV ι) :
    (∀ g ∈ U, g • x = x) ↔ ((Additive.toMul x.val : (PadicAlgCl (pv D v))ˣ) :
      PadicAlgCl (pv D v)) ∈ locField (Lv D v) ι.1 (decompGal D v) U :=
  LocMul.fixed_iff_mem_locField ι.2 U x

/-- **`F^⊚|_v ≅ C_v`** (IUT I, Example 5.4 (iv) with Examples 3.2 (iii), 3.3 (i)): the isomorphism
of Galois model Frobenioids given by `L_v(ι(F̄))^× = \bar{ℚ}_{p_v}^×` (`LocMul.equiv`, from
`locUnion_eq_top`), the identity on `Π_v` and on `Φ`. -/
def fCircLocIso (ι : LocEmb D v) : (fCircLocFrob D v ι).Iso (cvFrob D v) :=
  GaloisModel.isoOf (ContinuousMulEquiv.refl _)
    (LocMul.equiv (piToG D v) ι.1 : LocMulV ι ≃+ PiMul D v) (fun _ _ => rfl) (fun _ => rfl)

variable (D v) in
/-- **The constituent at `v ∈ V^non` of `F^⊚|δ`** (an `F`-prime-strip constituent, IUT I,
Definition 5.2 (i)(a)). -/
def fCircLocComp (ι : LocEmb D v) : FComp D v := ⟨fCircLocFrob D v ι, ⟨fCircLocIso ι⟩⟩

variable (D) in
/-- **The non-archimedean part of the `F`-prime-strip `F^⊚|δ`** (IUT I, Example 5.4 (iv)), for a
choice of equivariant embeddings at every `v ∈ V^non`. -/
def fCircLocNon (ι : ∀ v : Vnon D, LocEmb D v) : FStripNon D := ⟨fun v => fCircLocComp D v (ι v)⟩

end Iut.Multiradial.Theater
