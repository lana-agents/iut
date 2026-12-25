/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.Kummer
import Iut.Multiradial.Main
import Iut.Multiradial.Theater.HT

/-!
# Kummer isomorphisms of log-shells and the region `kumRegion` (MR30 Phase I, WP-K)

IUT III, Proposition 3.5 (`references/iut3.txt`, l.5832–5998), (i): "we obtain Kummer
isomorphisms of [collections of] monoids `Ψ_{F_LGP}(n,mHT^{Θ±ellNF})_v ⥲
Ψ_LGP(n,∘HT^{D-Θ±ellNF})_v`", compatible with "the Kummer isomorphisms of labeled data
`Ψ_cns(n,m′F_≻)_t ⥲ Ψ_cns(n,∘D_≻)_t` of [IUTchII], Corollary 4.6, (iii)". (ii)(a)
(Nonarchimedean Primes): "the topological module `I(S^±_{j+1}F(n,∘D_≻)_{v_ℚ})` […] contains the
images of the submodules of Galois invariants […] of the groups of units
`(Ψ_cns(n,mF_≻)_{|t|})^×_v`, for `V ∋ v | v_ℚ` and `|t| ∈ {0, …, j}`, via both (1) the tensor
product, over such `|t|`, of the [relevant] Kummer isomorphisms of (i), and (2) the tensor product,
over such `|t|`, of the pre-composite of these Kummer isomorphisms with the `m′`-th iterates […]
of the log-links, for `m′ ≥ 1`, of the `n`-th column of the Gaussian log-theta-lattice". The
statement ends with the "log-Kummer correspondence" between "the totality, as `m` ranges over the
elements of `ℤ`, of the various groups of units" and their actions on the coric `I^ℚ` labeled by
`n, ∘`.

## What is constructed, and from which inputs

* **The column** is an arbitrary family `H : ℤ → HT D` of Hodge theaters (the vertices
  `n,mHT^{Θ±ellNF}`, `m ∈ ℤ`, of one column of the log-theta-lattice); a label `t ∈ F_ℓ` is read
  in each vertex through the chart of its index group `T` (`labelAt`).
* **`frobRegion H m t v`** `⊆ \bar{ℚ}_p`, `v ∈ V^non`: the union over `m′ ≥ 0` of the `m′`-th
  log-iterates (`LogLink.logIterSet`, WP-L) of the units `O^×_{K_v}` of the `F`-prime-strip with
  label `t` of the vertex `m - m′` (`m′ = 0` gives the units of the vertex `m` itself). These are
  the sets (1) (`m′ = 0`) and (2) (`m′ ≥ 1`) of Proposition 3.5 (ii)(a), for a single `|t|`
  (no tensor product). The units `O^×_{K_v}` are the `G_v`-invariants of `O^×_{\bar{ℚ}_p}`.
  **Dependency, precisely:** it depends on `H` only through the `F`-prime-strips
  `(H (m - m′)).FT (labelAt …)`, and on these not at all: the field `k∼` of WP-L's log-link is
  the model's (read through the chosen Kummer identifications, `LogLink/Local.lean`), so
  `logIterSet P` does not depend on `P`. This is recorded as `frobRegion_eq`, which **holds by
  construction** (proved by induction, each step `rfl`).
* **The Kummer isomorphism of log-shells** at the coric `D⊢`-prime-strip is WP-A1's
  `LogShell.kummerTaut'` (IUT III, Proposition 1.2 (viii)): `𝓘(∘D⊢_v) → \bar{ℚ}_p`, injective
  with image `ι(𝓘_{K_v})`, built from local class field theory (`oxMuGalEquiv`) and `log_k`.
  It is the Kummer isomorphism read through the identity identification
  `∘D⊢_v = B(G_v)⁰`; other identifications change it by `Aut(G_v)`, which is absorbed by (Ind2).
* **`kumRegion H n m`** `⊆ ∏_{j,t,v} 𝓘(Prc(n,∘D⊢_T)_{j,t,v})`, the factors of the raw output (a)
  (`LogShell.capsuleShells` at `coricProc D n`): the elements whose factor `(j, t, v)`,
  `v ∈ V^non`, is the preimage under the Kummer isomorphism of `frobRegion H m t v` (label
  `t ∈ {0, …, j}` of the capsule `j`). **At `V^arc` there is no condition** (the factor is the
  whole `π`-disc): the archimedean Kummer isomorphism and Proposition 3.5 (ii)(b) are **not
  done**.

## Results and how they hold

* **`kummer_image_kumRegionV`** (the single-factor form of IUT III, Proposition 3.5 (ii)(a),
  `j = 0`, at one `v ∈ V^non`): the Kummer isomorphism maps the étale-like region of a factor
  **onto** the Frobenius-like region, i.e. `𝓘(∘D⊢_v)` contains the preimages of all units and of
  all their log-iterates. **Proved**, from WP-L's `logIterSet_subset_logShell` (IUT III,
  Proposition 1.2 (v), (vi): `log` maps units into the log-shell) and WP-A1's
  `range_kummerTaut'` (Proposition 1.2 (viii)). Unconditional.
* **`kumRegion_upperSemiCompatible`** (the shape of the (Ind3) clause of Theorem 3.11 (ii)(a)):
  the regions `kumRegion H n m`, `m ∈ ℤ`, are upper semi-compatible with the possible images of
  the region of the output `alg D (coricProc D n)`. **Holds by construction**: the datum (a) of
  WP-RAW's raw output is the whole log-shell, so its possible images are everything
  (`possibleRegion_alg`). The content of the paper's statement sits in
  `kummer_image_kumRegionV` (the region is the preimage of the Frobenius-like units, and the
  preimage is as large as the Frobenius-like set), not in this inclusion.

## Not done

* The tensor products over `|t| ≤ j` (the tensor packets of WP-A3 contain the factors, but the
  Kummer isomorphism is not extended to the packets), the `ℚ`-spans `I^ℚ`, the log-volumes of
  `kumRegion` (IUT III, Proposition 3.9), `V^arc` (Proposition 3.5 (ii)(b)), and the splitting
  monoids at `V^bad` (Proposition 3.5 (ii)(c); see `Kummer/Split.lean` for what exists).
* The Frobenius-like monoid `O^▷(†C_v)` of an `F`-prime-strip is not extracted from the
  category `†C_v` (WP-L "not done"); this is why `frobRegion` does not depend on the vertex.
-/

noncomputable section

namespace Iut.Multiradial.Kummer

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.Multiradial.LogShell

variable {D : InitialThetaData.{0}}

/-! ### The Frobenius-like region of a column -/

/-- **The element with label `t ∈ F_ℓ` of the index group of a Hodge theater**, read through the
chart of `T` (IUT I, Definition 6.1 (i)). -/
def labelAt (A : HT D) (t : ZMod D.ℓ) : A.T.carrier := A.T.chart.symm t

/-- **The Frobenius-like region at the vertex `m` of a column `H`**, label `t`, place
`v ∈ V^non` (IUT III, Proposition 3.5 (ii)(a), the sets (1) and (2) for one `|t|`): the union
over `m′ ≥ 0` of the `m′`-th log-iterates of the units `O^×_{K_v}` of the `F`-prime-strip with
label `t` of the vertex `m - m′`. -/
def frobRegion (H : ℤ → HT D) (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D) :
    Set (PadicAlgCl (pv D v)) :=
  ⋃ k : ℕ, LogLink.logIterSet ((H (m - k)).FT (labelAt (H (m - k)) t)) v k

/-- **WP-L's log-iterates do not depend on the strip.** Holds by construction: the field `k∼` of
the log-link is the model's (`LogLink.logLinkField P v := LogField (pv D v)`), so every step is
`rfl`. -/
theorem logIterSet_eq (P Q : FStrip D) (v : Vnon D) :
    ∀ k, LogLink.logIterSet P v k = LogLink.logIterSet Q v k
  | 0 => rfl
  | k + 1 => by
    change {y | ∃ u : unitsOneBar (pv D v),
        ((u : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v)) ∈ LogLink.logIterSet P v k ∧
          y = LogLink.logRingEquiv (pv D v)
            (LogLink.logLinkUnits (LogLink.logIter P k) v (QuotientGroup.mk u))} =
      {y | ∃ u : unitsOneBar (pv D v),
        ((u : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v)) ∈ LogLink.logIterSet Q v k ∧
          y = LogLink.logRingEquiv (pv D v)
            (LogLink.logLinkUnits (LogLink.logIter Q k) v (QuotientGroup.mk u))}
    rw [logIterSet_eq P Q v k]
    rfl

/-- **The Frobenius-like region does not depend on the column.** Holds by construction
(`logIterSet_eq`): it is the union of the log-iterates of the units at the tautological strip. -/
theorem frobRegion_eq (H : ℤ → HT D) (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D) :
    frobRegion H m t v = ⋃ k : ℕ, LogLink.logIterSet (FStrip.ofThetaData D) v k := by
  unfold frobRegion
  exact Set.iUnion_congr fun k => logIterSet_eq _ _ v k

/-- **The Frobenius-like region lies in the holomorphic log-shell** `ι(𝓘_{K_v})` (IUT III,
Proposition 1.2 (v), (vi), for all log-iterates; WP-L's `logIterSet_subset_logShell`). -/
theorem frobRegion_subset_logShell (H : ℤ → HT D) (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D) :
    frobRegion H m t v ⊆ LogLink.iotaV v '' Iut.logShell (Kv D v) (pv D v) :=
  Set.iUnion_subset fun _ => LogLink.logIterSet_subset_logShell _ v _

/-- The units of the vertex `m` itself (`m′ = 0`) are in the region. -/
theorem units_subset_frobRegion (H : ℤ → HT D) (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D) :
    LogLink.logIterSet ((H m).FT (labelAt (H m) t)) v 0 ⊆ frobRegion H m t v := by
  intro y hy
  refine Set.mem_iUnion.2 ⟨0, ?_⟩
  rw [logIterSet_eq _ ((H m).FT (labelAt (H m) t)) v 0]
  exact hy

/-! ### The étale-like region through the Kummer isomorphism -/

/-- **The étale-like region of one factor** `𝓘(∘D⊢_v)`, `v ∈ V^non`: the preimage of the
Frobenius-like region under the Kummer isomorphism `kummerTaut'` (IUT III, Proposition 1.2
(viii)). -/
def kumRegionV (H : ℤ → HT D) (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D) :
    Set (LogShellV' ((DVdashStrip.ofThetaData D).non.comp v)) :=
  kummerTaut' v ⁻¹' frobRegion H m t v

/-- **IUT III, Proposition 3.5 (ii)(a), single-factor form** (`j = 0`, one `v ∈ V^non`): the
Kummer isomorphism `𝓘(∘D⊢_v) → \bar{ℚ}_p` maps the étale-like region **onto** the
Frobenius-like region, i.e. the units of every vertex of the column and all their log-iterates
have Kummer preimages in the coric log-shell `𝓘(∘D⊢_v)`. Proved from
`frobRegion_subset_logShell` and `range_kummerTaut'`; unconditional. -/
theorem kummer_image_kumRegionV (H : ℤ → HT D) (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D) :
    kummerTaut' v '' kumRegionV H m t v = frobRegion H m t v := by
  refine Set.image_preimage_eq_of_subset ?_
  rw [range_kummerTaut']
  exact frobRegion_subset_logShell H m t v

/-- The Kummer isomorphism restricted to the étale-like region is a bijection onto the
Frobenius-like region (`kummerTaut'_injective`, `kummer_image_kumRegionV`). -/
def kumRegionVEquiv (H : ℤ → HT D) (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D) :
    kumRegionV H m t v ≃ frobRegion H m t v :=
  Equiv.ofBijective (fun s => ⟨kummerTaut' v s, s.2⟩)
    ⟨fun _ _ h => Subtype.ext (kummerTaut'_injective v (congrArg Subtype.val h)), fun y => by
      have hy : (y : PadicAlgCl (pv D v)) ∈ kummerTaut' v '' kumRegionV H m t v :=
        (kummer_image_kumRegionV H m t v).symm ▸ y.2
      obtain ⟨s, hs, hsy⟩ := hy
      exact ⟨⟨s, hs⟩, Subtype.ext hsy⟩⟩

/-- **The region of the vertex `m` of the column `H`, in the coordinates of the coric procession
`Prc(n,∘D⊢_T)`** (the factors of the raw output (a)): the elements whose factor `(j, t, v)`,
`v ∈ V^non`, lies in `kumRegionV H m t v` (label `t ∈ {0, …, j}`). No condition at `V^arc`. -/
def kumRegion (H : ℤ → HT D) (n m : ℤ) : Set ((capsuleShells D).obj (coricProc D n)) :=
  {x | ∀ (j : Fin (lstar D + 1)) (t : Fin (j + 1)) (v : Vnon D),
    (x j t).1 v ∈ kumRegionV H m (t : ℕ) v}

/-- **The shape of the (Ind3) clause of IUT III, Theorem 3.11 (ii)(a)**, for the column `H`: the
regions `kumRegion H n m`, `m ∈ ℤ`, are upper semi-compatible with the possible images of the
region of the output `alg D (coricProc D n)`. **Holds by construction**: the datum (a) of the raw
output is the whole log-shell, so its possible images are everything (`possibleRegion_alg`). The
content of Proposition 3.5 (ii)(a) is `kummer_image_kumRegionV`, not this inclusion. -/
theorem kumRegion_upperSemiCompatible (H : ℤ → HT D) (n : ℤ) :
    UpperSemiCompatible (fun m => kumRegion H n m)
      (MRRep.possibleRegion (reg D (coricProc D n)) (alg D (coricProc D n))) := fun m => by
  rw [possibleRegion_alg]
  exact Set.subset_univ _

end Iut.Multiradial.Kummer

end
