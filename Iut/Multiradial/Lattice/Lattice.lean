/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Lattice.LogLinkHT
import Iut.Multiradial.LogLink.Column
import Iut.Multiradial.LogShell.NonArch
import Iut.Multiradial.PrimeStrip.ArcMonoAn
import Iut.Multiradial.ThetaLink.Link

/-!
# The Gaussian log-theta-lattice built from `D` (MR30 Phase I, WP-Λ; IUT III, Def. 1.4, Thm. 1.5)

IUT III, Definition 1.4 (`references/iut3.txt`, l.2583–2624): "Let `{n,mHT^{Θ±ellNF}}_{n,m∈Z}`
be a collection of distinct `Θ±ellNF`-Hodge theaters [relative to the given initial Θ-data]
indexed by pairs of integers. Then we shall refer to either of the diagrams […] — where the
vertical arrows are the full log-links, and the horizontal arrows are the `Θ^{×μ}`- and
`Θ^{×μ}_gau`-links of [IUTchII], Corollary 4.10, (iii) — as the log-theta-lattice. We shall refer
to the log-theta-lattice that involves the `Θ^{×μ}`- (respectively, `Θ^{×μ}_gau`-) links as
non-Gaussian (respectively, Gaussian)."

## What is constructed, and from which inputs

* **`ht D a`**, `a = (n, m) ∈ ℤ × ℤ`: the vertex `n,mHT^{Θ±ellNF}`, a copy of the Hodge theater
  `HT.ofThetaData D` built from `D` (WP-H2, `Theater/HT.lean`), as `coricProc` uses copies of the
  tautological `D⊢`-prime-strip. It depends on `D` only. "Distinct" is modelled by the index `a`.
* **`vert D a`**: the vertical arrow `n,mHT →log n,m+1HT`, the **full log-link**
  `fullLogLink (ht D a) (ht D (n, m + 1))` (`Lattice/LogLinkHT.lean`): the set of all log-links of
  Hodge theaters (IUT III, Prop. 1.3 (i)), each built over WP-L's `logLink` of the `F`-prime-strips
  of the vertex (which depends on a strip only through its `D`-prime-strip and the chosen Kummer
  identifications). Data-free. WP-L's tautological vertical line `logIter P`, `logIterLink`
  (`log(F_n) = F_{n+1}`, identity links) is a vertical line of `F`-prime-strips, not of Hodge
  theaters; the vertices here are copies of one theater, so the arrows are the full log-links
  between copies, as in Definition 1.4. Its `HT`-level analogue is `HT.logIter`, `HT.logIterLink`
  (`Lattice/LogLine.lean`): `HT.logLinkCan A : HTLogLink A (HT.log A)` exists with no hypotheses,
  whereas the nonemptiness of `vert D a` (between copies of one theater) uses IUT I, Cor. 5.3 (ii).
* **`horiz D a`**: the horizontal arrow `n,mHT → n+1,mHT`, the `Θ^{×μ}_gau`-link of WP-T,
  `thetaLink D 1` (`Multiradial/ThetaLink/Link.lean`), the full poly-isomorphism from the Θ-pilot
  data `thetaPilotData D 1` to the `q`-pilot data `qPilotData D`. **Dependency:** WP-T's pilot
  strips are built from `D` by formula (generator `(τ_v^{j²})_j`), **not** from the Hodge theaters
  `ht D a`, `ht D (n + 1, m)` (the passage `F^⊩ ↦ F^{⊩▶×μ}` of IUT II, Def. 4.9 (vi) on the strips
  of an `HT` is not formalised). So `horiz D a` does not depend on `a`; it is the same set for
  every arrow. The normalisation `C = 1` of the global part is a choice (WP-T: the data for
  different `C` are isomorphic, `thetaPilotData_siso`).

## Results of Theorem 1.5 (`references/iut3.txt`, l.2746–2952) and how they hold

* **(i) vertical coricity**: `vert_toD_bijective`, `vertCoric`: the vertical arrows induce the
  **full** poly-isomorphism of the associated `D`-data (`†D_>` and the
  `D-Θ^{±ell}NF`-Hodge theaters), and an element of `vert D a` is determined by the isomorphism it
  induces. Since `vert D a` is *defined* as the set of all log-links (Def. 1.4: "the vertical
  arrows are the full log-links"), the content is that every isomorphism of `D`-data lifts to a
  log-link and only one does. **Proved** from `HTLogLink.toD_bijective`, i.e. from IUT I,
  Corollary 5.3 (ii) for genuine `F`-prime-strips, under the Phase I named hypotheses of
  `Input.lean` (the conjunction used for Corollary 5.3 (ii) there). `vert_nonempty`: likewise.
  `ht_toDHT`: all vertices have the same associated `D-Θ^{±ell}NF`-Hodge theater on the nose,
  **by construction** (the vertices are copies).
* **(ii) horizontal coricity**: `horizCoric`: the unit portions of the elements of a horizontal
  arrow are **all** families of automorphisms of the `F^{⊢×μ}`-constituents `G_v ↷ O^{×μ}`,
  `v ∈ V^non`. **A restatement** of WP-T's `unitIso_surjective` (IUT II, Cor. 4.10 (iv) at
  `V^non`) for the strips of `D`; `V^arc` is not covered.
* **(iii) bi-coric `F^{⊢×μ}`-prime-strips**: only the horizontal part, i.e. (ii). The `V^non`-core
  `fmuModel D v` is the same at every vertex **by construction** (the pilot strips are those of
  `D`). The vertical part (the poly-isomorphisms `F^{⊢×μ}_△(n,mD_≻) ⥲ F^{⊢×μ}_△(n,m+1D_≻)` induced
  by the vertical arrows through `Ψ_cns(D_≻)`, IUT II Cor. 4.5 (iii), 4.10 (i)), the comparison
  "strictly smaller", and the Kummer isomorphisms `n,mF^{⊢×μ}_△ ⥲ F^{⊢×μ}_△(n,mD⊢_△)` are
  **not done** at the `F^{⊢×μ}`-level. At the level of the `V^non`-parts of the
  `D⊢`-prime-strips, the vertical and horizontal parts and the bi-coricity poly-isomorphisms are
  in `Lattice/BiCoric.lean` (WP-Λ2).
* **(iv) bi-coric mono-analytic log-shells**, in a weak form: `dVdash h a` is the `D⊢`-prime-strip
  of the vertex, the mono-analyticisation (IUT I, Def. 4.1 (iv); `DStrip.toVdash`, WP-H2c) of the
  `D`-prime-strip `†D_>` of its Θ-Hodge theater (the paper uses `n,mD⊢_△`, which it identifies
  with this one, IUT III Thm. 1.5 (iii), "natural identification isomorphism"; at `V^non` the
  identification is `vdashTaut` in `Lattice/BiCoric.lean`, WP-Λ2). `vertexLogShell h a` is WP-A1's
  `𝓘(n,mD⊢_△) = ∏_{v ∈ V^non} 𝓘(D⊢_v)`
  (`logShellFunctor`). `logShellEquiv`, `logShellEquiv_comp`: **every** isomorphism of these
  `D⊢`-prime-strips, between any two vertices, induces a bijection of the log-shells, compatibly
  with composition. This is **functoriality of WP-A1's functor**, not the paper's statement for
  the specific poly-isomorphisms of (iii) (which are not constructed). It is not shown that
  the paper's poly-isomorphisms of (iv), which come from (iii) (including the full horizontal
  poly-isomorphisms of the `F^{⊢×μ}`-strips, not induced by `D⊢`-isomorphisms), are among these
  bijections. The compatibility with Prop. 1.2 (viii) and the
  holomorphic log-shells `I_{n,mF_△}` are not done.
* **(v)** (bi-coric global realified Frobenioids `D^⊩(n,mD⊢_△)`): **not done**.
* **Non-commutativity** (IUT III, Remark 1.4.1 (i), l.2642–2654): `not_commute`, at the
  **field level**: at
  `v ∈ V^non`, the link `m → m + 1` of the column `logColumnKv v` (which is the genuine log-link of
  WP-L read through `ι : K_v → \bar{ℚ}_p` on principal units, `logColumnKv_link`) does not commute
  with any pair of maps of `K_v` that fix the principal units and send `q^N ↦ q^{N·j²}`
  (`log_theta_not_commute`, `Iut/LogLink/Column.lean`). The maps `Θ₀`, `Θ₁` are arbitrary maps of
  `K_v`, not elements of `horiz D a` (which act on monoids `O^▶ × O^{×μ}`, not on `K_v`); the
  statement does not depend on the vertex (WP-L's field-level log-link does not depend on `P`).

## Model replaced

This replaces the model `Iut/LogLink/Lattice.lean` (`LogThetaLattice`, which took the theaters,
the vertical and horizontal links and the local vertical lines as data; shell #17).
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory PrimeStrip Theater ThetaLink

variable (D : InitialThetaData.{0})

/-! ### The lattice -/

/-- **The vertex `n,mHT^{Θ±ellNF}` of the log-theta-lattice** (IUT III, Def. 1.4): a copy of the
Hodge theater built from `D` (`HT.ofThetaData D`). -/
def ht (_a : ℤ × ℤ) : HT D := HT.ofThetaData D

/-- **The vertical arrow `n,mHT →log n,m+1HT`** (IUT III, Def. 1.4): the full log-link
(IUT III, Prop. 1.3 (i)), the set of all log-links of Hodge theaters. -/
def vert (a : ℤ × ℤ) : Set (HTLogLink (ht D a) (ht D (a.1, a.2 + 1))) :=
  fullLogLink (ht D a) (ht D (a.1, a.2 + 1))

/-- **The horizontal arrow `n,mHT → n+1,mHT`** (IUT III, Def. 1.4, Gaussian): the
`Θ^{×μ}_gau`-link of WP-T (IUT II, Cor. 4.10 (iii)), the full poly-isomorphism of the
`F^{⊩▶×μ}`-prime-strip data built from `D` (normalisation `C = 1`); it does not depend on the
vertices, see the module docstring. -/
def horiz (_a : ℤ × ℤ) : Set ((thetaPilotData D 1).SIso (qPilotData D)) := thetaLink D 1

/-! ### Theorem 1.5 (i): vertical coricity -/

section Phase1

variable (h : Phase1StripHyp D)

/-- **All vertices have the same associated `D-Θ^{±ell}NF`-Hodge theater**, on the nose. True by
construction (`rfl`): the vertices are copies of `HT.ofThetaData D`. -/
theorem ht_toDHT (a b : ℤ × ℤ) : (ht D a).toDHT = (ht D b).toDHT := rfl

variable {D}

include h in
/-- **IUT III, Theorem 1.5 (i), vertical coricity, with uniqueness** (Prop. 1.3 (i), (ii)): an
element of the vertical arrow `n,mHT →log n,m+1HT` is determined by the isomorphism of the
associated `D`-data that it induces, and every such isomorphism is induced. From IUT I,
Corollary 5.3 (ii) for genuine `F`-prime-strips (`HTLogLink.toD_bijective`), under the Phase I
hypotheses `h` (the conjunction of `Input.lean`). -/
theorem vert_toD_bijective (a : ℤ × ℤ) :
    Function.Bijective (HTLogLink.toD : HTLogLink (ht D a) (ht D (a.1, a.2 + 1)) → _) :=
  HTLogLink.toD_bijective h.1 h.piToGQuotient fun v hv => (h.2 v hv).1

include h in
/-- **IUT III, Theorem 1.5 (i), vertical coricity**: the vertical arrows induce the full
poly-isomorphism between the associated `D-Θ^{±ell}NF`-Hodge theaters (and between the
associated `D`-prime-strips `†D_>`). Under `h`. -/
theorem vertCoric (a : ℤ × ℤ) :
    HTLogLink.toD '' vert D a = Set.univ ∧
      (fun L => (HTLogLink.toD L).2) '' vert D a = Set.univ := by
  have h1 : HTLogLink.toD '' vert D a = Set.univ :=
    fullLogLink_toD_image h.1 h.piToGQuotient (fun v hv => (h.2 v hv).1) _ _
  refine ⟨h1, Set.eq_univ_of_forall fun Ξ => ?_⟩
  obtain ⟨d⟩ := nonempty_toD (ht D a) (ht D (a.1, a.2 + 1))
  obtain ⟨L, hL, hLΞ⟩ := h1.symm ▸ Set.mem_univ (d.1, Ξ)
  exact ⟨L, hL, congrArg Prod.snd hLΞ⟩

include h in
/-- **The vertical arrows are nonempty** (under `h`). -/
theorem vert_nonempty (a : ℤ × ℤ) : (vert D a).Nonempty :=
  fullLogLink_nonempty h.1 h.piToGQuotient (fun v hv => (h.2 v hv).1) _ _

/-! ### Theorem 1.5 (ii): horizontal coricity -/

/-- **IUT III, Theorem 1.5 (ii), horizontal coricity, at `V^non`**: the unit portions of the
elements of the horizontal arrow `n,mHT → n+1,mHT` are all families of automorphisms of the
`F^{⊢×μ}`-constituents `G_v ↷ O^{×μ}` (the full poly-isomorphism of `F^{⊢×μ}`-prime-strips at
`V^non`). A restatement of WP-T's `unitIso_surjective` (IUT II, Cor. 4.10 (iv)) for the strips
built from `D`. -/
theorem horizCoric (a : ℤ × ℤ) (μ : ∀ v, (fmuModel D v).Iso (fmuModel D v)) :
    ∃ L ∈ horiz D a, ∀ v, unitIso L v = μ v :=
  unitIso_surjective 1 μ

/-- **The horizontal arrows are nonempty** (IUT II, Cor. 4.10 (iii), "[nonempty!]"; WP-T). -/
theorem horiz_nonempty (a : ℤ × ℤ) : (horiz D a).Nonempty :=
  thetaLink_nonempty D 1

/-! ### Theorem 1.5 (iv): log-shells of the `D⊢`-prime-strips of the vertices (weak form) -/

/-- **The `D⊢`-prime-strip of the vertex `a`**: the mono-analyticisation (IUT I, Def. 4.1 (iv))
of the `D`-prime-strip `†D_>` of the Θ-Hodge theater of `ht D a`, with the inputs at `V^non` from
`h`. -/
def dVdash (a : ℤ × ℤ) : DVdashStrip D :=
  DStrip.toVdash D (ht D a).theta.toD (fun v => ⟨h.1 v, fun hv => (h.2 v hv).1⟩)
    h.piToGQuotient

/-- **The mono-analytic log-shell of the vertex `a`** (IUT III, Thm. 1.5 (iv), `I_{n,mD⊢_△}`, with
`†D⊢_>` in place of `n,mD⊢_△`): `∏_{v ∈ V^non} 𝓘(D⊢_v)` of WP-A1. -/
def vertexLogShell (a : ℤ × ℤ) : Type :=
  (LogShell.logShellFunctor D).obj (dVdash h a)

/-- Any two vertices have isomorphic `D⊢`-prime-strips (all `D⊢`-prime-strips are isomorphic). -/
theorem nonempty_dVdash_hom (a b : ℤ × ℤ) :
    Nonempty (dVdash h a ⟶ dVdash h b) :=
  let f := Classical.choice (DVdashStrip.nonempty_iso (dVdash h a) (dVdash h b))
  ⟨show dVdash h a ⟶ dVdash h b from ((fun v => CatIsom.mk (f.1 v)), f.2)⟩

/-- **The bijection of log-shells induced by an isomorphism of the `D⊢`-prime-strips** of two
vertices (functoriality of WP-A1's `logShellFunctor` on the groupoid of `D⊢`-prime-strips). -/
def logShellEquiv {a b : ℤ × ℤ} (f : dVdash h a ⟶ dVdash h b) :
    vertexLogShell h a ≃ vertexLogShell h b :=
  ((LogShell.logShellFunctor D).mapIso (Groupoid.isoEquivHom _ _ |>.symm f)).toEquiv

/-- **Compatibility with composition**: the bijections of log-shells along a path of vertices
compose (functoriality). -/
theorem logShellEquiv_comp {a b c : ℤ × ℤ} (f : dVdash h a ⟶ dVdash h b)
    (g : dVdash h b ⟶ dVdash h c) :
    logShellEquiv h (f ≫ g) = (logShellEquiv h f).trans (logShellEquiv h g) := by
  ext x
  change (LogShell.logShellFunctor D).map (f ≫ g) x =
    (LogShell.logShellFunctor D).map g ((LogShell.logShellFunctor D).map f x)
  rw [Functor.map_comp, types_comp_apply]

end Phase1

/-! ### Non-commutativity (IUT III, Remark 1.4.1 (i); field level) -/

/-- **The vertical and horizontal arrows do not commute, at the field level** (IUT III,
Remark 1.4.1 (i)): at `v ∈ V^non`, for `q ∈ K_v` with `0 < ‖q‖ < 1` and `j² ≠ 1`, the link
`m → m + 1` of the column `logColumnKv v` (the genuine log-link read through `ι` on principal
units, `logColumnKv_link`) does not commute with any pair of maps of `K_v` that fix the
principal units and send `q^N ↦ q^{N·j²}` (`log_theta_not_commute`). The maps `Θ₀`, `Θ₁` are not
elements of `horiz D a`; see the module docstring. -/
theorem not_commute (v : Vnon D) (m : ℤ) {q : Kv D v} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {j : ℕ}
    (hj : j ^ 2 ≠ 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ u : Iut.LogLink.prinUnits (Kv D v), ∀ Θ₀ Θ₁ : Kv D v → Kv D v,
      (∀ w : Iut.LogLink.prinUnits (Kv D v), Θ₀ (Iut.LogLink.pval w) = Iut.LogLink.pval w) →
        Θ₁ (q ^ N) = q ^ (N * j ^ 2) →
        Θ₁ (((LogLink.logColumnKv v).link m).toFun (Iut.LogLink.pval u)) ≠
          ((LogLink.logColumnKv v).link m).toFun (Θ₀ (Iut.LogLink.pval u)) :=
  Iut.LogLink.log_theta_not_commute (Fact.out : (pv D v).Prime) (LogLink.norm_pv_lt_one v) _
    hq0 hq hj

end Iut.Multiradial
