/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogLink.Prop12
import Iut.LogLink.Column
import Iut.LogLink.Lattice

/-!
# The model vertical line of `Iut/LogLink/Column.lean` read off the genuine log-links (MR26)

(MR26, step 3: towards retiring shells #15 `LocalLogLink` and #16 `LogColumn`.) The model layer
`Iut/LogLink/*` works with vertical lines `LogColumn k` of copies of a local field `k`, whose
log-links (`LocalLogLink`) and Kummer isomorphisms are bicontinuous ring automorphisms of `k`
given as data. Here the model column at `k = K_v`, `v ∈ V^non`, is obtained from the genuine
vertical line `logIter P` of `Iut/Multiradial/LogLink/Prop12.lean` (the log-links
`F_n →log F_{n+1}` of genuine `F`-prime-strips), read in `K_v` through `ι : K_v → \bar{ℚ}_p` and
the Kummer isomorphisms `log(F_n)_v ≅ C_v`:

* `logColumnKv v`: an abbreviation for the tautological column `Iut.LogLink.LogColumn.taut (Kv D v)`
  of the model layer; its links are the genuine log-links read through
  `ι` (`logColumnKv_link`: at every level `n ≥ 0`, the link `n → n + 1` of the column, followed
  by `ι`, is the genuine log-link `logIter P n →log logIter P (n + 1)` on the principal units of
  `K_v`, read through `log(F_{n+1})_v ≅ C_v`) and whose Kummer isomorphisms are the identity of
  `K_v` (the Kummer isomorphisms of all the levels are the canonical `logFrobIso`);
* **`image_iter_subset_logIterSet`**: the iterates of the model column (`LogColumn.iter`), mapped
  by `ι`, lie in the genuine iterates `logIterSet P v n`. So the model's results on `logColumnKv v`
  (`LogColumn.upperSemiCompat`, `kummer_log_ne`, `exists_iter_one_norm_lt`, `logKummer_shift`)
  are statements about the genuine log-links.

## Remaining debts (`TODO(MR26)`, `TODO(MR21)`)

* The links of `logColumnKv v` are tautological: the field of every level `log(F_n)_v` is the
  model's `k∼`, read through the Kummer identification (`logLinkKummerNon`, whose field part is
  `log_k`), although since WP-L the levels `logIter P n` are built over the bases of `P`. A
  column depending on `P` needs the field of `†F_v` itself (see the debts of `Local.lean`).
* Shells #15 and #16 still stand: their consumers (`Lattice.lean`, `Split.lean`, `Global.lean`,
  `Thm311LGP.lean`) quantify over arbitrary `LocalLogLink`s/`LogColumn`s at the finite places of
  `F_mod`, not over the genuine log-links at `V^non`; replacing them needs the Kummer data of
  MR21 (a genuine isomorphism of `F`-prime-strips does not record the field structure that `φ`
  and `kum` carry).
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace LogLink

open PadicLogVolume PadicField
open Iut.Reconstruction Iut.Multiradial.PrimeStrip

variable {D : InitialThetaData.{0}} (v : Vnon D)

attribute [local instance] padicAlg finiteDimensional_Kv isAlgebraic_padicAlg

/-- **The model column of `K_v` is the tautological column** `Iut.LogLink.LogColumn.taut (Kv D v)`
(tautological log-links, identity Kummer isomorphisms; `log(F_n)_v ≅ C_v` is the canonical
`logFrobIso` at every level, see the debts above). It is an `abbrev`, not a second column: what
this file adds is `logColumnKv_link`, that its links are the genuine log-links of `logIter P`. -/
abbrev logColumnKv : Iut.LogLink.LogColumn (Kv D v) :=
  Iut.LogLink.LogColumn.taut (Kv D v)

/-- **The links of `logColumnKv v` are the genuine log-links of the vertical line**: for every
level `n ≥ 0` and every principal unit `w` of `K_v`, `ι` of the image of `w` under the link
`n → n + 1` of the column is the image of `w` under the genuine log-link
`logIter P n →log logIter P (n + 1)`, read through `log(F_{n+1})_v ≅ C_v`. -/
theorem logColumnKv_link (P : FStrip D) (n : ℕ) {w : Kv D v} (hw : ‖w - 1‖ < 1) :
    iotaV v (((logColumnKv v).link n).toFun w) =
      logRingEquiv (pv D v)
        (logLinkUnits (logIter P n) v (unitOfKv v (principalToUnitGroup hball_auto hw))) :=
  taut_toFun_eq_logLink v (logIter P n) hw

/-- **The iterates of the model column lie in the genuine iterates**: the images under `ι` of the
units of `K_v` and of their images under the `n`-th iterate of the links of `logColumnKv v`
(at any level `m`) lie in `logIterSet P v n`. -/
theorem image_iter_subset_logIterSet (P : FStrip D) :
    ∀ (n : ℕ) (m : ℤ), iotaV v '' (logColumnKv v).iter n m ⊆ logIterSet P v n
  | 0, _ => by
    rintro _ ⟨u, hu, rfl⟩
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact zero_ne_one ((norm_zero (E := Kv D v)).symm.trans hu)
    exact ⟨⟨Units.mk0 u hu0, (norm_eq_one_iff_nrm hball_auto u).1 hu⟩, rfl⟩
  | n + 1, m => by
    rintro _ ⟨_, ⟨u, hu, hu1, rfl⟩, rfl⟩
    have ih := image_iter_subset_logIterSet P n (m - 1) ⟨u, hu, rfl⟩
    exact ⟨(MulEquiv.subgroupCongr (unitsOneBar_eq (pv D v))).symm
      (unitsΩOf (iotaV v) (principalToUnitGroup hball_auto hu1)), ih,
      logColumnKv_link v P n hu1⟩

/-- **Upper semi-compatibility of the model column, read in the genuine log-shell**: the images
under `ι` of all the iterates of `logColumnKv v` lie in `ι(𝓘_{K_v})` (from
`logIterSet_subset_logShell`, through `image_iter_subset_logIterSet`). -/
theorem image_iter_subset_logShell (P : FStrip D) (n : ℕ) (m : ℤ) :
    iotaV v '' (logColumnKv v).iter n m ⊆ iotaV v '' logShell (Kv D v) (pv D v) :=
  (image_iter_subset_logIterSet v P n m).trans (logIterSet_subset_logShell P v n)

end LogLink

end Multiradial

end Iut
