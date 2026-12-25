/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.HodgeTheater.FRlfGlobal
import Iut.LogLink.Column

/-!
# Model local vertical lines at the finite places of `F_mod`

The model statements of IUT III, Theorem 3.11 in `Iut/LogLink/Thm311*.lean` (and their
consumers in `Iut/WallEquiv`) are about the local vertical lines `LogColumn (K_w)` of the model
layer (shell #16: log-links and Kummer isomorphisms given as data), one for each column `n` of the
lattice and each finite place `w` of `F_mod`. `ModelColumns D` is the type of such families.

Until WP-Λ these were the field `loc` of the model structure `LogThetaLattice` (deleted with
`Iut/LogLink/Lattice.lean`, shell #17), which also took the Hodge theaters, the vertical log-links
and the horizontal Θ-links as data. The genuine log-theta-lattice built from `D` is
`Iut.Multiradial.ht`, `vert`, `horiz` (`Iut/Multiradial/Lattice/Lattice.lean`); the local columns
remain model data, not computed from it.
-/

namespace Iut

namespace LogLink

open NumberField HodgeTheater

variable (D : InitialThetaData.{0})

/-- **Model local vertical lines**: for every column `n` and every finite place `w` of `F_mod`, a
model vertical line of copies of `K_w` (shell #16 data). -/
abbrev ModelColumns : Type := ℤ → ∀ w : FinitePlace ↥(fieldOfModuli D.F D.E), LogColumn (Kfin D w)

/-- The tautological model columns (tautological log-links, identity Kummer isomorphisms). -/
noncomputable def ModelColumns.taut : ModelColumns D := fun _ w => LogColumn.taut (Kfin D w)

end LogLink

end Iut
