# WP-YDD: the flagged compatibility `ThetaYddCompat` / `ThetaYddCompatV` (work log)

Status: in progress (initial commit; the analysis below is being filled in).

## What the statement says (from the Lean definitions)

`CoordChange.ThetaYddCompat h2 h12 hs hO hgp hC hV P` (`Iut/EtaleTheta/ThetaClassPull.lean`) is, by
definition, `∀ γ ∈ P, ι γ ∈ piYddotX …`, i.e. `P ≤ ι⁻¹(Π^tp_Ÿ)` (`thetaYddCompat_iff_le`,
`EtaleTheta/ThetaClassPullEval.lean`), where

* `ι = iota hgp hC O hV : Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}` (cover map of `X̲ → X` in the Galois
  presentation, then the transport along `omegaEquiv hC` and the Tate variable change);
* `piYddotX = TateObject.piY (tateDataX) ⊓ range(Π^tp_{L 0} → Π^tp_X')` (MR14's Tate data of
  `E_q ∖ {O}`, level `L 0` of the chosen theta system).

`ThetaYddCompatV hv` is this at `P = piYddTemp hv = Ker(χ_v) ⊓ Ker(ε_v)` of the genuine `Π_v`.
No theta class occurs in it: it is a statement about two constructions of subgroups.
