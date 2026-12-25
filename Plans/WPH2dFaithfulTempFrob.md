# WP-H2d: a faithful tempered Frobenioid at `v ∈ V^bad` (design and status)

*Branch `wp-h2d-faithful-tempfrob`, 2026-12-24. Follows PR #67 (P-Cor53iv).*

## Why

PR #67 proved that the model `tempFrobV = radDataL …` cannot satisfy IUT I, Cor 5.3 (iv). Its rational
functions are the `K_v`-rational log-meromorphic functions on `𝔾_m^an`, and `Π_v` acts on them and on
`ℤ ⊕ Cusps` only through the abelian group `Deck ⋊ Gal`. In that image the deck element `s_v` is central, so
translation by `s_v` is an automorphism over the identity of `D_v` that moves divisors
(`not_autRigid_tempFrobV_of_center`). Any model in which `Π_v` acts through `GalDeck t` has the same defect.

## Design

1. **Generic data** (`Iut/Frobenioid/Tempered/FieldFrob.lean`). A topological group `G` acting on a field `M`,
   a `G`-stable subgroup `U ≤ Mˣ` (the admissible functions), a `G`-set `P` of primes, and `G`-equivariant
   orders `ord p : Mˣ → ℚ`. From these, `fieldData : TemperedFrobenioidData G`:
   - `B(G/H)` = the `H`-fixed elements of `U`;
   - `Φ` = `PrimeDiv.divMonoid G P ℚ`;
   - `div(u)(gH, p) = ord_{g⁻¹p}(u)`.

   This is [EtTh] Def 3.3 (iii), `B₀(Y) = lim Mero(Z_∞)^{Gal}`, with the limit over all coverings replaced
   by the fixed elements of one `G`-field.
2. **The genuine field at `v ∈ V^bad`.** Let `Ω ⊇ k(E)` be the algebraically closed field of the Galois
   presentation of `Π_v`, `H = Aut(Ω/F_X)` and `S` the inertia at the places centred on `X̲_v`. Then
   `M_v = Ω^{⟨⟨S⟩⟩}` is the maximal extension of the function field unramified over `X̲_v`. It is the union of
   the function fields of all finite étale coverings of `X̲_v` over their fields of constants: the
   extensions of the constants, the Kummer (radical) coverings ramified at the cusps, and the finite Tate coverings
   `Y_N`, `Ÿ_N`. `Π_v` acts on `M_v` through
   `Π_v ≃ TempPi → π₁^et` (tfg `temperedToEtale`) and `π₁^et ≅ H/⟨⟨S⟩⟩` (pi1 `GaloisData.equivPi1`).
   - **Faithful** iff `temperedToEtale` is injective. This is [SemiAnbd] §6 (l.3436–3442: "we have natural
     injections `Π^temp_{X_K} ↪ Π_{X_K}`", by the residual finiteness of free groups, Cor 1.7). It is
     taken as a new named §3.1 input.
3. **Primes.** The cusp places of `M_v`: valuation subrings `V ⊆ M_v` with `K_v ⊆ V`, `x ∉ V`.
   `ord_V(f) = −m/n`, where `v_V(f)^n = v_V(x)^m` (it exists because `f` is algebraic over `k(x)`).
   Admissible functions: the log-meromorphic `f`, i.e. units at every place centred on the open curve.
4. **AutRigid by Kummer theory** (IUT I Cor 5.3 (iv) proof, l.8872–8877). A generic theorem: for
   `fieldData`, an automorphism over the identity that fixes the divisor monoid also fixes the rational
   functions. The argument:
   - `θ(y)/y` lies in the constants;
   - the Kummer classes of `θ(f)` and `f` agree, because `θ` is trivial on `μ_N`;
   - so `θ(f)/f` is an `N`-th power of an element of the constants of the same level, for every `N`, hence `1`.

   The cyclotomic rigidity "`θ` is trivial on `μ_N`" comes from the geometric Kummer coverings: `ζ = τy/y`,
   with `τ` acting trivially on the constants. So `AutRigid` reduces to the divisor part (`FixesDiv`).
   (IUT I does the steps in the other order: rational functions first, by [EtTh] Thm 5.6, then divisors.)

## Deviations from the genuine `F_v` (to be stated in the docstrings)

- No special-fibre components among the primes, only the cusps: the log-divisors of [EtTh] Def 3.3 (iii)
  would need the stable models of all coverings.
- Only algebraic functions: the analytic functions of the infinite coverings, such as the theta function on
  `Y`, are not included.
