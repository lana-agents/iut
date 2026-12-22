Independent review of lana-agents/iut PR #50 at 34c77fd02c2694575af60849e1f4a401c82e0e52

Scope: `git diff origin/main...34c77fd` touches 8 files: 5 new Lean modules
`Iut/Multiradial/LogShell/{Packet,PadicLinear,KummerAction,TensorFrame,TensorPacket}.lean`
(about 1450 lines), `Iut.lean` (5 imports), `Plans/MR30Phase1.md` (WP-A3 status) and
`scripts/shell_lint_allowlist.txt`.

## 1. Shells and trust escapes: none found
- The 5 new files contain no `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`
  or `set_option`.
- No new structure carries a theorem as a Prop field. The one new structure, `LinAutFamily`
  (TensorFrame.lean), has the fields `act`, `act_refl`, `act_trans`. The last two are the
  functoriality laws of an action: they define the notion, like the axioms of `MulAction`. Its only
  instance, `factorFamily D p`, proves them from `kvAct_refl` and `kvAct_trans`. The same holds for
  `AutAction.act_refl/act_trans` (Frame.lean, already on main from WP-A1). So the 4 allowlist entries
  tagged `def` are correct. The same is true of `OneParam.continuous/map_add`: a one-parameter
  subgroup is by definition a continuous homomorphism.
- Theorem arguments: the generic `Packet.modelEquiv`, `exists_mk_eq_mk_act` and similar results take
  `OrbitEquivRecon`, `HasONSBasis`, `IsONSComplete` and "inner automorphisms act trivially" (`hA`) as
  arguments. All of these are discharged at the concrete instance: `TensorPacket.modelEquiv` uses
  `orbitEquivRecon_of_profinite`, `hasONSBasis_of_profinite`, `Theater.isONSComplete_of_compact` and
  `factorAct_inner`, and `packetVol_eq` uses `orbitEquivRecon_of_profinite`. No named debts.
- `scripts/shell_lint.sh --debts` passes (rc 0).

## 2. Are the statements the right ones? Yes, with one honesty issue (required change 1)
- `PadicLinear.lean`: an additive automorphism of `k` that preserves a bounded open subgroup is
  continuous, and therefore `ℚ_p`-linear. The proof is real (it uses `p^n L`, and that `ℚ` is dense
  in `ℚ_p`).
- `KummerAction.lean`: `Aut(G)` acts on `k` by transport through `monoLogEquiv` (Kummer, local class
  field theory, log). The action preserves `𝓘_k`, using `map_monoLogShell` from WP-A1, so it is
  `ℚ_p`-linear. This is faithful to [AbsTopIII] 5.8 and IUT III 1.2.
- `TensorFrame.lean` / `TensorPacket.lean`: the packet is the contracted product of frames with
  `⊗_{ℚ_p,t} ⊕_{v|p} K_v` over `∏ Aut(G_v)`. This is the same construction as WP-A1's `Shell`.
  `modelEquiv` (bijectivity) is genuine: it uses reconstruction, rigidity (`conj_of_isoFunctor_iso`)
  and the triviality of inner automorphisms.
- `packetVol_eq` is the substantive result, and it is not true by definition. Changing the frames
  changes the reading by `⊗_t A(σ_t)`. That map is `ℚ_p`-linear and preserves `⊗_t 𝓘`, a set of
  positive finite Haar measure, so its modulus is 1 (`componentVol_image_of_preserves`, which
  identifies the Haar scalar factor). This is the invariance of Prop 3.9 (i) under all of
  `Aut(G_v)`. `packetVol_map` (naturality, with summands relabelled by `π`) is also genuine.
- `Ind2At P` (independent copies of `Ism` at `V^non` and of `ℤ/2` at `V^arc`, one per component
  `P_{j,t}`) matches the (Ind2) of Thm 3.11 (i).
- **Honesty issue (by construction).** In `Packet.lean`, `IsmFull.map` is *defined* as conjugation
  by the transport of log-shells (`ismOnMap` = `permCongrSubgroup (Shell.mapEquivOfClass c)`) at
  `V^non`, and as `MulEquiv.refl` at `V^arc`. So at `V^non`, `stripShells_map_smul` and hence
  `capsuleShells_map_smul` hold by construction: the proof is `coe_ismOnMap_apply` plus
  `Shell.map_symm_map`. The real input at `V^non` is WP-A1's `IsmOn.permCongr_mem`, which says the
  conjugate stays in `Ism`. At `V^arc` the input is WP-A2's `arcLogShellFunctor_map_smul`. Three
  places present this as a result without saying so:
  - the module docstring ("Main results ... So the (Ind2)-indeterminacy is natural in the input");
  - the docstring of `capsuleShells_map_smul` ("This is the naturality of the
    (Ind2)-indeterminacy in the input");
  - the plan bullet "(Ind2). ... the transport of log-shells is equivariant
    (`capsuleShells_map_smul`)".

  The task's no-shell criteria require such statements to be labelled.
- Minor wording (non-blocking): TensorPacket.lean "Not done here" says "The (Ind2) action on the
  factors of the packets is `capsuleShells_map_smul`". Its factors are the log-shells in
  `k∼ = ℚ ⊗ O^{×μ}`, not the `K_v`-factors of `TensorPacket`. "On the log-shells of the capsules"
  would be more accurate.
- The Packet.lean remark that the fixed `Ind2 D` of `Main.lean` "cannot" act naturally is an
  informal argument and is not formalised. The first reason repeats WP-A1's NonArch.lean docstring,
  which was approved. This is acceptable as a design note. Optionally say "(informal; not
  formalised)".

## 3. Build: CI is green on the exact head
- Lean Action CI run 51118985349 at head 34c77fd succeeded. It ran `lake build --wfail`
  (12587 jobs) and built all 5 new modules: PadicLinear 8s, KummerAction 36s, TensorFrame 45s,
  Packet 48s, TensorPacket 18s. Check runs on the head: build success, import-order success,
  changes success. The lake-cache-* runs were skipped, which is normal for PRs.
- I did not build locally because CI is authoritative for this head.
- `scripts/check_root_imports.sh` could not run in my sandbox: cloning the elliptic-curves dependency
  returned 403. Instead I compared the sorted `git ls-files 'Iut/*.lean'` with the imports of
  `Iut.lean`. They match exactly, and the header is standard. The CI import-order check also passed.
- Not re-run by me: shell_lint `--ratchet` (it needs the built tree). The last commit message says
  it passes locally.

## 4. PR description and plan
- The PR body is stale: it describes only the first commit, says "Work in progress", and lists
  packets and volume as "Planned next". The final status is in the last commit message (34c77fd).
  That message and the plan status are accurate. The open items are recorded honestly in both the
  plan and the TensorPacket.lean docstring:
  - the `Ism` action on the packets, which needs `monoShell' ≅ monoLogShell` (left open by WP-A1);
  - archimedean packets;
  - `processionVol`.

  The note that WP-RAW must adapt `RawOutput` to `Ind2At P` is also recorded. The PR body should be
  replaced by the summary below.
- `audit_trust.sh` fails on the word "constant" in 8 files on main, as the commit message says.
  The PR does not touch those files, so this is a pre-existing issue on main.

## 5. Conventions, duplication, conflict with PR #49
- No duplicates of existing declarations found: I grepped for `isoAt`, `permCongrSubgroup`,
  `map_ratCast_mul` and `unitsQEquiv_mem_monoLogShell_iff`. The generic-first style follows the WP-A1
  lessons (proofs at generic `G`/`k`, then instantiated).
- PR #49 makes the same allowlist fix: `numberField` is replaced by `charZero` + `BelyiData.finDim`,
  and it adds `AutAction.*` and `OneParam.*` at the end of the file. Whichever PR merges second will
  conflict at the `GeomModel.numberField` hunk. The `AutAction`/`OneParam` lines sit in different
  places in the two PRs, so they can merge cleanly as duplicates. When resolving, keep one copy of
  each line, and keep `LinAutFamily.act_refl/act_trans`, which only this PR adds.

## Summary for the manager (usable as the final PR description)

> Work package WP-A3 of `Plans/MR30Phase1.md`: tensor packets of the capsules of a procession,
> their log-volumes, and the (Ind2)-groups attached to the input. Done at `V^non`, with no
> hypotheses and no debts.
>
> - `Packet.lean`: `capsuleShells D : Input D ⥤ Type`, `P ↦ ∏_{j,t,v} 𝓘(P_{j,t,v})`. The places
>   `V^non` come from WP-A1 and `V^arc` from WP-A2; label permutations are included. The
>   input-dependent (Ind2)-group `Ind2At P` has independent copies of `Ism(P_{j,t,v})` and of `ℤ/2`,
>   one for every component. Its transport `Ind2At.map` is conjugation by the transport of log-shells,
>   so the equivariance `capsuleShells_map_smul` holds by construction at `V^non`. Its content is
>   that the conjugate stays in `Ism` (WP-A1, `IsmOn.permCongr_mem`) and, at `V^arc`, WP-A2's
>   `arcLogShellFunctor_map_smul`.
> - `PadicLinear.lean`: an additive automorphism of a `p`-adic field preserving a bounded open
>   subgroup is continuous, hence `ℚ_p`-linear.
> - `KummerAction.lean`: the action of `Aut(G)` on `k` through the Kummer identification
>   `𝒪^×(G) ⊗ ℚ ≅ k`. It is functorial, preserves `𝓘_k`, and is therefore `ℚ_p`-linear. In general
>   it is not induced by `Aut(k)`.
> - `TensorFrame.lean`, `TensorPacket.lean`: the tensor packet
>   `⊗_{ℚ_p, t ≤ j} ⊕_{v ∣ p} 𝓘^ℚ(P_{j,t,v})`, read on `P` through the identifications
>   `P_{j,t,v} ≌ B(G_v)⁰` (a contracted product), and `tensorPacketFunctor D : Input D ⥤ Type`.
>   `TensorPacket.modelEquiv` proves that reading through any identifications is a bijection with the
>   model packet (reconstruction, rigidity, and inner automorphisms act trivially).
> - Volumes: `packetVol` is the concrete `componentVol` of a summand `⊗_t K_{c t}`.
>   `packetVol_eq`: it does not depend on the identifications (the invariance of IUT III
>   Prop 3.9 (i) under all of `Aut(G_v)`; modulus 1 because the change of frames preserves
>   `⊗_t 𝓘`). `packetVol_map`: it is natural in isomorphisms of processions.
> - Allowlist: `AutAction.act_refl/act_trans` and `LinAutFamily.act_refl/act_trans` are the
>   functoriality laws of an action, and `OneParam.continuous/map_add` are the defining conditions of
>   a one-parameter subgroup, all tagged `def`. The stale `GeomModel.numberField` entry is replaced by
>   `GeomModel.charZero` and `BelyiData.finDim`. This is the same fix as PR #49; whichever merges
>   second must dedupe.
>
> **Not done:**
> - the action of `Ism(P_{j,t,v})` on the packets (it needs the comparison
>   `monoShell' ≅ monoLogShell`, left open by WP-A1);
> - archimedean packets;
> - the weighted sum over the summands, `processionVol`.
>
> The fixed group `Ind2 D` of `Main.lean` cannot act naturally on the genuine packets (informal
> argument in the docstring of `Packet.lean`). WP-RAW must adapt `RawOutput` to `Ind2At P`.

## Required changes
1. Disclose "by construction" in `Iut/Multiradial/LogShell/Packet.lean` and in the WP-A3 status in
   `Plans/MR30Phase1.md`. At `V^non`, `stripShells_map_smul` / `capsuleShells_map_smul` hold by
   construction, because `IsmFull.map` / `ismOnMap` is defined as conjugation by the transport of
   log-shells. The real inputs are `IsmOn.permCongr_mem` (WP-A1) and, at `V^arc`,
   `arcLogShellFunctor_map_smul` (WP-A2). Say this in three places:
   - the module docstring's "Main results";
   - the docstring of `capsuleShells_map_smul`, and of `stripShells_map_smul`;
   - the "(Ind2)" bullet of the plan status.
2. (Small) In the "Not done here" section of `TensorPacket.lean`, replace "The (Ind2) action on the
   factors of the packets is `capsuleShells_map_smul`" with wording that says it acts on the
   log-shells of the capsules in `k∼`, not on the `K_v`-factors of `TensorPacket`.
3. Replace the stale PR body ("Work in progress", "Planned next") with the summary above, or tell the
   manager to use it as the final description.

VERDICT: CHANGES NEEDED
