Independent review of lana-agents/iut PR #46 at b2a6da6c6800046f4e7b1e7dc4af5d89611a10d1

## Checks
- Diff vs main (`origin/main...pr`): only `references/` (README + 16 PDFs + 16 .txt, plus the pre-existing-style iut4 files). **No Lean/other files changed**, so no sorry/axiom concerns. Largest file 1.3 MB (<< 100 MB).
- CI on the PR head: `build` pass, `import-order` pass, `changes` pass (cache jobs skipped).
- Titles/dates: every title and date in the README matches Mochizuki's RIMS page (IUT I 2020-05-18, II 2020-12-23, III 2020-05-18, IV 2020-04-22, EtTh 2008-12-12, AbsTop I/II/III 2012-03/2013-10/2015-11, Frd I/II 2008-06, AbsCusp 2007-06, CanLift/LocAn/GalSect/AbsAnab dates from the page). First page of each .txt shows the right title/author/date.
- Extracts readable: `iut3.txt` has "Theorem 3.11. (Multiradial Algorithms via LGP-Monoids/Frobenioids)" (l.8925); `etth.txt` has "Corollary 2.18. (Group-theoretic Construction of Mono-theta Environments)" (l.3131). Accents/ligatures are slightly mangled (`´etale`, `TEICHMU¨LLER`) but searchable; the README is honest about PyMuPDF vs pdftotext.
- README abbreviations match ROADMAP usage ([EtTh], [AbsTopI-III], [FrdI/II], [SemiAnbd], [CanLift], [LocAn], [GalSect], [AbsAnab], [TopSurr], [IUT x]).

## Issue
ROADMAP cites **[CombGC]** repeatedly (§4.7, MR13; lines 266-271, 508-510, 935: Prop 1.2, 1.5, Thm 1.6), and the RIMS page lists it ("Topics Surrounding the Combinatorial Anabelian Geometry of Hyperbolic Curves I: Inertia Groups and Profinite Dehn Twists", 2012-08-30, `Combinatorial Anabelian Topics I.pdf`). It is not in the PR, yet the README says "Missing: none" and the description says "Nothing is missing". ([GenEll], [NodNon], [QuCnf], [Lang], André are not on the RIMS list, so it is fine to say they are absent.)

## Required changes
1. Either add `combgc.pdf`/`combgc.txt` (abbrev. [CombGC], 2012-08-30, source "Combinatorial Anabelian Topics I.pdf") with a README row, or replace "Missing: none" in the README and PR description with a statement that [CombGC] (and [GenEll], [NodNon], [QuCnf], [Lang], André) are not included.

Everything else is fine; this is a small fix.

## Summary for the manager (PR description)
Adds 16 Mochizuki papers (PDF + PyMuPDF text extract each) to `references/` with `references/README.md` giving title, date, source file and ROADMAP abbreviation. Titles/dates verified against the RIMS page; IUT III Thm 3.11 and [EtTh] Cor 2.18 are findable in the extracts. No Lean code changed; CI green. Not included: [CombGC] (unless added) and [GenEll], [NodNon], [QuCnf], [Lang], André.

VERDICT: CHANGES NEEDED
