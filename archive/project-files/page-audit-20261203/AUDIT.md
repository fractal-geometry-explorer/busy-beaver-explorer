# Machine-page audit, 3 December 2026

Merged: #748 (headline cards), #749 (summaries, cross-references, README heads), #750 (six hand-written pages; DeepMind's own description of each outside reduction on 220 machine pages; 13 new stack reductions from cryptids PR 58 recorded, not compiled here).

## Stale or missing, by kind (fixed in the three commits)
1. **Headline cards behind the ledger: 226 explainers.** Cards are hand-written in status.json; later PRs (region-memo accelerator, rleaccel_auto best mode #744/#745, Lean RSim bounds #743) added deeper claims without touching cards. Fix (PR 1): `build_pages.refresh_cards` replaces an overtaken card at build time, so cards can't drift again.
2. **Index summaries quoting old bounds: 124 status.json** (+8 explainer ledes). Fix (PR 2): stale "Accelerated run: ..." sentence replaced, or "Deepest run so far: ..." added.
3. **Cross-references:** 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD--- and 1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC--- called 1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB--- "still open" (it halts, Coq). Fixed (PR 2).
4. **README heads saying "open" for decided machines:** 1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF, 1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_---0LB, 1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RD---. Fixed (PR 2).
5. **Six hand-written machine pages lacked standing line and outside-proofs box** (incl. DeepMind stack reductions PR 55/58 and the cryptids acceleration file). Fix (PR 3): build_pages builds the five bb6-*/status.json proof-status pages through page_spec (+ test); box added by hand to 4 hand-written explainers and pages/proof-status.html.

## Checked and found current
- Every generated page matches its status.json (test_holdouts passes).
- Every decided machine has decision set, except below. 1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD (PR 726) is current.
- No page disagrees with an upstream verdict.

## Left open (not fixed here)
- 1RB0LE_1RC1RE_0RD1RC_1LA0LB_1LF0RB_---1LD: proved non-halting in busycoq's BB6 branch (33209bc), off the 515 list, but that proof was never compiled here, so the page still says "Proved elsewhere" and the ledger open. Needs a Coq compile.
- 216 hand-written READMEs quote older no-halt bounds than their ledgers. READMEs are lab notes, not pages; left as is.
- Six bb6-* status.json files are dated 5 to 16 November; their content was not re-researched.

## Follow-ups
- Compile the 13 stack reductions added to cryptids PR 58 after 84769e6 (head fdfcc90), and the busycoq proof of 1RB0LE_1RC1RE_0RD1RC_1LA0LB_1LF0RB_---1LD.
- Re-run `python3 holdouts/dm_docs.py CRYPTIDS_CHECKOUT HEAD ...` when cryptids changes.
