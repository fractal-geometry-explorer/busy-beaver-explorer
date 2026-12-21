# DeepMind's busycoq PRs vs their Lean ports (checked 17 Nov 2026)

Sources: `git fetch` of ccz181078/busycoq (all refs/pull/*/head, BB6 branch) and google-deepmind/cryptids main (3647718). GitHub API and PR web pages are blocked by our proxy, so PR descriptions/comments were not re-read; merge status is by git ancestry (PR head contained in BB6). BB6 branch head is still 33209bc (3 Nov), so nothing has been merged since 3 Nov. Last known open/closed state is from notes/busycoq-pr-comments-raw.md (14 Nov: 43-68 open).

Alex Havrilla commits with an @google.com address: he is the DeepMind submitter.

## The 11 machines our repo marked decided (PR #287)

| Machine | busycoq PR | PR author | Merged? | cryptids Lean module added in |
|---|---|---|---|---|
| 1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_---0LD | 44 | Alk (alkrssve), not DeepMind | no (open) | #28, 11 Nov, Tom Zahavy (different method: trigram-halfspace certificate; Alk's is hand-derived 3-form record rules; no credit to PR 44 in the file) |
| 1RB0LC_1LC0RE_1RF1LD_1LA0LB_1RD1RA_1LB--- | 47 | Alex Havrilla | no | #23, 6 Nov |
| 1RB1RC_1LC0LF_1RF0LD_0RE1LB_1RC---_1LD0RA | 47 | Alex Havrilla | no | #23 |
| 1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0RE--- | 48 | Alex Havrilla | no | #23 |
| 1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LA--- | 49 | Alex Havrilla | no | #23 |
| 1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RD--- | 49 | Alex Havrilla | no | #23 |
| 1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_---1RA | 50 | Alex Havrilla | no | #23 |
| 1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF | 50 | Alex Havrilla | no | #23 |
| 1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LB--- (A6) | 51 | Alex Havrilla | no | #21, 31 Oct, Meganeuridae/Aster/Firsching (reflective RLE engine, its own proof) |
| 1RB0LC_1LC0RB_0LE0LD_1LC---_0RA1LF_1LA1LF | 52 | Alex Havrilla | no | #23 |
| 1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_---1RA | 53 | Alex Havrilla | no | #23 |

Direction: Havrilla's Rocq PRs (3 Nov) say they are AI-assisted translations from Lean 4 (per 14 Nov notes), and the Lean appeared publicly in cryptids #23 (6 Nov). So for PRs 47-53 the Lean is DeepMind's original and the busycoq PRs are the translations, not the reverse.

Our copies in busycoq-prs/{44,47..53} are byte-identical to the current PR heads.

## Other open Havrilla PRs on our 608 (not decided in cryptids)
54 (4 BEC collar machines), 56, 67 (2), 68. Of these, cryptids only has acceleration/halts-iff modules for 1RB0LD_0RC---_0LD0RF_1LE1LD_0LA0RD_0RB1RA, 1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE, 1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC; no IsHalt/IsNotHalt.

## Wiki "PRs #19 onward" (15 Oct, Gemini 3.1 Pro)
PRs 19-23, all by Alex Havrilla, all merged into BB6: 19 = 7 halting, 20 = 5, 21 = 7, 22 = 4, 23 = 4 nonhalting (27 machines). None of the 27 is on our 608 list (checked as written and mirrored). PRs 24-29 are Dennis Koshta's.

PRs 69-77 (14-16 Nov, commits authored "Claude") are this project's own submissions (see busycoq-submit/); all unmerged.
