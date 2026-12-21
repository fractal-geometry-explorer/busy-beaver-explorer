# Wiki family: results (3 to 4 December 2026)

Nothing decisive: no halt and no proof. What is new: every machine of the two Wiki clusters is shown (by
simulation) to be a run of one list program from one of six starts. Those six orbits are pairwise different, so the
clusters are not equivalences. One cluster member, 1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE, is the slow twin of a
machine that halts. It survives that halt and then restarts on a new list orbit. Four long-run jobs push the list
orbits further, and one more pushes 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB's trip simulator further.

## The rule T: what the Wiki says and what is in use

* Wiki: `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` and `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD` are both
  "chaotic 1dCA in bell" (mxdys), and "started in any state it shows the same behaviour". Five TNF holdouts redirect to
  each. Both redirect targets are themselves holdouts of the 608 list.
* The repo already has a much finer rule for the first table, in Lean (`holdouts/1RB0RE_0RC---.../lean/End.lean`): every
  right turn is a list state `T`/`T2`/`EO` of the program `astep`, which acts by running XORs (Pascal's triangle mod 2).
  `astep` fails only in two named cases, and the machine halts only after such a failure (`not_halts_of_arun`). The
  second table, `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` (twin table, called M below), simulates the Pascal table
  step for step until a "break" (`Twin.lean`, `sim_step`, proved for the tables and not only for one start).
  `1RB---_0RC1RD...` is M started in C, in a mirror.
* DeepMind's `M_*.lean` files for these machines prove `HasStackReduction`: closed tape languages (4-mode pair-stacks),
  with no transition rule. The list program is the rule used here.

## Simulator and validation

`holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/startlist.cpp` is the bit-parallel `bitlist.cpp` of the Pascal
machine, with the start state as a parameter (`START=A|C|D|E|<letters>:<p>|@file`). Its modes:
* `verify`: compares it with the byte version state for state (20,000 list steps from each start: equal).
* `tmcheck`/`tmfind`: run the plain table from blank tape. `tmfind` finds the first right turn of EO shape and then
  checks that the configuration of every following list state occurs in the run, in order.
* `hashes`: tests whether two orbits merge.
* `lr`: a longrun job. `ckload` is its `--verify`.

| table, start | holdout | list start | checked in the plain run (10^9 steps) |
|---|---|---|---:|
| Pascal A | 1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF | EO ba, p=1 | 44,873 list states |
| Pascal C (mirror) | 1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA--- | EO baba, p=1 | 44,920 |
| Pascal D (mirror) | 1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB | EO babaaa, p=0 | 42,477 |
| Pascal E | 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF | EO babaaa, p=1 | 45,969 |
| Pascal F | 1RB1RA_1RC0RF_0RD---_1LE1LF_1LF1LE_1RA0LD (halts at 17,825,053) | EO ba, p=0 | list fails after 5,127 states, "even bounce blocked by far part", step 17,619,323 |
| M A | 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF | = Pascal A | 33,878 |
| M B | 1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD | = Pascal C orbit | 33,839 |
| M C (mirror) | 1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD (redirect target) | EO baba, p=0, its own | 37,666 |
| M E | 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA | = Pascal E orbit | 32,425 |
| M F | 1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE | = Pascal F until it fails, then a new start (3,979 letters, p=0, step 26,845,278) | 5,127 + 28,672 |

The Pascal F row also validates failure detection: the list failure comes about 2·10^5 steps before the known halt.

**Not an equivalence.** I hashed every list state of the first 3·10^5 list steps from the six distinct starts. No two
orbits share a state. The "redirect"/"E1 sibling" relation is "same table, other start state": one list program,
different orbits. A single argument covers a whole cluster only if it is an `astep`-closed invariant that contains all
six starts. For the M-table machines, only start A has the Lean step "the list hypothesis rules out breaks"
(`NoBreak.lean`); for B, E, F, C the port of `watch/` plus a start lemma would be needed.

## Per machine

| machine | T | depth now (previous) | verdict / lead |
|---|---|---|---|
| 1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA--- | Pascal list program, start C (Lean reduction existed) | 10^6 list steps (unchanged); job registered for 10^8 | open; orbit validated against the run, 10^9 steps |
| 1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB | same, start D | **6,570,181 list steps** (was 10^6), no failure, zone 3.7·10^6 letters; job seeded | open; one more E-in-crossing window at list step 1,310,253 (9-letter near part, the `window_W3` case) |
| 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF | same, start E | 10^6 (unchanged); job registered | open |
| 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF | M A = Pascal A orbit (Lean: Twin + NoBreak) | target's 2.35·10^8 list steps | open, same question as 75625 (already known) |
| 1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD | M B follows the Pascal C orbit (observed, 10^9 steps) | via the C job | open; NEW: tied to 1RB1RC_1RC1RB's orbit (up to breaks) |
| 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA | M E follows the Pascal E orbit (observed, 10^9 steps) | via the E job | open; NEW: tied to 1RB0LE_1RC1RB's orbit (up to breaks) |
| 1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE | M F: slow twin of a halter; after the twin's halt (a break) it restarts on a new list orbit | **5,351,133 list steps** from the restart, no failure (was: no rule known); job seeded | open; NEW: first rule for this machine (observed) |
| 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB | round trip = cell CA c'[p]=1^c[p]^c[p+3] (Lean, existing) | 5.2·10^13 steps (unchanged); resumable `trips_lr.c` validated; job for 4·10^7 trips (~8·10^14 steps) | open; probabilistic non-halter (existing analysis) |

For start D, the frozen-word statistics stay as in the A run: 458,003 crossing turns with blank end, 6 without a witness,
all inside E-in-crossing windows. M F's restart orbit: E reads the last 1 at list steps 0, 4,007, 4,012 (during a
crossing, the only no-witness turn), 10,900, ..., 4,466,525, about 1.75 times apart, and every epoch after 4,012 is
"safe" in the sense of the A README.

## Long-run jobs (registered, not run)

* `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA----pascal-list-1e8` (from scratch)
* `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB-pascal-list-1e8` (seeded at 6,570,181)
* `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF-pascal-list-1e8` (from scratch)
* `1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE-pascal-list-1e8` (seeded at 5,351,133; needs `restart_eo.txt`, included in src)
* `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB-trips-4e7`

Each needs about 1 to 5 core-days. The list cost grows about like the square of the list steps; the A run took 4 days
on 3 cores for 2.35·10^8.

## Lean

None added. check.sh files are untouched.

## Open questions

1. Port `watch/` and `NoBreak.lean` to twin starts B, E and C, and add `Start` lemmas, so that the M-table machines
   reduce in Lean to their Pascal orbits.
2. Make M F's restart exact: what the break does to the tape, written as a list-state map (the restart state is in
   `c/restart_eo.txt`).
3. Look for an `astep` invariant that contains all six starts; that is the only way one proof covers the clusters.

## Files

* `holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/startlist.cpp` (new)
* `holdouts/1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE/c/restart_eo.txt` (new)
* `holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/c/trips_lr.c` (new)
* README.md and status.json of all 8 machines (a new section marked `<!-- wiki-family 2026-12-03 -->`, new claims, all
  trusted). The verdict changed only for 1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE.
* `runs/`: tmfind output, and the EVENTS/PROGRESS of the D and twin-F runs. `docs_update.py`: the script that wrote the
  README/status sections.
