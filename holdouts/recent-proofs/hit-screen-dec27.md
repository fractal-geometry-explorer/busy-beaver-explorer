# Looking for other machines where the proof of cryptids PR 123 could work (27 December 2026)

This follows the study of cryptids PR 123 (`cryptids-pr123-dec27.md`). That study picked candidates by family label. Here every
machine was measured instead. **No machine is decided by this note.** All results are measurements on finite runs.

## What to look for

In `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` the tape left of the head is a counter. Most trips of the head through it are
ordinary: they are safe whatever stands on the right. Rare trips, the *hits*, need particular cells there. The proof rests on two facts:

1. hits are dangerous and ordinary trips are not, and
2. hits come at times that can be boxed in, so that the needed cells `111` are always there.

## The screen

`tools/hit-screen/hits.cpp` cuts the tape at a fixed cell and follows every trip into one side of it. For each state in which
the head enters, the commonest exit state is called ordinary and every other exit a hit. It then puts the words before hits and
before ordinary trips in front of right sides taken from ordinary trips, whole or cut off after 0 to 23 cells, runs 20,000 steps, and
counts how often the machine halts. A machine is flagged if hits halt in at least 5% and ordinary trips in at most 0.2% of
these tests, with at least 4 hits.

Runs of 10^7 steps, both directions, 445 undecided machines:

| result | machines |
|---|---|
| too wide for the simulator (over 6,000 cells) in at least one direction | 129 |
| some hit seen | 236 |
| some hit word that can halt | 151 |
| flagged (`flagged.txt`) | 64, one of them the control |

**Controls.** The first decided machine is flagged clearly: hit words halt in 480 of 500 tests, ordinary words in 0 of 2,400. The
second, `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`, is missed. So a machine that is not flagged is not ruled out.

**Not screened** (missing from the input list): `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---`,
`1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB`, `1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA`,
`1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE`, `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`,
`1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD`.

## Are the hits regularly spaced?

`tools/hit-screen/gaps.cpp` prints the number of trips between hits. 366 cuts with dangerous hits (90 machines, a looser filter) were run to
10^8 steps. The control has gaps 1, 17, 1, 129, 513, 1. The ones that looked regular:

| machine | gaps | why it is not enough |
|---|---|---|
| `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---` | 7, 64, 127, 1024, 2047, 16384, 32767, then 262144, 524287, 4194304 up to 6·10^9 steps | These are not the hits that decide it. The halt depends on the "dirty stops" at the right end, at irregular rounds (see its README) |
| `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE` | 178, 181, ..., 220, rising by 3 | Breaks into bursts later: 6,555 hits in 50,644 trips at 5·10^9 steps, mostly 2 apart |
| `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF`, `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | partly arithmetic | No closed rule found |
| `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | partly arithmetic | Its halt asks whether an orbit meets a sparse set, which no window settles |
| `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE`, `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` | fall by a constant inside an epoch | The epochs follow a 3/2 map |

So fact 1 is common and fact 2 is rare. No open machine was found where the hits that *decide* it are both dangerous and
regularly spaced. The regular spacing is what made this proof possible, and it mostly does not carry over.

## What does carry over

1. **Induction on fuel.** Prove "the machine makes n more steps" for every n, instead of "the counter reaches its next overflow".
   About 40 lines, independent of the machine.
2. **Prove the bound for a whole class of words, not for the words of the run.** The proof covers every counter word below an explicit
   size limit, about 15/16 of full. The limit makes the class closed, because the part inside a frame is again a word of the class. Our
   own work on this machine had stalled on such a limit (a share of at most 0.86 in its README, tested and not proved): we asked for the
   exact lifetime of every word, where a window for a smaller class was enough.
3. **Split by the number of hits, and use time windows, not exact times.**

## Where to try next

- `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE`: flagged, all 28 round laws proved, left part of the tape frozen. A halt needs the end counter to
  hold one of about 3n - 4 special values out of 2^n when the port arrives. The question to ask is whether that value stays in a window that
  avoids them. The missing piece is a rule for its digits at that moment. If they behave like random digits, no window exists.
- `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`: not flagged, but the open condition in `ONE_LEMMA_AWAY.md` has the right form. The left counter must
  not be within 3 of overflowing at a rare event, and it was at most half full at all 256 events checked. Points 1 and 2 are the parts to
  try: a class of counter words with a size limit that is closed under one overflow.

## Running it

    cd holdouts/recent-proofs/tools/hit-screen
    g++ -O2 -o hits hits.cpp && g++ -O2 -o gaps gaps.cpp
    ./hits MACHINE 10000000 0 >> res.txt       # last argument 1 for the mirror image; then python3 rank.py res.txt
    ./gaps MACHINE 100000000 MIRROR CUT IN OUT # numbers as printed in flagged.txt
