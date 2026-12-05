# 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF

bbchallenge id 51101. One of the six-state holdouts whose halting from blank tape is open. Its pages are [`pages/holdouts/1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF/explainer.html`](../../pages/holdouts/1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF/explainer.html) and [`pages/holdouts/1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF/proof-status.html`](../../pages/holdouts/1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF/proof-status.html), built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LE |
| B | 1RC | 1LD |
| C | 1RD | 0LF |
| D | 0LA | 0RD |
| E | --- | 1LB |
| F | 0LD | 1LF |

Family: **One machine and its shadow, 3-cell binary counters (G12 family 3a)**.

## What it does

Lean proves that this machine is the core of a family of three holdouts: `1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF` is this machine with renamed states started in state B, and `1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF` makes the same run until one of them halts (`lean/Family.lean`, the same file in all three folders). It halts iff its run reaches F reading 0 or B reading 1 with `0 1 0` on the left (`lean/Halt.lean`).

The run is two counters racing on the two sides of a small engine (found 5 December 2026). Each count adds 1 to both. On the left is a binary counter L in 3-cell digits (`000`, `111`, most significant first); when it is all ones the head crosses it to the left edge, wipes it and restarts it with one more digit, so epochs double exactly. On the right, past a few long runs of 1s, is a counter Z written in base-4 words (`1011`, `1101`, `1010`, `1100` = 0 to 3) and single-cell bits, least significant digit next to the engine; Z is never reset, so each epoch it gains 2^m. When Z fills before L, its carry goes into the middle and shortens a run of 1s by six cells (1^22 → 1^16 → 1^10): a stretch boundary, where the steps per count change. This predicted the next boundary at step 182,816,702,357, which direct simulation confirms. What happens once a middle run is used up is not known.

## What is established

**Proved in Lean, kernel only:**

- **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (E0); the generated statement covers every configuration. (`step_none_iff`, `lean/Blank.lean`)
- **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. (`blank_runs_kernel`, `lean/Blank.lean`)
- **What a halt has to look like.** The machine halts from blank tape iff its run reaches F reading a 0, or B reading a 1, with the cells 0, 1, 0 to the left of the head (nearest first); the halt (E0) follows four steps later. Reason: E is entered only from A1, A only from D0, and D moving right always has the wrong cell on its left (C, entered only by B0 = 1RC, always has a 1 on its left), so the chain D0, A1, E0 must start with D moving left onto 0, 1, 0. Proved by an invariant and a check of every state and seven-cell neighbourhood. (`halts_iff`, `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF`/`lean/Halt.lean`)
- **M3 is T with its states renamed.** `1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF` is `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF` with the states renamed A→D, B→A, C→B, D→C (every transition, halts included), so its run from blank tape is the run of `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF` started in state B on blank tape: one 1 fewer at the left than T's own run after its first step. `m3_iff`. (`lean/Family.lean`)
- **T and M1 make the same run until a 0 sits within two cells left of A reading a 1.** The two machines differ only in the 1-transitions of A, B and E, which all write 1 and move left. The seven-state machine S = `1RB1LE_1RC---_1RD0LF_0LA0RD_---1LG_0LD1LF_---1LD` is the part they share (B split into B entered from A0 and E entered from A1). Every step S makes, both make on the same tape (`shadow`); in S, B entered from A0 always reads a 0, because A is entered only by D0 = 0LA (`star_good`); so S stops only where A has read a 1 and then meets a 0 one cell (S's E0) or two cells (S's G0) further left, and there exactly one of T and M1 halts and the other goes on with B0 = 1RC (`deviation`). Hence S halts iff T or M1 halts (`star_halts_iff`), and if neither halts they make the same run step for step (`same_run`). (`lean/Family.lean`, `lean/Link.lean`)

**Proved in Lean with `native_decide`:**

- **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. (`blank_runs_native`, `lean/Blank.lean`)
- **T and M1 agree for the first 10^7 steps.** S runs 10^7 steps from blank tape without stopping (and 10,000 checked by the kernel), so by `shadow` the two machines have the same tape and head at each of those steps. (`star_runs_native`, `same_first_steps`, `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF`/`lean/Link.lean`)

**Trusted computation (C/Python, not Lean):**

- **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 163 cells have been visited and 95 of them hold a 1. (`holdouts/triage.json`)
- **No halt in the first 10^11 steps.** `tools/c/tmrun.c` runs 100,000,000,000 steps without a halt; the head reached 199 cells on the left side and 175 on the right (record positions). (`tools/c/tmrun.c MACHINE 100000000000 records 1000000`)
- **No halt in the first 1.9·10^11 steps.** `tools/c/tmrun.c` runs 190,000,000,000 steps without a halt (14 minutes); the last epoch starts at step 181,730,486,093 with n = 91. (`tmrun T 190000000000 at F L 100000`, `py/epochs_1.9e11.txt`)
- **T and M1 agree for the first 10^11 steps.** The C simulator runs S for 10^11 steps without a stop; with the Lean simulation theorem this means the two machines make the same run through 10^11 steps (which is why their record outputs were identical). (`tmrun 1RB1LE_1RC---_1RD0LF_0LA0RD_---1LG_0LD1LF_---1LD 100000000000` (7.5 minutes))
- **The halting pattern never comes close in 2·10^9 steps.** Among the 1.3·10^8 times F reads a 0 in the first 2·10^9 steps, the left cells are 000, 001 or 111 except 15 times (110 three times, 011 twelve times, the last at step 3,650,798); B reads a 1 with 0,1 on its left 49 times, always followed by 1. The halting pattern 0,1,0 never occurs. (`1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF`/`c/near.c`)
- **Epochs: a binary counter at the left end whose period doubles.** The head reaches the left end only in state F, crossing a run 1^n (n = 3k+1 after the start) that is the left counter at all ones; D then erases it, leaving 1^3 0^(3k) 1^2, i.e. the counter reset with one more 3-cell digit. Between two such moments the counter counts through 2^k values. In each stretch of the run the steps per count are a constant: 851.5, 27345.5, 7377.5, 2385.5 and (from step 1.86·10^10) 154.375, exactly, epoch after epoch (e.g. epochs of 312,672,261, 625,344,501, 1,250,689,029, 2,501,378,037 and 5,002,756,119 steps); at the stretch boundaries the middle of the tape is rearranged. 29 epochs are listed, the last ending at step 98,851,039,064 with n = 88. (`tmrun T 100000000000 at F L`, `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF`/`py/epochs.py`, `py/epochs_1e11.txt`)

- **Two counters, one on each side, both add 1 per count.** Number the cells so that the head is at cell 0 at the start of an epoch (F over 1^n, n = 3k+1), and call an *event* each time the head arrives at cell n+5 from the right in state D (once per count; arrivals in F alternate with them). Between two events exactly two things change. (1) The left counter L: m = k−2 binary digits in cells 0 to 3m−1, written 000 and 111, most significant first; it is 0 at the first event, goes up by 1 per event, and the epoch ends 2^m events later, when L is all ones. (2) The right counter Z, beyond the runs of 1s in the middle: least significant digit nearest the engine, written with base-4 digits in 4-cell words (1011 = 0, 1101 = 1, 1010 = 2, 1100 = 3) and single-cell bits (a 0 cell is 1), sometimes with untouched cells between digits. It also goes up by exactly 1 per event. (`py/counters.py`, `c/seg.c`)
- **The right counter is never reset.** At the end of an epoch only L is wiped; Z's value at the first event of the next epoch is larger by exactly 2^m (e.g. 1,027, 1,035, 1,051, 1,083, 1,147, 1,275, 1,531 at the epochs n = 16 to 34; 268,773,554, 270,870,706, 275,065,010, ..., 400,894,130 at n = 70 to 88). That is why the tail at the right end changes once per epoch. Z's digits are found by a probe that uses the machine itself: set every digit found so far to its largest value, run one count, read which cells the carry changed. (`py/counters.py table`, `py/counters_1.9e11.txt`)
- **A stretch boundary is the right counter running out first.** Each epoch is a race: L needs 2^m events, Z has *room* events before its carry leaves the binary part. Every change of the steps per count happens in an epoch where Z's room is below 2^m; the carry then goes into the middle runs of 1s (1^22 → 1^16 → 1^10, six cells per carry; later the middle was rewritten). Prediction made from the run to 10^11: at the epoch starting at step 98,851,039,064 (n = 88) Z = 400,894,130 has room 135,976,782 ≥ 2^27, so L fills first; in the next epoch Z has room 1,759,054 < 2^28. Direct simulation confirms both: that epoch starts at step 181,730,486,093 (n = 91), and the count ending at its event 1,759,054 (first event = 0; step 182,816,702,357) is where Z's carry turns the middle run 1^10 into 1^6 and new Z digits; one event earlier the middle is unchanged. (`py/counters.py table`, `py/counters_1.9e11.txt`, `c/seg.c`)

**Heuristic:**

- **The tape: binary counters in 3-cell digits, unary registers in the middle.** At a typical moment the left part is a list of binary numbers written with digits 000 and 111, each section starting with a 111 and separated from the next by a single 0; the sections are incremented like the digits of one mixed-radix counter (the rightmost section, next to where the head works, changes every ~850 steps, the leftmost once per count of the epoch). To their right sit long runs of 1s separated by single 0s (e.g. 1^13, 1^18, 1^22), which change only at the stretch boundaries (1^22 became 1^16, then 1^10), and the right counter Z (above). So the run is two counters racing, with the middle runs of 1s as slow digits above Z; the tracker calls the class "shift-overflow counter". The rule for what happens when a middle run is used up (the middle was rewritten at step 1.7·10^10) has not been found.
- **Why a doubling-tower (residue) argument does not apply yet.** Inside a stretch the race is exact: if Z = z with capacity 2^c at an epoch with m digits, Z has z + 2^m(2^j − 1) at the j-th epoch after and runs out in the first epoch with z + 2^m(2^(j+1) − 1) ≥ 2^c, i.e. after about c − m epochs. So epochs per stretch are a difference of logarithms, not a tower, and step counts grow geometrically. The open part is the map between stretches (how the carry rewrites the middle, and the size of the new Z); an H2-style residue argument would need it in closed form. (`py/counters.py`) (`tmrun ... every`, snapshots)

**Open:**

- **Does it halt from blank tape?** Not known. Halting needs the pattern 0, 1, 0 left of a leftward D (proved). Inside a stretch the left part holds only 3-cell digits and single 0 separators, so the pattern can only come from a carry into the middle that moves material with isolated 1s to the left of the engine. Those carries are now predictable in time, but what they write is not known, so there is no argument either way.

## For later

Decode the map between stretches. At a stretch boundary Z's carry enters the middle runs of 1s; record, for every boundary up to 1.9·10^11 and the one at 1.828·10^11, the middle runs and Z (value and number of digits) just before and after, and find the rule (six cells per carry while a run lasts; what happens when it is used up, as at 1.7·10^10). With it, an accelerated simulator can jump whole stretches with `py/counters.py` (set L and Z to their values at the end of the race and simulate only the boundary), and the halting pattern 0 1 0 left of a leftward D (`lean/Halt.lean`) can be looked for at the boundaries only. The same two-counter picture fits 1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF (T started in B), whose stretches have other lengths.

## Reproduce

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF 100000000000 records 1000000
python3 holdouts/1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF/py/family.py check
./tmrun 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF 190000000000 at F L 100000 > fl.txt
gcc -O2 -o /tmp/seg holdouts/1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF/c/seg.c
SEG=/tmp/seg python3 holdouts/1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF/py/counters.py table fl.txt
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same run as [`1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF`](../1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF/README.md) (observed, not proved).** At every one of the first 10^7 steps from blank tape the two machines have the same tape and the head on the same cell. Their tables differ, and no renaming of the states turns one into the other. While they run, the states pair up as A–A, B–B, B–E, C–C, D–D, E–B, F–F (this machine first), which is not one to one. Transitions not used in these steps: this machine never uses E0 and the other never uses E0. Lean proves (`lean/Twin.lean` in the other machine's folder, `lock_or_break`, `not_halts_of_noBreak`) that the two runs have the same tape, the same head position and paired states up to the first break, a configuration where the paired states act differently, and that neither machine halts if no break ever comes. A halt of either machine is itself a break, and the halting transitions of the two do not correspond, so the two are not known to halt together.

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF`](../1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF/README.md): rename A→D, B→A, C→B, D→C, E→E, F→F; it is this table started in state B

<!-- end of related machines -->
