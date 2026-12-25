# 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB

bbchallenge id 39952. One of the six-state holdouts whose halting from blank tape is open. Family: binary counter
with rounds of growing width, nested in slower counters (exp/exp).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1LC | 1LF |
| C | 1RD | 1LC |
| D | --- | 1RE |
| E | 0RC | 1RF |
| F | 1RA | 0LB |

## What it does

**A binary counter written twice.** From about 1.15·10^6 steps on, the head works around one fixed cell and the
number n is written on both sides of it in 4-cell words: on the right V(n), least significant bit first, `1011` for
a 1 and `1111` for a 0; on the left W(n-1), least significant bit nearest the head, `1111` for a 1 and `1010` for
a 0. The configuration holding n is

    ... W(n-1) 1 1 D>1 1 1 1 1 V(n) ...

and one increment (one trip of the head out and back) takes it to n + 1: 8t + 42 steps when n - 1 ends in t + 1 ones,
14s + 48 steps when n - 1 ends in a 0 and n in s + 1 ones. Leading zeros are the stretch `1 0 1 0 ...` on the left
and the long block of 1s on the right.

**Rounds.** The left copy has room for 12 digits (it is bounded by a block `1^13 0`), the right one is open. A round
counts n = 1, ..., 2^w - 1; then the right copy's top bit runs into the right end, the last block grows by four
(`0 1^m 0 1 0 1 0 1 A>0` → `0 1^(m+4) 0 1 0 1 A>0`) and the count restarts at 1 with one more bit of room. A round
costs about 56 steps per increment, about 2.3·10^5·2^(w-12) steps: the right end is reached at times that double.

**Slower counters.** Every 4096 increments the 12-digit left copy overflows and the carry goes on into the region to
its left, a second counter in a different code (blocks `1^4`, `1^8`, `1^12`, `1^16` that grow by four, and an inner
digit with four phases); the head comes back with the left copy cleared. Further left is a list of short blocks
(`1^7`, `1^4`, `1^3`, ...). The head reaches the far left end only when n hits particular values (2^14 in rounds 15
to 17, 2^14 + 2^17 in round 20, 2^14 + 2^17 + 2^20 in rounds 21 to 23), and some of these visits use up one of these
blocks. At such a visit the right part of the tape, `1^59 0 1^11 0 1^11 ...`, is V(n) as the leftward sweep leaves it
(zeros at bits 14, 17, 20, ...): the "blocks of 4k + 3" of the first look.

**Epochs.** The first 920,431 steps are a smaller copy of the same structure, with `1^15` where the second has
`1^59` = 1^(4·15 - 1); there the list of left blocks ran out and the tape was rebuilt. After 5.4·10^8 steps the
second list is down to `1^3 0 1^3 0 1^3`.

## The far-left rule (25 December 2026)

**The octal prediction holds.** The far-left visits were seen at n = 2^14, 2^14 + 2^17 and 2^14 + 2^17 + 2^20 (rounds 15 to 23), and
the guess was that 2^23 comes next. It does, in round 26 (step 4,299,808,241), and 2^26 follows in rounds 27 to 29.

**Why the numbers look octal.** Read the counter as a clock 2^w + n (round w, number n). There are two kinds of far-left visit. In an
*eat* the head arrives in state B and uses up three 1s of the first left digit; in a *grow* it arrives in C or F and uses up nothing.
After an eat, the next visits come 2^m clock ticks later. If the eat was in round w0 at number n0 and m > w0, the visit is therefore
in round m at the number n0 + 2^w0 (`clock_visit`). In the regular stretches the eats are three rounds apart, so the
numbers gain 2^17, 2^20, 2^23, 2^26, ...: octal digits 4.

`py/far_left_law.py` tests this on 54 visits up to step 4.35·10^27: 41 of 54 visits at an exact power of two. The other 13 are visits at which a used-up digit makes the
tape reorganise, or follow one, or miss a power of two by a small amount, the first time by 4096 at step 2.7·10^11. So the law is exact between
such events and is not yet a full rule for them.

**What a visit does, proved in Lean for every k** (`lean/FarLeft.lean`; zone = the stretch `(10)^k` at the left end):

| arrival | rule | steps |
|---|---|---|
| F, grow | `F>0 (10)^k 1 R` → `(10)^(k+1) F> R` | 2k + 2 |
| C, grow | `C>0 110 (10)^k 1 R` → `1111 0 (10)^k F> R` | 2k + 5 |
| B, eat | `B>0 0 (10)^k 111 R` → `F>0 (10)^(k+3) R` | 6k + 14 |
| B, two 1s left | `B>0 0 (10)^k 110 R` → `1^(2k+6) A> R` | 4k + 9 |
| B, digit used up | `B>0 0 (10)^k 0 1 R` → `1^(2k+2) 011 E> R` | 4k + 6 |
| B, digit used up, then `0 0` | `B>0 0 (10)^k 0 0 R` **halts** (`left_B_halts`) | 4k + 5 |

The last line is one concrete way to halt. A zone followed by `0 0` does occur in the run, right after an eat (at steps
2.24·10^12, 3.31·10^23 and 1.94·10^25), but each time the slower left counter had changed those cells before the next arrival.

**A longer run.** `tools/c/treememo.cpp` follows the run to step 4,352,161,422,552,996,789,287,320,298 (4.35·10^27) without a halt; the
tape is then 768 cells wide. The left digit runs out at 2.2·10^12, 9.1·10^18, 4.6·10^19 and 1.94·10^25 steps, and
the machine goes on each time with a longer list of left digits. No simple map from one run-out to the next was found.

## Exactly when it halts (25 December 2026)

**Theorem** (`halts_iff`, `lean/HaltTurn.lean`, kernel only). The machine halts from blank tape if and only if its run reaches

    0^inf F> 1 x        where 0 x is made of blocks 0 1 and 0 0 1, followed by 0 0 0.

So a halt can only start with the head at the left end of the tape, and at that moment everything from the left end up to three 0s in
a row consists of pairs `1 0` and single extra 0s, with no `1 1` anywhere before the three 0s. The reason is short. The machine writes
a 0 while moving right only behind a 1, so left of the head two 0s in a row occur only in blank tape; and a halt needs the turn
`0 0 F> 1`. The theorem also holds for the run started in state F, which is the holdout `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`.

**How close the run comes.** The head makes this turn 36 times between steps 1,000 and 4.35·10^27. Each time a `1 1` stops the word `0 x`
first. The word covers between 5 and 52 percent of the tape; the closest case is 250 of 483 cells, at step 9.08·10^18, when the first left digit has
run out, and ends there at the first digit of the right-hand number.

**The left side between visits.** From one far-left visit to the next the left side is one plain binary counter, in the same words as
the left copy W (`1111` for 1, `1010` for 0). The odd blocks between its digits (`1^7 0`, `1110 1110`, ...) stay where they are while the
carries pass, and the visit comes when all digits are 1. This was read off the 256 carries between steps 9.2·10^6 and 6.8·10^7. When a
visit leaves an extra 0 behind, later carries move or absorb it; that part has no rule yet.

**What remains.** Can three 0s in a row, with no `1 1` before them, stand to the right of the head at such a turn? In the
sampled stretches three 0s inside the tape appeared only next to the head and were filled at once, or were made during a
far-left visit and filled by the same visit. A search for a finite set of local patterns that proves this did not succeed: the
pattern sets tried (up to 10 cells on each side) still allow the three 0s.

## What is established

**Proved in Lean, kernel only** (`lean/Rules.lean`, generated by `py/gen_rules.py` with `bbtools.symtm`):

- the halting configurations (`step_none_iff`, `lean/Blank.lean`); no halt in 10,000 steps;
- the sweeps, for every length: `sweep_A` (`A> (10)^n` → `(01)^n A>`), `sweep_F` (`F> (01)^n` → `(10)^n F>`),
  `sweep_E` (`E> (01)^n` → `(11)^n E>`), `sweep_C`, `sweep_B` (pairs `1 1` → `0 1`, moving left);
- the counter's increment rules `inc_odd` (8t + 42 steps) and `inc_even` (14s + 48 steps), for every t, s and
  every tape beyond the words they name;
- `right_end`: `0 1^n 0 1 0 1 0 1 A>0 0^inf` → `0 1^(n+4) 0 1 0 1 A>0 0^inf` in 22 steps.

**Proved in Lean with `native_decide`:** no halt in 10^7 steps.

**Computed** (trusted):

- No halt in the first 4.35·10^27 steps (`tools/c/treememo.cpp`; see "The far-left rule" for the checks of that program).
- No halt in the first 10^10 steps (`tools/c/tmrun.c`); no halt in 10^9 (`tools/c/triage.c`).
- The rounds, to 2·10^9 steps: `py/counter_check.py` tests, at every step C0 → D, whether the tape is the counter
  configuration for some n, and groups the matches into runs where n goes up by exactly one at a fixed cell. From
  1.15·10^6 steps on, the 35.7 million matches cover n = 1, ..., 2^w - 1 for every w from 12 to 24 (round 24 ends at
  step 1,881,955,329), the left half always 12 digits wide. Until 9.2·10^6 steps a round is cut into runs at the
  multiples of 4096 (the left overflows); from then on each round is one run. Output: `py/counter_check_2e9.txt`.
- The far-left visits: `py/far_left_check.py` reads the counter right after each of the seven far-left visits
  between 1.9·10^6 and 10^9 steps: n = 2^14 + 1 (three times), 2^17 + 2^14 + 1, 2^20 + 2^17 + 2^14 + 1 (three times).
- Where a halt can be: a closed tape language of windows of 5 cells (`bbtools.ctl`, checked by the script) contains
  every configuration reachable from blank tape; its only halts have D reading a 0 with `1 1 0 1 D>0`. Windows of 6
  and 7 cells close too, still with a halt (`1 1 0 1 1 0 1 D>0 0^inf` for 7).

**Heuristic** (seen in simulation, not checked mechanically): the left overflow into a second counter every 4096
increments; the left blocks used up at the far-left visits; the
two epochs and the rebuild at 920,431 steps.

**Open:** whether it halts. The exact condition is proved (`halts_iff`); it is not known whether the run ever meets it.

## For later

Show that three 0s in a row never survive to the right of the head until the next turn at the left end; by `halts_iff` that would prove
that the machine never halts. The hard case is a left digit that has run out, where a visit works on more than one stretch `(10)^k`.
A Lean theorem tying `inc_odd`/`inc_even` into "the
counter goes from 1 to 2^w - 1" needs the encodings W and V as Lean functions and an induction on n.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/lean/check.sh
python3 holdouts/1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/py/gen_rules.py > /tmp/Rules.lean && diff /tmp/Rules.lean holdouts/1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/lean/Rules.lean
python3 holdouts/1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/py/gen_far_left.py | diff - holdouts/1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/lean/FarLeft.lean
g++ -O3 -o /tmp/treememo tools/c/treememo.cpp && timeout 1200 /tmp/treememo 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB 1000 1000000 3e3 3e6 > /tmp/run.txt   # 20 minutes, up to 10 GB; the first 50 s reach 3e23 steps
python3 holdouts/1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/py/far_left_law.py /tmp/run.txt
python3 holdouts/1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/py/counter_check.py 2e9          # about 15 minutes, one core
gcc -O2 -o /tmp/tmrun tools/c/tmrun.c && /tmp/tmrun 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB 10000000000
cd tools/py && python3 -m bbtools.ctl 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB 5
```

## Pages

- [`pages/holdouts/1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/explainer.html`](../../pages/holdouts/1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/explainer.html)
- [`pages/holdouts/1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/proof-status.html`](../../pages/holdouts/1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`](../1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/README.md): rename A→B, B→C, C→D, D→E, E→F, F→A; it is this table started in state F

<!-- end of related machines -->
