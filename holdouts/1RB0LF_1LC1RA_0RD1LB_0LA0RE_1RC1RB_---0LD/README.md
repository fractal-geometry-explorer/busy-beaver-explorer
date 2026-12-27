# 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD

bbchallenge id 69875, a six-state holdout of group G05 (growth class fixed/sqrt). **Open.** The tape is a row of
*digits* (runs of the word `1 0^5`) separated by two kinds of markers, updated by bouncing sweeps; the digits are
mostly multiples of 3 and grow from left to right. One phase of the run (the bounce) is proved in Lean for all
parameters, and so is the full map on the digits. By that map a halt needs a rare
coincidence that has not happened up to a tape of more than 10^1250 cells. No halt in the first 10^2500 steps (Lean,
`native_decide`, 27 December 2026).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 1LC | 1RA |
| C | 0RD | 1LB |
| D | 0LA | 0RE |
| E | 1RC | 1RB |
| F | --- | 0LD |


## What it does

**Halting.** F is entered only from A reading 1 (`0LF`), and F halts on a 0. So the machine halts exactly when A reads
a 1 with a 0 on its left (`0 A>1`); in the first 10^10 steps A always reads its 1s with a 1 on its left.

**Words.** The tape (left end fixed, growth to the right) is made of the words a = `1 0^2`, b = `1 0^5`,
markers m = `1 0^3`, and the separators T = `1 0^2 1^5 0^2 (1 0^2)^3` and S = `1 0^2 1^2 0^5`. Each time C reaches the
left end the whole tape reads as a list of runs of b, separated by T or S (`py/digits.py`). At step 7,055,416,224:

    b2 T b3 T b15 S b42 S b9 S b15 S b18 T b30 S b339 T b243 T b339 T b912 S b348 T b798 T b5436 T b873 S b1452 T b2688 T b2861 a ...

Nearly every run has a length divisible by 3 (the last one and the first few excepted), and the lengths grow roughly
geometrically along the tape. The number of runs grows slowly (20 at 7·10^9 steps).

**The bounce** (proved, `lean/Bounce.lean`). In the configuration

    C n m = 0^∞ 1000 (100)^(n+1) 1000 100 100 E>0 0 (100)^m 1 0^∞

one excursion of the head (10m + 53 steps) moves the marker `1000` one unit left and adds two units at the right end:
`C (n+1) m → C n (m+2)` (`bounceC`). So `C n m` reaches `C 0 (m + 2n)` in `bcost n m = n(10m + 53) + 10n(n-1)` steps
(`bounces`, `bcost_closed`). Blank tape reaches `C 17 4` at step 5467 (`init_C`) and `C 0 38` at step 9768
(`init_meet`). This is the zigzag seen in the space-time diagram: the head bounces between the marker, which walks
left, and the right end, which walks right; it turns units on one side into twice as many on the other.

**Later phases** (seen, not proved): runs of a are turned into runs of b two for one (`(1 0^2)^2` and `1 0^5` have
the same length), runs of b are fed back one at a time as three units, and the separators T and S record which of
these moves ended a phase. The exact rule is in the next section.

## The map on lists (25 December 2026)

Proved in Lean for all lengths (`lean/ListMap.lean`, `lean/NormalForm.lean`; found and first checked by program). Write the tape as the gaps between neighbouring 1s (a is
the gap 3, b the gap 6). When C stands on the first cell of the right part, the whole tape is

    0^inf  [p1] ... [pr]  [n]  0001 (001)^j  C>  6^k  sep 6^q1  sep 6^q2 ...  tail  0^inf

where `[p]` is `0001 (001)^p` (and `0` for p = -1; the empty list on the left acts as endless p = -1), sep is S = gaps
`3 1 6` or T = gaps `3 1^4 3^4`, and the tail is a = `3` or b = `3 1^4 3^2`. (S takes one 6 with it, so its run is one
shorter here than in the word form above.) The machine then acts on the numbers:

| step | when | what happens |
|---|---|---|
| count | n >= 0, k > 0 | n, j, k become n-1, j+3, k-1 |
| push | k = 0, a separator follows | n joins the left list; n = j; j = 2 (S) or 5 (T); k = the next run |
| pop | n = -1, k >= 3 | the last p leaves the list; n = p-1, j' = 2; a new first run (j+2)/2 and separator S if j is even, (j-1)/2 and T if j is odd; the old run goes on with k-3 |
| refill | a pop gave n = -2 | n = -1, j = 5, k becomes k-2 |
| end | k = 0 and only the tail is left | tail b first pushes n (then n = j, j = 3), tail a adds 1 to j; then j grows by 2(n+1), the last p is popped, n = p-1, j' = 2, and one run is left: (j+1)/2 with tail a if j is odd, (j-2)/2 with tail b if j is even (n = -1, k = 1, tail a: the same with j + 2) |
| rare case | n = -1, one run left, k = 2, or k = 1 with tail b | not covered by this table |

**Normal form.** Every p and j is 2 mod 3; if a separator is to the right, k is n+1 mod 3 and every run but the last
is 0 mod 3; the last run is free. Every step above keeps this form (each line is a short sum mod 3), and in this form no
other case can come up (cases that break it, such as a run shorter than 3 before a separator, are exactly the ones the
remainders exclude). So **the machine can halt only after the rare case**: at the moment
n reaches -1 with one run left, that run must have length exactly 1 or 2.

**In Lean** (kernel, standard axioms). With x = p + 1 every number on the left is a block `0 (001)^x`, and the normal form
says simply that all stored numbers are multiples of 3. `count`, `pushS`, `pushT`, `popS`, `popT`, `mid_pop`,
`mid_refill`, `tail_a`, `tail_b`, `fin_bounces`, `fin_odd`, `fin_even`, `one_odd`, `one_even` are the lines of the table;
`normal_next` says that from the normal form the machine reaches the normal form again unless it is at the rare case;
`blank_normal` that blank tape reaches it after 5,328 steps. Together: `halts_iff_rare` (the machine halts from blank tape
if and only if it reaches a rare case and halts from there) and `no_halt_of_no_rare`.

**The rare case can lead to a halt.** `rare_can_halt` (Lean kernel, `lean/RareHalts.lean`): the 97-cell tape

    0^inf 0(001)^3 0(001)^3 0(001)^3 0(001)^3 0(001)^3 0 0(001)^9  C>  00001 001 1111 001 001 0^inf

is in the normal form and at the rare case, and the machine halts from it after 26,981 steps. So neither the normal form
nor any larger set of tapes can prove that the machine never halts: such a proof has to use where blank tape goes. These
tapes are uncommon: of the 234,372 smallest rare tapes tried (`c/rare_small.c`, 30,000 steps each) this is the only one
that halts. On its way to the halt it meets a coincidence at the right end again and again; after a single one the right
end is usually repaired at the next pass. Nothing suggests that blank tape reaches such a tape.

**Checks** (`py/list_map.py`, `c/`, output in `py/list_map_out.txt`):

- 17,246 random steps of the map agree with the machine cell by cell, none disagree;
- 994,200 random normal states and all 1,317,648 small ones (`list_map.py small 4`) stay normal under the map;
- the real run is in the normal form at step 5328 and passes the next 59 states of the map in order;
- from there the map was run for 96.5 million steps, to a tape of about 10^448 cells. The run left at n = -1 was looked
  at 9,379 times. It was never 1 or 2 (smallest: 14, early on), and it was always within a factor 2^16 of the tape length;
- 300,000 random tapes in the normal form, run for 30,000 steps each: no halt. With one wrong remainder elsewhere than in
  the last run, 130 of 30,882 halt, so the remainders do matter;
- 120,000 random tapes started exactly at the rare case, 300,000 steps each: no halt either.

**What this means.** If the length of the last run behaves like a random number of the size of the tape, the chance that the
rare case ever comes up after this point is below 10^-400, and even then a halt would need more coincidences. What is
missing for a proof is control of that one number, the length of the last run, along the orbit of blank tape. A wider
set of tapes cannot do it, because of the halting tape above. (That is also why the searches for a finite-state
certificate, with left and right halves read by finite automata, could not close from the whole normal form.)

**Run in Lean (27 December 2026).** `lean/MapRun.lean` is the map as a program (`next`), with a whole countdown done at
once, and `next_sound` says that the machine makes each move. A countdown over t runs takes at least 15 t² steps
(`counts`), so one over B runs gives no halt in the first 15 B² steps (`no_halt`). From the tape at step 5328 the
program meets one over 10^200 runs (`lean/MapFar.lean`, 8 seconds, in `check.sh`) and one over 10^1250 runs
(`lean/MapFarther.lean`, about 7 minutes, `check_far.sh`): no halt in the first 10^2500 steps. The program stops at the
rare case, so that case does not come up before then. The time grows about with the square of the exponent.

## Status and evidence

**Lean, kernel only.** `lean/Rules.lean` (generated by `py/gen_rules.py`): `bounce`, the one-excursion cell rule for
every m and every tape on the left. `lean/Bounce.lean`: `bounceC`, `bounces`, `bcost_closed`, `init_C`, `init_meet`.
`lean/ListRules.lean` (generated by `py/gen_rules.py list`), `lean/ListMap.lean`, `lean/NormalForm.lean`,
`lean/RareHalts.lean`: the map, the normal form and the halting tape (above).
`lean/Blank.lean`: `step_none_iff`, no halt in 10,000 steps (kernel) and 10^7 steps (`native_decide`).
`lean/MapFarther.lean`: no halt in the first 10^2500 steps (`native_decide`, above).

**Computed (trusted).** `tmrun` (C): no halt in the first 10^10 steps; 139 visits of C to the left end of the tape,
each listed as a digit tape by `py/digits.py`. The run-length accelerator (proved cycle rules, blocks of 6 and a back
symbol) with unbounded integers: no halt in the first 2.37·10^611 steps (below).

**DeepMind.** The cryptids repository has a Lean `HasOneSidedWordStackReduction` for this machine (PR 68, compiled
here on 5 December with only the standard axioms): the tape as a stack of words on one side of the head. Like every
reduction of this kind it shows that the run stays in a family of tapes that still contains halting configurations,
so it decides nothing by itself. The tracker classes the machine as "Quadratic Mess".

**Open.** Whether it halts. By `halts_iff_rare` the question is whether the orbit of blank tape under the proved map
ever meets the rare case, and then whether it halts from there.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/lean/check.sh
holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/lean/check_far.sh   # about 7 minutes: 10^2500 steps
/home/user/w/tmrun 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD 10000000000 at C L 1000000 | python3 holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/py/digits.py   # about 1 minute
python3 holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/py/gen_rules.py > holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/lean/Rules.lean
python3 holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/py/gen_rules.py list > holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/lean/ListRules.lean
python3 holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/py/list_map.py cells 6000 1     # map against machine
python3 holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/py/list_map.py normal 1000000 1 # normal form
python3 holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/py/list_map.py orbit 540        # far run, 9 minutes
```

## Pages

- [`pages/holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/explainer.html`](../../pages/holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/explainer.html)
- [`pages/holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/proof-status.html`](../../pages/holdouts/1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/proof-status.html)

## For later

- Find a quantity along the orbit that keeps the last run away from 1 and 2 when N reaches 0. It is a single growing
  number, halved and tripled by the parity of earlier ones, so this may be as hard as other Collatz-like questions.

## Accelerated run

Trusted computation: the run-length accelerator `tools/py/bbtools/rleaccel.py` and its compiled port
`tools/c/rleaccel.cpp`, blocks of 6 cells and a back symbol (the head carries the block behind it), runs of a block
crossed in one step, and cycle jumps, each used only after its one-cycle rule has been proved symbolically for all
lengths above the minimums it needs.

- `rleaccel.cpp` (128-bit counts) stops with OVERFLOW at macro step 4,060,327, after
  51,483,695,942,685,298,074,124,483,670,969,189,541,267,356,975,161,533,394,170,211 steps (5.14·10^61), in 1 second.
- `rleaccel.py` with Python integers gives exactly the same step count at that macro step (checked 7 December 2026)
  and continues: `python3 py/bigrun.py 1500` (25 minutes) reaches macro step 461,800,000 after 22.5 million cycle
  jumps, with no halt in the first 2.37·10^611 steps (the exact 612-digit count and the progress lines are in
  `py/bigrun_out.txt`; the tape then spans about 10^306 cells). The steps per second of wall time fall as the counts
  grow (10^157 after 90 s, 10^340 after 7 minutes, 10^611 after 25 minutes).

It found no rule that repeats forever, so it does not decide the machine.
