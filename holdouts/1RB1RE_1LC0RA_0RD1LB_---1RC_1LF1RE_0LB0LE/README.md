# 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE

bbchallenge id 107208, one of the six-state holdouts; the bbchallenge wiki lists it as a "potential Cryptid,
chaotic". **Halting is reduced, in Lean, to a two-number map**: the machine halts from blank tape if and only if
the orbit of (2, 1) under the map `f` below reaches a pair (p, p + 1). That has not happened in 3,000,000 steps of
the map, and is not expected ever to happen; the question is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RE |
| B | 1LC | 0RA |
| C | 0RD | 1LB |
| D | --- | 1RC |
| E | 1LF | 1RE |
| F | 0LB | 0LE |

## What it does

Whenever the head is at the right end of the tape the tape is

    W p q r  =  0 (10)^p 0 (10)^q 1^r  E>0          (or X p q = 0 (10)^p 0 (10)^q A>0)

three blocks: p pairs `10`, a separator, q pairs, and r ones. The head sweeps over the whole tape (the right side
grows like the square root of the time) and the left end only moves when the left block is used up (the left side
grows like the logarithm of the time). The rules, each proved for all values in `lean/Rules.lean`:

| rule | from | to | steps |
|---|---|---|---|
| `w1`, `w1c` | W (p+1) q (r+2) | W p (q+2) (r+1) | 4q + 4r + 13 (+4) |
| `w2` | W (p+1) q 1 | X p (q+2) | 4q + 9 |
| `w3` | X (p+1) (q+2) | W (p+1) 0 (2q+6) | 4q + 18 |
| `w4` | X 0 (q+2) | W 2 0 (2q+5) | 12q + 51 |
| `w5`, `w5c` | W 0 q (r+2) | W (q+2) 0 (r+1) | 4q + 4r + 17 (+4) |
| `w6` | W 0 q 1 | halt (state D reading 0) | 4q + 12 |

One sweep moves one pair from the left block into the middle block, which gains two, and uses one 1. Reading the
tape only at the samples W p 0 r (empty middle block) gives the map

    f(p, r) = (2p + 2, r − p − 1)    if r ≥ p + 2     the left block runs out first: the middle block (2p pairs)
                                                        becomes the new left block, the tape grows on the left
              HALT                   if r = p + 1     the left block runs out with one 1 left
              (2, 4p + 1)            if r = p
              (p − r, 4r + 2)        if r < p         the ones run out first: the middle block becomes 4r + 2 ones

and from blank tape the first sample is W 2 0 1 at step 27. The orbit starts (2, 1), (1, 6), (4, 4), (2, 17),
(6, 14), (14, 7), (7, 30), (16, 22), (34, 5), (29, 22), (7, 90), ...; the 48 samples of the first 10^9 machine
steps are exactly its first 48 points (`c/samples.c | py/check_map.py`).

In words: p is a counter that doubles (plus 2) at each step while the reservoir r lasts; r pays p + 1 for each
doubling. When r can no longer pay, the machine "resets": the remainder r becomes the new left block and the
reservoir is refilled with 4r + 2 ones (or, if r was exactly p, with 4p + 1). The total p + r keeps growing, about
0.22 bits per map step.

## The recursion in rule form

As the bbchallenge wiki writes Antihydra's: exact tapes, then rules with exact step counts.

    W(p, q, r) := 0^inf (10)^p 0 (10)^q 1^r E> 0^inf
    X(p, q)    := 0^inf (10)^p 0 (10)^q A> 0^inf

    0^inf A> 0^inf       --27-->                              W(2, 0, 1)               blank_27
    W(p+1, q, r+2)       --4q + 4r + 13-->                    W(p, q+2, r+1)           w1 (r >= 1), w1c (r = 0)
    W(p+1, q, 1)         --4q + 9-->                          X(p, q+2)                w2
    X(p+1, q+2)          --4q + 18-->                         W(p+1, 0, 2q+6)          w3
    X(0, q+2)            --12q + 51-->                        W(2, 0, 2q+5)            w4 (passes W(0, 0, 2q+6) at step 4q + 18)
    W(0, q, r+2)         --4q + 4r + 17-->                    W(q+2, 0, r+1)           w5 (r >= 1), w5c (r = 0)
    W(0, q, 1)           --4q + 13-->                         HALT                     w6 (4q + 12 steps to D on a 0, + the halting step)

    the map f on the samples W(p, 0, r):
    W(p, 0, r)           --2p² + 4pr + 7p + 4r + 9-->         W(2p+2, 0, r-p-1)        r >= p + 2
    W(p, 0, r)           --6r² + 11r + 10-->                  W(p-r, 0, 4r+2)          r < p
    W(p, 0, p)           --6p² + 27p + 27-->                  W(2, 0, 4p+1)            (passes W(0, 0, 4p+2))
    W(p, 0, p+1)         --6p² + 15p + 13-->                  HALT

The rule rows are Lean theorems with their exact step counts (`lean/Map.lean`); `map_step` and `halts_iff_orbit`
state the runs between samples without their length, so the f rows' counts (sums of the rule rows) are not in
Lean. `py/exact.py` checks every row against direct simulation: 7,920 tapes, each run to its next W or X
configuration or sample or to the halt, and the run from blank tape up to step 10^7 (all 2,897 W and X
configurations at the predicted steps, no others, 33 of them samples). The wiki (BMO #1) writes the map on
A(a, b) = W(a-1, 0, b) and counts W(0, 0, 4p+2) as a sample of its own. Example: W(1, 0, 4) -> W(4, 0, 2) ->
W(2, 0, 10) -> W(6, 0, 7) -> halt in 50 + 56 + 151 + 319 = 576 steps, as direct simulation gives.

## Does it halt?

`halts_iff_orbit` (`lean/Map.lean`, checked by the kernel, no `native_decide`): the machine halts from blank
tape **if and only if** some point of the orbit of (2, 1) is a pair (p, p + 1).

- Iterated 3,000,000 times (`py/orbit.py`), the orbit never hits; at the end p and r have about 653,000 bits.
  Each map step costs at least p machine steps, so this is far beyond 2^600000 machine steps. 63% of the steps are
  doublings, 37% resets with r < p; the case r = p occurred once (the third step).
- Heuristic: a halt can only happen at the end of a run of doublings, when the leftover r, spread over about 2p
  values, must equal p + 1 exactly. With the leftover behaving like a random number, the chance is about 1/(2p)
  per run, and p grows exponentially, so the expected number of future hits is astronomically small. The closest
  approach in 3·10^6 steps had |r − p − 1|/p ≈ 3·10^-6 (at p of 137,000 bits). A typical *cryptid*: almost surely
  it never halts, but a proof would have to control the digits of the orbit.
- No residue argument: for no modulus below 200 does the set of residue pairs reachable from (2, 1) under the three
  branches avoid the halting pairs.

## Status

Open, reduced to the map. Lean: the halting configurations (`step_none_iff`, `lean/Blank.lean`), the rules
(`lean/Rules.lean`, generated by `py/gen_rules.py` with `tools/py/bbtools/symtm.py`), the map and the reduction
(`map_step`, `blank_27`, `halts_iff_orbit`, `lean/Map.lean`), all by the kernel. `lean/FarRun.lean` (`native_decide`): no halt in the first 10^100,000,000 steps. Computed: the map against
10^9 machine steps, and 3·10^7 map steps without a halt.

## Long orbit run (16 November 2026)

`tools/c/redmaps.c re0` iterates `f` of `lean/Map.lean` from (2, 1) with GMP integers, case by case (its first
30,000 iterates equal a direct Python transcription of `py/orbit.py`). **3·10^7 map steps** (10 times the earlier
run), about 50 minutes on one core: the orbit never reaches r = p + 1. At step 3·10^7, p and r have 6,534,020 and
6,534,023 bits. At the decision steps (r < p + 2) over steps 1,000 to 3·10^7, |r − p − 1| never had fewer than
(bits of p, r) − 26 bits (step 25,842,244). Computed (trusted), not in Lean.

    gcc -O2 -o redmaps tools/c/redmaps.c -l:libgmp.so.10 && ./redmaps re0 30000000 1000000 re0.ck

## No halt in 10^100,000,000 steps, in Lean (27 December 2026)

The map f only compares p and r. So the leading digits of the two numbers decide many steps, and these steps together are one affine map.
`tools/lean/TM/LeadWalk.lean` finds it by halving: the first half of the digits gives the first half of the steps, these are applied to all digits, and
the digits that are then certain give the rest. The error of the leading digits is carried along and checked at every comparison, so a jump is never wrong; it only
stops where p and r are too close, and there one step of f is made on the exact numbers (`jump_sound`, `run_sound`, kernel, for any map of this kind).

- `lean/Far.lean`: the map as such a walk (`rule`), and `no_halt_of_far`: from W p 0 r with p, r > N the machine runs for more than N^2 steps (`long_phase`).
- `lean/FarRun.lean` (`native_decide`, compiled code, 12 minutes, `lean/check_far.sh`): the orbit of (2, 1) until both numbers have 50 million
  decimal digits: **no halt in the first 10^100,000,000 steps**. Before: 10^20,100 steps in Lean; the program below reached numbers of 6.5 million binary digits (3·10^7 map steps, about 10^3,900,000 machine steps) in 50 minutes.

## How few pairs halt (27 December 2026)

**Lean (`count`, `rare`, `lean/Rare.lean`, kernel).** Call p + r the size of a pair. For every N and k: of all pairs with sizes in
[N, N + 2^k), more than N·2^k of them (`pairs`), **at most 10·2^k halt within k steps of the map**, a share below 10/N. All the others make at least k
machine steps without a halt (`runs`). For any block of M sizes, fewer than 4M + 2^k pairs meet r = p + 1 within k steps without a
pair (p, p) before, and as many meet a pair (p, p) first (`count`).

**Why.**

* Fix a sequence of doublings and resets that leads from a start to a pair (q, q + 1). The starts with these moves lie on one line
  b·r = a·p + c, with a and b odd and without a common factor (`Line`). The line of no moves has (a, b) = (1, 1). A
  doubling in front turns (a, b) into (2a + b, b), a reset into (a, a + 4b).
* The points of such a line have sizes that are a + b apart. So each sequence of moves takes at most one start out of a + b sizes in a
  row (`line_count`).
* The sum of 1/(a + b) over all sequences of moves, of any length, is finite and below 4 (`pot_step`, with a potential made of
  1/(a + b), 1/(a + 2b) and 1/(a + 3b)).

The bound is close to the truth. The sum is about 3.46 (`py/count_pairs.py sum`, extrapolated), and counting the halting pairs of
each size, each followed until it is 2^20 times larger, gives

| sizes p + r | halting pairs per size |
|---|---|
| 64 to 79 | 3.12 |
| 256 to 319 | 3.77 |
| 1024 to 1279 | 3.47 |
| 2048 to 2559 | 3.41 |

So about three or four pairs of each size halt, no matter how large the size is. The sizes on the real orbit only grow. After the 3·10^7 map steps above, p and r
have about 6,534,020 bits. Among pairs of that size at most one in 10^1,966,900 halts within the next 6.5 million map steps. This counts pairs. It
does not say anything about the one pair of the real run, so the machine stays open.

## Pages

- [`pages/holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/explainer.html`](../../pages/holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/explainer.html)
- [`pages/holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/proof-status.html`](../../pages/holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/lean/check.sh
holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/lean/check_far.sh   # 10^100,000,000 steps, compiled code, 12 minutes
PYTHONPATH=tools/py python3 holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/py/gen_rules.py | diff - holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/lean/Rules.lean
gcc -O2 -o samples holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/c/samples.c && ./samples 1000000000 | python3 holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/py/check_map.py
python3 holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/py/exact.py     # the rule table and its step counts against direct simulation
python3 holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/py/count_pairs.py bound   # halting pairs against the proved bound; also: all, sum (under a minute)
python3 holdouts/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/py/orbit.py 3000000 500000     # about 25 minutes
```

## A long run by Lean's kernel alone (27 December 2026)

No halt in the first 10^512 steps (`long_run`, `lean/LongKernel.lean`, kernel). `tools/py/ruletable/ruletable.py` finds a table of
75 rules, each taking a whole family of tapes (words and runs with open counts) to another.
The kernel checks every rule against the machine and then runs the table for 39,936 uses of rules from the blank tape
(`tools/lean/TM/RuleTable.lean`). There are longer runs with compiled code (`native_decide`); this one trusts only the kernel.
