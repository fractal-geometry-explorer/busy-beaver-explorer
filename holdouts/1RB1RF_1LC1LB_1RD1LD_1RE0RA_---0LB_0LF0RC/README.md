# 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC

bbchallenge id 279. One of the six-state holdouts whose halting from blank tape is open (group G07).
Family: **nested counters driven by a Collatz-like block map**. Decision: **open**.

In one sentence: the tape is two growing blocks followed by a short list of counters; the first counter loses 1
every few epochs while the blocks are rebuilt by a rule that divides by 4 with cases on remainders; when the first
counter runs out the machine either halts (proved in Lean for the configurations in question) or builds new,
much larger counters, and which of the two happens depends on remainders that nobody can predict. The first
run-out, at step 2.995·10^23, did not halt; the second is due after about 10^(10^11) steps.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1LC | 1LB |
| C | 1RD | 1LD |
| D | 1RE | 0RA |
| E | --- | 0LB |
| F | 0LF | 0RC |

## The tape as a list of run lengths

Look at the tape each time the head reaches a new leftmost cell in state D, and write it as the lengths of its runs
of 1s, left to right, with single 0s between runs (an empty run, written `0`, is a double 0). From step 1,096 on the
tape at these visits reads

    3  2^n  3^p   FRONT   3^X  s 3^k1  s 3^k2 ... 1

- `2^n 3^p`: the two growing blocks (the cells `(011)^n (1011)^p` of the earlier notation `Y n p R`);
- `FRONT`: what the blocks are eating: a marker (a run of 1 or 5), a long run of 1s, or pairs `(3 1)^K`;
- then runs of 3 cut into **counters** `3^X`, `3^k1`, `3^k2` by **separators** `s`, each one of the runs 0, 2, 4;
- the final run `1` at the right end of the tape.

For example at step 10,629 the tape is `3 2^15 3^14 0 3^22 0 3^4 1`.

### Between two visits: three local rules

Each visit adds one run of 2 at the left (n+1). What happens at the front depends only on the first runs after `3^p`
(N is any run length):

    N        ->  3, N-4      for N >= 4      a long run loses 4 cells, the block of 3s gains a run (5 -> 3 1, 4 -> 3 0)
    1, N     ->  N+2                         a marker 1 takes the next run (1 3 -> 5: the marker moves one run right)
    1, 1, N  ->  3, N

So a marker walks through a counter `3^X` at one run per two visits (`5 3 -> 3 1 3 -> 3 5`), a long run `N` is eaten 4
cells per visit, and pairs `(3 1)^K` are eaten two pairs per three visits; n and p grow by one each time. These are
`grow` (the first rule for N >= 6), `eat` (two visits of the marker) and `marker1` in `lean/Rules.lean` and
`lean/HaltRule.lean`, proved for all n, p and any tape behind; all three were also checked against the plain machine
on every instance with small sizes (`py/runlist.py rule`).

### Events: the block of 2s is rebuilt

When the front reaches a separator, the head makes one long excursion. In most cases the whole block `2^n` is
rewritten into pairs, `2^n -> 4 5 (3 1)^((n+1)/2)` (n odd) or `4 3^2 (1 3)^(n/2+1)` (n even), which the blocks then eat
again: that is an *epoch*. What happens at the separators (large counts, `a b c` the counters, the rebuilt block
left out):

| front | becomes | |
|---|---|---|
| `3^p 1 0 3^a s ...` | `3^p 0 3^(a-1) s ...` | a marker reaches a counter: **the counter loses 1** |
| `3^p 0 3^a 4 ...` | `3^(p-1) 2 3^a 0 ...` | the two separators change |
| `3^p 2 3^a 0 3^b 1` | `3^(p-1) 0 3^a 4 3^b 1` | the same, last two separators |
| `3^p 2 3^a 0 3^b 4 3^c 1` | `(4p+1) 3^(a-1) 2 3^b 0 3^c 1` | the block of 3s becomes one long run of 4p+1 cells |
| `2^n 3^p 0 3^a 0 3^b 1` | `2^(n-2) 3^2 4 3^(p-1) 4 3^(a-1) 4 3^b 1` | no rebuild: **the block of 3s becomes a new counter** |
| `3^p 0 4 3^a 1` | `2^(n-2) 3^2 4 3^(p+a+1) 1` | an empty counter is absorbed |
| `3^p 1 0 4 3^a 1` | `3^(p-1) 1 3^a 1` | a marker passes an empty counter: **this configuration halts** |

(`py/runlist.py rule CONFIG` prints the rule of any shape; the table is its output for these shapes.) To leading
order an epoch that starts with K pairs and a counter X in front ends with n = 3K/2 + 2X, p = 3K/2 + X if a marker
survives the pairs (then the next counter loses 1) and with n = 3K/2, p = 3K/2 + X if not, and the next epoch has
K' = n/2 pairs: **K' = 3K/4 + X or 3K/4**, with the case and the rounding decided by remainders of n and K. This is a
Collatz-like map on numbers that grow by a factor of about 4 to 8 in steps per epoch.

## The first counter and what happens when it runs out

From step 6,183 to step 3·10^23 the tail is `3^X s 3^k1 s 3^4 1`: the counter k1 starts at 22 and loses 1 every few
epochs (19 by 10^5 steps, 17 by 10^8, 6 by 10^18, 1 at 2.7·10^22); the last counter stays 4. Events 55 to 59
(`py/runlist.py events 27`) are the run-out:

    2.67e22   3^p 1 0 3^2 4 3^4 1   ->   3^p 0 3 4 3^4 1           k1: 2 -> 1
    4.46e22   3^p 0 3 4 3^4 1       ->   3^(p-1) 2 3 0 3^4 1
    2.995e23  3^p 0 3 0 3^4 1       ->   3^2 4 3^(p-1) 4^2 3^4 1   k1: 1 -> 0, the block p = 103352228706 becomes a counter
    2.995e23  3^p 0 3^103352228705 0 4 3^4 1  ->  3^2 4 3^(p-1) 4 3^103352228710 1

so the old last counter 4 is absorbed, the new last counter is 103,352,228,710 and the new first counter is
131,245,843,096. It has lost 143 by 10^159 steps and 199 by 10^210 (about one per factor of ten in steps): it runs
out after about **10^(10^11) steps**, far beyond any exact simulation (the numbers themselves would have 10^11 digits, and the
block map has no known shortcut).

**What a run-out can do.** `lean/Halt.lean` proves, for every n, p, k:

    halts_marker5:  0^inf D> 0111011 (011)^n (1011)^p (1110)^(k+1) 1 0^inf      (runs  3 2^n 3^p 5 3^k 1)      halts
    halts_marker1:  0^inf D> 0111011 (011)^n (1011)^p 1010 (1110)^k 1 0^inf     (runs  3 2^n 3^(p+1) 1 3^k 1)  halts

a marker with nothing but the last counter behind it walks to the end of the tape, and the machine stops there
(E reads a 0 past the last run). By the last row of the table this is what happens when a marker reaches an empty
first counter. Experiment (`py/runlist.py exhaust`, run-list simulator, see below): the configuration of step
1.1·10^27 with its first counter replaced by J: J = 0, 3, 6 halt (after the marker has eaten the last counter,
2·10^11 visits later); J = 1, 2, 4, 5 and 7 to 29 do not: they end with two or three new counters of 15 to 28 digits and go
on. Varying the front as well (J = 2, 5, 9 with 20 different numbers of pairs each): 7 of the 60 runs halt. So a halt is not excluded by the structure; it is one of the outcomes of a run-out, chosen by remainders.

## Halts if and only if an event map stops (Lean)

`lean/EvIff.lean` proves, kernel only:

    halts_iff : HaltsFromBlank ↔ ∃ n, orbit next s0 n = none

`next : S → Option S` is an explicit map on 13 shapes of *events* with natural-number parameters (`lean/EvState.lean`,
107 cases), and `s0` is the event at step 1,096, the runs `3 2^3 3^6 2 3^2 0 4 3 1`. So whether the machine halts is
exactly whether this orbit ever reaches `none`. The learned rules of the table above are not used.

An *event* is a visit of the left end (state D on the 0 left of the first run, blank tape to the left) whose run
list, after its first run (3 or 4) and the 2s and 3s behind it, does not start with something a visit eats: a run of
4 or more (it loses 4 and the blocks grow), or a run 1 followed by a run of at least 1 (the two merge into one run).
The eating visits are proved once, for all counts, in `lean/EvBase.lean` (`grow3`, `grow4`, `mark3`, `mark4`, and
their iterations `grows`, `eats`, `pairs`). From an event, the machine runs symbolically to the next visit (one long
excursion, `lean/EvEvents.lean`, 58 symbolic runs proved by `bbtools.symtm`), then a fixed chain of eating
visits leads to the next event, or the list runs out and the machine halts (`halt3`). Each of the 107 cases is one
theorem in `lean/EvLeaves.lean`; `hstep` puts them together.

The shapes (parameters are any natural numbers; `2^(n+3)` is a block of n+3 runs of 2):

| shape | runs | cases |
|---|---|---|
| k0 n p b c d | `3 2^(n+3) 3^(p+6) 2 3^(b+2) 0 3^c 4 3^(d+1) 1` | 24 |
| k1 n p b | `3 2^(n+12) 3^(p+10) 1 0 3^b 1` | 13 |
| k2 n p a | `3 2^(n+1) 3^(p+3) 0 3^a 1` | 10 |
| k3 n p a b | `3 2^(n+1) 3^(p+3) 0 3^a 4 3^(b+1) 1` | 24 |
| k4 n p a b | `3 2^(n+5) 3^(p+5) 0 3^(a+1) 0 3^(b+1) 1` | 1 |
| k5 n a b c | `3 2^(n+4) 3^3 0 3^(a+4) 4 3^b 4 3^(c+1) 1` | 5 |
| k6 n p b c | `3 2^(n+2) 3^(p+6) 2 3^(b+1) 0 3^(c+1) 1` | 6 |
| k7 n p b c | `3 2^(n+12) 3^(p+10) 1 0 3^b 4 3^(c+1) 1` | 16 |
| k8 n p a b c | `3 2^(n+8) 3^(p+9) 0 3^(a+4) 0 3^b 4 3^(c+1) 1` | 4 |
| k9 n p | `3 2^(n+29) 3^(p+24) 1` | 1 |
| k10 p a | `3 3^3 0 3^(p+2) 4 3^(a+1) 1` | 1 |
| k11 p | `3 3^3 0 3^(p+5) 1` | 1 |
| k12 a | `4 3^2 0 3^2 4 3^(a+5) 1` | 1 |

A case is a residue class of the parameters (cases on n mod 2 or 4, on whether a count is 0, and so on); the
next event's parameters are affine in the parameters (for example k0 with c = 0 and n = 4m + 6 goes to
k2 (3m + 8) (3m + p + 12) (b + d + 5)). Four cases end in a halt: k1 with b = 0 and k2 with a = 0 (the excursion itself
halts), and k7 with b = 0 and n = 1 or 2 mod 4 (the eating visits clear the whole list, `halt3`). The shapes and cases
come from `py/halt_iff/`: `evmap.py` computes the symbolic run of a shape and the eating visits after it,
`shapes.py` searches for the shapes reached from `s0` (a parameter is a constant or "at least L", widened until
closed), and `gen.py` writes the Lean files. Before the proof, the map was checked against the plain machine: from
`s0` its orbit gives the same 22 events as a direct run of 3·10^9 steps.

So this machine is a *cryptid*: it is open, but reduced in Lean to a question about an explicit arithmetic map,
whose orbit runs a countdown on one parameter while two others grow, and stops only when the remainders at a run-out
let the marker reach the end of the list.

### What a run-out does, in the proved map

`py/halt_iff/orbit.py` runs `next` exactly: it reads the map off `lean/EvState.lean`, so it runs the object of
`halts_iff` itself. From `s0` it reproduces the first run-out (events 52 to 62: the counter 22 reaches 0 in shape k4
at event 59, and the counters 131,245,843,096 and 103,352,228,709 appear). After that the first counter loses 1 about
every 2.93 events, while n and p gain about 0.162 decimal digits per event. So the next run-out is about
3.8·10^11 events away, when n has about 6·10^10 digits.

What happens at a run-out, all in the proved map (`orbit.py runout J`): take real orbit states of shape k4 (events
100 to 3,100), set the first counter to J, and run each one until it halts or 3J + 400 events pass:

| J | halt |
|---|---|
| 1 | 39 of 681 (5.7%) |
| 5 | 69 of 681 (10.1%) |
| 30 | 72 of 681 (10.6%) |

With random 80- to 250-digit n and p instead, 10% to 13% of run-outs halt (J = 30, 100, 300; 2,000 runs each). The
states that do not halt go on with new counters about as large as n.

- **Every halt is in k7.** Every halt seen is the case k7 with b = 0 and n = 1 or 2 mod 4. The counter reaches 0
  first in k4 (59% of runs), k6 (25%), k3 (8%) or k7 (8%). When it reaches 0 in k7, about half of the runs halt at
  once. The others can still reach the halting case of k7 a few dozen events later.
- **No shortcut through low bits.** The outcome is not a function of a few low bits. Two states that agree mod 2^16
  end differently in 24 of 200 pairs (J = 5); mod 2^64 they never differed. Each event costs about two bits, because
  the map divides by 4. So the outcome of the next run-out depends on about 10^12 bits of the current numbers.
- **No modular obstruction.** Along the orbit, n takes every value mod 4 in shape k7. So nothing mod 4 keeps the
  orbit out of the halting case.

**How likely is a halt, more precisely.** `orbit.py sample J N` runs N run-outs from random 400-bit n, p and last
counter. With 200,000 runs for each J:

| J | 1 | 2 | 3 | 5 | 10 | 20 | 40 | 100 |
|---|---|---|---|---|---|---|---|---|
| halt | 5.48% | 8.39% | 9.62% | 10.73% | 11.16% | 11.06% | 11.07% | 11.17% |

The sampling error is ±0.14% (two standard deviations). From J = 10 on, the fraction no longer depends on J.
Together those runs give 0.1111 ± 0.0007. The exact value for counter J in form k4 is **(1 - 2^-J) / 9** (5.56%, 8.33%,
9.72%, 10.76%, then 11.1%): see "The chance of a halt is exactly 1/9" below.

The picture: each run-out is a fresh draw that halts with probability about 1/9, and each run-out that survives
makes the next one exponentially further away. This is evidence, not proof. The machine probably halts, but only
after a few more run-outs, far beyond any computation.

## Where it can halt

The machine halts only on E reading 0, entered from D reading 0: D must read a 0 with another 0 right of it. The CTL
search of `bbtools.ctl` (K = 6) allows this only at the right end of the tape, and the only way there found so far
is the marker walk above.

## Evidence and tools

- `c/dv.c`: the plain machine, printing the run list at every visit. `c/syn.c`: the plain machine started from a
  given run list (the oracle of the simulator below).
- `py/ctxmacro.py`, `py/accel.py`: the exact macro simulator (blocks of 12 cells, one-block context) with proved
  linear cycle jumps (`bbtools.cycles`). `accel.py check` compares it with the plain macro run. It reaches 10^210
  steps without a halt (30 minutes); `py/dforms.py` writes its visits as run lists.
- `py/rls.py`, `py/runlist.py`: a simulator on run lists whose rules are *learned* from the plain machine (small
  instances of each shape, affine fit, checked on further and far instances) with closed-form jumps over
  repeating cycles. It is a computation to be validated, not a proof; it agrees with the plain machine on every
  visit to 3·10^9 steps (`runlist.py check`) and with the accelerated macro run, tape and step count, at all 3,172
  of its visits written by `dforms.py` up to 3.4·10^158 steps (`runlist.py accel`), and it is about ten times faster.

## Status

Open, and reduced in Lean to a number problem (a cryptid).

- **Kernel:** `halts_iff` (`lean/EvIff.lean`): the machine halts from blank tape if and only if the orbit of `s0`
  under the event map `next` reaches `none` (13 shapes, 107 cases; `lean/EvState.lean`, `EvEvents.lean`,
  `EvLeaves.lean`, `EvBase.lean`, `EvRules.lean`). Also `step_none_iff`, `blank_runs_kernel` (`lean/Blank.lean`); the
  local rules `grow`, `eat` and their iterations (`lean/Rules.lean`, `lean/Phase.lean`); `tail`, `tail2`, `marker1`
  (`lean/HaltRule.lean`); the halting criterion `halts_marker5`, `halts_marker1` (`lean/Halt.lean`).
  **native_decide:** `blank_runs_native` (10^7 steps).
- **Trusted computation:** no halt in 10^210 steps (`py/accel.py run 210`, exact macro run with proved jumps); the
  run-out of the first counter at step 2.995·10^23 and the counters after it.
- **Computed with learned rules (validated as above):** the rule table, the event list, the run-out experiments.
  The Lean event map now covers the same ground with proofs; the learned simulator remains the fast way to run it.
- **Heuristic:** the next run-out at about 10^(10^11) steps; that each run-out halts with a probability
  bounded away from 0 (so that the machine would halt eventually, but not within any reachable time).
- **Open:** whether the orbit of `s0` under `next` reaches `none`.

### Next steps

- Decide whether the choice at a run-out can be read off small remainders of the counters (it depends on which
  of the events `1 0`, `0`, `2` arrive while the first counter is 2, 1, 0): then the next run-out might be decidable
  with modular arithmetic alone, without the 10^11-digit numbers. The Lean map `next` is now the exact object to
  study.

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 6.44x10^2890 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 2.56x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 10,834 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC 400
```

## No halt in 10<sup>20,000</sup> steps, in Lean (27 December 2026)

`rsim_long` (`lean/RSimLong.lean`, `native_decide`): no halt in the first 10<sup>20,000</sup> steps from blank tape, by the
checked accelerated simulator `tools/lean/TM/RSim.lean`, in which every move and every jump over repeated stretches is
proved. It uses no rule of this folder. The bound in Lean was 10<sup>7</sup> before. The machine stays open.

```sh
holdouts/1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/lean/check_big.sh      # about 6 minutes
```

## While the counter lasts: a walk on two numbers (27 December 2026)

After event 62 the first counter is f = 131,245,843,096. As long as it is at least 4, the events go through six forms,
each with two numbers n and p (`lean/Plane.lean`, `round_ok`, kernel). With n = 4m + r, one round (one to three events) is

| form | r = 0 | r = 1 | r = 2 | r = 3 |
|---|---|---|---|---|
| k3 | k6 (3m+1, 3m+p) | k6 (3m, 3m+p+1) | k4 (3m+2p+4, 3m+p+3) | k4 (3m+2p+3, 3m+p+4) |
| k4 | k4 (6m+2p+21, 3m+p+10) | b (3m+3, p+2) | a (3m+2, p+2) | k4 (6m+2p+27, 3m+p+12) |
| k6 | k3 (3m+1, 3m+p+7) | k7 (3m+2p+1, 3m+p) | k7 (3m+2p, 3m+p+1) | k3 (3m+5, 3m+p+9) |
| k7 | k7 (3m+2p+16, 3m+p+12) | k3 (3m+11, 3m+p+20) | k3 (3m+10, 3m+p+21) | k7 (3m+2p+20, 3m+p+14) |
| a | k4 (7m+2p+9, 7m+p+11) | k6 (7m+13, 7m+p+11) | k6 (7m+13, 7m+p+13) | k4 (7m+2p+16, 7m+p+16) |
| b | k4 (7m+2p+7, 7m+p+9) | k6 (7m+11, 7m+p+9) | k6 (7m+11, 7m+p+11) | k4 (7m+2p+14, 7m+p+14) |

(a and b are the events k0 that follow a k5 with n even and odd; the third number of k0 is then p.) A round takes 0 or
1 from the counter, and the last counter does not change. Two things follow.

* **No halting event before the counter is used up** (`events_safe`, `lean/PlaneRun.lean`, kernel): none among the
  first 131,245,843,155 events, whatever the remainders are.
* **Many rounds at once.** k rounds see only n and p mod 4^k, and what is above moves through a 2 × 2 matrix. So
  2^28 rounds are made by halving (`tools/lean/TM/PlaneWalk.lean`, for any walk of this kind). At the end n has more than
  216,900,000 bits, and a block of n runs takes at least 3n steps to write. **No halt in the first
  2^216900000 > 10^65,293,406 steps** (`no_halt_long`, `lean/PlaneLong.lean`, `native_decide`, `lean/check_big.sh`).
  The run of 2^20 rounds in `lean/check.sh` takes 2 seconds and gives 10^255,273 steps (`no_halt_million`). The best
  bounds before were 10^218,719 steps (computed) and 10^7 (Lean).

The walk after 16, 64, 1,024 and 16,384 rounds was compared with the event map run one event at a time (events 78, 151,
1,642 and 24,665): the same n (mod 10^9 + 7), the same number of bits.

In the first 16,384 rounds the counter lost 8,260, about one in two rounds, and n gains 0.81 bits per round. At that rate the counter lasts for about
2.6·10^11 rounds and the run-out comes at about 10^(1.3·10^11) steps (heuristic). The size of n has no proved minimum speed: with the
remainders r = 0, 1 again and again in k3 and r = 0, 3 in k6, n shrinks by 3/4 a round while p settles. This is why the counter
gives a bound on the events but no tower-sized bound on the steps.

## The chance of a halt is exactly 1/9 (27 December 2026)

Let the first number n of an event `k3 n p f e` run over all numbers with 2k+1 binary digits (4^k ≤ n < 2·4^k), and keep the
counter f, the second number p and the last counter e fixed. Follow each start for k rounds of the walk above, down
to the end of its countdown. **Lean (`share`, `lean/Ending.lean`, kernel):**

* at most 1 in 9 of the starts have halted;
* at least 1 in 9, less 5/9 of the undecided ones, have halted;
* the undecided ones are at most a fraction (4f + 14)/k of all.

So for every f, p and e the share of starts that halt at the end of the countdown tends to exactly 1/9 as k grows.
`lean/EndingRun.lean` ties this to the machine (`fate_halts`). It follows that **the counters never tell how a
countdown ends** (`both_ends`): for every f, p and e the machine halts from `k3 n p f e` for some n, and for some other n
it empties the first counter without a halt.

**Why 1/9.** Two facts.

* The remainders are exact coin flips. If n = αt + β with α odd and t runs over 4^k numbers in a row, then n mod 4 takes each
  value equally often, and after a round n is again of this form with odd α, whatever p is. The one exception is k4 after k4
  (n = 6m + 2p + 21 is always odd, α = 2 mod 4), and there the two odd remainders are equally frequent (`rule_ok`).
* A form has a value that is kept on average (`val_super`), in units of 1/9:

| form with counter f | k3, a, b | k7 | k6 | k4 | halt | new large counter |
|---|---|---|---|---|---|---|
| value | 1 | 1 + 4/2^f | 1 + 2/2^f | 1 - 2/2^f | 9 | 0 |

  (f is the number of runs of 3 in the first counter.) A countdown that starts in k3 has value 1,
  so it halts with chance 1/9. In k4 with J in the table of samples f = J + 1, which gives (1 - 2^-J)/9.

A countdown can end in four ways: k7 with an empty counter halts for n = 1, 2 mod 4; for n = 0, 3 mod 4, and for k3 with an empty counter, the
machine returns to k3 with counter 2 (these second chances are counted in the 1/9); and k4 with an empty counter leads to a new
large counter (the case `new`).

This is a statement about all starting numbers, not about the one number of the real run. The present countdown starts at
`k3 131245843096 0 131245843096 103352228709`, and how it ends stays unknown. If each of the later countdowns is a fresh draw with
chance 1/9, the machine halts sooner or later (heuristic).

## Pages

- [`pages/holdouts/1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/explainer.html`](../../pages/holdouts/1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/explainer.html)
- [`pages/holdouts/1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/proof-status.html`](../../pages/holdouts/1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/lean/check.sh   # about 3 min
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/lean/check_big.sh   # 2^28 rounds, 10^65,293,406 steps, about 10 minutes
cd holdouts/1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/py
python3 halt_iff/gen.py && git diff --stat ../lean     # regenerates the Ev*.lean files (5 s); no change expected
python3 halt_iff/orbit.py orbit 62                     # the proved map from s0 through the first run-out
python3 halt_iff/orbit.py runout 30                    # run-outs of real orbit states with the counter set to 30
python3 halt_iff/orbit.py sample 40 200000             # 200,000 random run-outs (about 30 s on 4 cores)
python3 rules.py | diff - ../lean/Rules.lean && python3 halt_rule.py | diff - ../lean/HaltRule.lean
python3 runlist.py check 3e9           # run lists against the plain machine, every visit (30 s)
python3 accel.py check 1e12            # accelerated macro run against the plain macro run
python3 dforms.py 160 /tmp/df.txt && python3 runlist.py accel /tmp/df.txt     # 15 min + 2 min
python3 runlist.py events 27           # the 69 events to 10^27 steps, the run-out at events 55-59
python3 runlist.py exhaust 0 30        # what a run-out does, for 30 values of the first counter (8 min)
python3 runlist.py halt "0 3 2^9 3^21 1 3^9 1"      # a marker in front of the last counter: halts after 9126 steps
```
