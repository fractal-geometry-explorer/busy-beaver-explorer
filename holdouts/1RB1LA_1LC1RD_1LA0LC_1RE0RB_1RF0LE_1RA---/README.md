# 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---

Nobody knows whether this six-state, two-symbol Turing machine halts when started on a blank tape: it is one of the holdouts left open by the bbchallenge project. It belongs to a family of four holdouts that share their first four states, and works as two binary counters, one counting down in the blocks left of the head and one counting up in the gaps right of it. This page lists what is established, sorted by what each result rests on.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LA |
| B | 1LC | 1RD |
| C | 1LA | 0LC |
| D | 1RE | 0RB |
| E | 1RF | 0LE |
| F | 1RA | --- |

**Verdict.** **The question is open.** Lean now proves the counter itself: read the tape as two binary numbers, E in the odd blocks left of the head and N in the gaps right of it, and every countdown of E, for every size of E and N, runs as the counter says (`run3`, `run5`). Lean also proves that the blank-tape run enters this counter after 256 steps and runs its first countdown. The pass rules (including the halting one) are proved too. What happens between countdowns is proved too, as a map on numbers, for all rounds the run is known to use (`lean/RoundMap.lean`). When E runs out the tape is reorganised; the reorganisation leaves *defects* on the right (gaps of an irregular size, blocks of two 1s), and the machine halts only if such defects meet in one particular way. No invariant excluding this is known. The round-2 accelerated simulation reaches 7.28·10^4298 steps with no halt and never more than one defect at a time. Coq now reduces the machine to the round map F of busycoq pull request 40 and proves that a halt needs an *unmarked* round (X odd, every 1 bit of X at an even position). Whether F ever reaches one is open: no invariant keeps the marker. F was iterated 10^9 rounds (exact integers, X up to 8.56 billion bits) with no halt and never fewer than 8 marker bits; from round 100 on the marker count is at least 0.294 times the round number. Each round behaves as a queue: it reads p = 2k+1 bits at the bottom of X and sets a new top bit 7k+4 above the old one, so k odd leaves a marker at the top.

**On the official list.** bbchallenge's list of 29 December 2026 writes this machine as
`1RB---_1RC---_1RD1LC_1LE1RF_1LC0LE_1RA0RD`. busycoq proves that the two halt or run forever together
(`TM93.eqv` and `TM94.eqv` in `verify/Eqv_WordPairs.v`; compiled here with Coq 8.20.1, no axioms). Checked again by running both for 3,000,000 steps: they pass through the
same 525,044 tapes in the same order. The listed machine has two undefined transitions, A1 and B1; the halting rule of the
shared model ends at B1 (run for four sizes). If it never halts, every way to fill them is settled too. If it halts, the machines with B1
filled in still have to be decided.

## What it does

One of four holdouts (1a `..._1RB0RF_0RB---`, 1b `..._1RB0RF_1RC---`, 1c `..._1RF0LE_1RA---`, 1d `..._1RF1RC_1RA---`)
that share states A–D, `1RB1LA_1LC1RD_1LA0LC_1RE0RB`. The family's scripts are in `holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/`.

At the start of a *pass* (head in state A on a 0, a block `1^m` to its right) the tape is

    0^inf 1^(2s) 0 1^(2v_1+1) 0 1^(2v_2+1) ... A>0 1^m 0^(5q_1+4) 1 0^(5q_2+4) 1 ... 0^inf

A pass eats the top block two cells at a time (A, B, C carry 1s to the left part; D runs right into the first gap):
m even: two 1s go left, the first gap shrinks by one; m odd: D crosses all gaps of the smallest size and cuts the
first larger one; m = 2, 3: the block merges with the left part (`lean/Rules.lean`, all proved for every parameter).

Read the odd blocks on the left as the binary digits of a number E (a block `1^(2v+1)` is a 1 bit followed by v zero
bits) and the gaps on the right as the digits of F. One *cycle* of passes maps (E, F) to (E − 1, F + 1) in
a + 4ν(E) + 6ν(F+1) steps (ν = 2-adic valuation; a = 54 in the commonest shape of 1a): two binary counters. When E runs
out, a *phase transition* starts a new countdown (round 2: the new E comes from the floor block, see below) (1a: phases end at 4,071,811, 8,593,882,720, ~3·10^23, ~10^42, ...).
Transitions are irregular: they can leave a long gap (a reservoir that later overflows of F eat 5 cells at a time) and
short sub-phases in other shapes.

The machine halts only when F reads a 1, and from a pass start that happens exactly when an odd pass, after the small
gaps, meets a gap one cell too short (`pass_odd_halt`). During a countdown all gaps are at least 4 long, so only a
phase transition can create the fatal gap. Whether one ever does is the open question.

### Round 2: the counter exactly, and the transitions

Read the tape at the start of a pass as two binary numbers. Left of the head, going outward, every pair of cells is one bit of *E*, lowest bit first: `1 1` is a 0 and `1 0` is a 1, down to an even block, the *floor*. Right of the head, after the top block, every group of 5 cells is one bit of *N*: `0^5` is a 0 and `0^4 1` is a 1. (So an odd block `1^(2v+1)` is v zero bits and a one bit, and a gap is a run of zero bits closed by a one bit.)

With top block `1^3` (mode 3) one pair of passes subtracts 1 from E and adds 1 to N; with `1^5` (mode 5) two pairs subtract 1 from E and add 2 to N. A pair costs a constant plus 4 steps per trailing zero of E plus 10 per trailing one of N, exactly the work of borrowing and carrying.

When E reaches 0 the floor `1^(2s)` is popped into the top block; the next pass pushes s single 1s, which is E ≈ 2^s − 1, all ones, and the mode switches between 3 and 5. N is left on the right, but the pass that cut it leaves a gap of the wrong size, a *defect*, in front of it.

Defects are worked off in a cascade of short sub-phases: a gap one cell too long collapses into a block `1^2`; a block `1^2` followed by a gap makes the next gap one too short; a gap one too short followed by a single 1 is cut and hands its defect to the next gap. Sometimes N is swallowed into the left part entirely and restarts at 0. Then a clean countdown runs again. Since the floor gains 2 cells each time E passes a power of two, the floor is about twice the bit length of the largest E so far, and phases grow fast.

The machine halts only when F reads a 1. From a pass start that happens exactly when an odd pass, after the gaps of the smallest size (`0^4 1`), meets a gap of length two (`pass_odd_halt`, proved): the D-run stops on it and F reads the 1 behind it. Regular gaps are 4 or 5 cells long (bits 1 and 0 of N), so only a transition can leave such a short gap in that place. (In 1a and 1b the analogous fatal gap has length one and must be followed by a block of two 1s; here any 1 after the gap of two is enough.)

During a countdown there are no defects at all, so a halt can only come inside a transition cascade. In the 28.5 million passes of the cascades of the accelerated run there was never more than one irregular gap at a time, and the fatal gap never appeared in front of an odd pass (the run would have stopped).

## What is established

**Proved in Lean, kernel only:**

- **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (F1); the generated statement covers every configuration. (`step_none_iff`, `lean/Blank.lean`)
- **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. (`blank_runs_kernel`, `lean/Blank.lean`)
- **The pass rules.** Six rules on symbolic tapes, for all values of their parameters and any surrounding tape: a pass on an even top block (`L 1 A>0 1^(2k+4) 0^(g+4) 1 R`), on a block of 2, on an odd block crossing j small gaps, on a block of 3, a gap of length one closing, and `pass_odd_halt`: an odd pass whose D-run meets a gap one cell too short reaches F reading a 1, the only halting transition. Proofs by `rfl` steps and crossing lemmas, written by `tools/py/bbtools/symtm.py`. (`lean/Rules.lean`, `holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/py/gen_rules.py`)
- **The counter, proved for every size.** Write E in p bits on the left (from the head outward, a 0 bit is `1 1` and a 1 bit is `1 0`, above a floor that starts with a 1) and N in n bits on the right (a 0 bit is `0^5`, a 1 bit is `0^4 1`, followed by any tape X). In mode 3 (top block `1^3`) the machine takes (E, N) to (E − k, N + k) for every k ≤ E with N + k < 2^n, in at least 26·k steps (`run3`); in mode 5 (top block `1^5`) it takes (E, N) to (E − k, N + 2k) in at least 56·k steps (`run5`). Proofs: three pass-pair rules written by `tools/py/bbtools/symtm.py`, the binary decrement and increment on bit lists, and induction on k. (`lean/Counter.lean`, generated by `holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/py/gen_counter.py`)
- **The blank-tape run enters the counter.** After 256 steps from blank tape the machine is in mode 5 with E = 35 (6 bits) and N = 1 (`init_counter`), and it then counts E down to 0, reaching N = 71 after at least 1960 further steps (`first_countdown`). (`lean/Init.lean`, generated by `holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/py/gen_init.py`)

- **The round map, from the table of the machine (27 December 2026).** Z(L, m) is the tape with `1 0` left of the head in state B, a left counter of L digits (read outwards from the head, `0 1` is 1 and `1 1` is 0) standing at 0, and the right counter at 2m (digits `1 0000` and `0 0000`). `rnd_spec`: if `rnd L m = some (L', m')`, the machine goes from Z(L, m) to Z(L', m') in more than m' - m steps, for every L and m. The blank-tape run is at Z(8, 72) after 3065 steps, and `not_halts_of_rounds`: if the rounds never stop, the machine never halts. This is F below for odd X = 2m + 1, proved without Coq, from five rules (`cyc`, `turn`, `ov`, `ov_even`, `ov_odd`). It says nothing about even X. (`lean/RoundMap.lean`)
- **No halt in the first 10^85093 steps (27 December 2026).** The kernel runs 32,768 rounds from Z(8, 72), to L = 282,677 (half a minute, about 4 GB). (`long_run`, `lean/RoundMapCheck.lean`)

**Proved in Coq (busycoq definitions):**

- **A halt needs an unmarked round (Coq).** `M1c_needs_unmarked`: `halts TM93.tm' c0` implies that some iterate of the round map F from (8, 145) is a round with X odd and `div2 X` unmarked (no 1 bit at an even position; X in base 4 uses only digits 0 and 1). F and `F_spec` are from busycoq pull request 40 by Andrew McKnight (open, pinned at 069dc1e); `F_marker`, `F_None_even` and `halt_needs_unmarked` are added here. Closed under the global context, Coq 8.20.1, busycoq BB6 branch 33209bc. (`holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/coq/SOC25_Marker.v`, `holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/coq/build.sh`)

**Proved in Lean with `native_decide`:**

- **No halt in the first 2^856,000,000 steps, more than 10^257,000,000 (27 December 2026).** The round map on a queue: the right counter is one huge number, kept as its lowest digits (at most 64) and the list of the gaps between the 1s above them. A round reads and rewrites only the low end and adds one new top digit. `loc_sound` proves that a round on the queue is a round of the map, for every state. Compiled code then runs 100,000,000 rounds from the state 32 rounds after the start (2 minutes, 4.6 GB, `lean/check_queue.sh`). (`far_queue_native`, `lean/Queue.lean`, `lean/QueueRun.lean`, with the shared `tools/lean/TM/GapQueue.lean`)
- **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. (`blank_runs_native`, `lean/Blank.lean`)

**Trusted computation (C/Python, not Lean):**

- **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 181 cells have been visited and 64 of them hold a 1. (`holdouts/triage.json`)
- **No halt in the first 2·10^10 steps.** Direct simulation with `tools/c/tmrun.c`. (`tmrun 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA--- 20000000000`)
- **No halt before 7.28·10^4298 steps.** The round-2 accelerator `py/jump2.py` (with `c/ps.c`, in the folder of 1a), run with the gap encoding of this machine (`GB=4 GP=5`) and the step constants `K3=26,4,10 K5=56,4,10`, simulates directly from pass start to pass start until the tape is a counter configuration of `lean/Counter.lean`, then jumps a whole countdown at once. Each jump is an instance of `run3`/`run5`, so its end tape is proved; only the Python reading of the tape, the step count of a jump (the fitted formula) and the direct simulation between jumps are unproved. Every jump of at most 10^8 steps was re-run by direct simulation and matched token for token. In 28 minutes on one core it made 1,664 jumps and reached step 7.28·10^4298 (E up to 14,274 bits) with no halt. (`GB=4 GP=5 K5=56,4,10 K3=26,4,10 MON=1 VAL=100000000 python3 holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/py/jump2.py 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA--- 100000 12 log.txt`)
- **Defects stay single.** In the 28.5 million passes that this run simulated directly (all the transition cascades between its jumps), the right part never held more than one gap of irregular size at a time, never more than 1 block of two or more 1s, and the left part never more than two even blocks. (`MON=1` in `holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/c/ps.c`)
- **The marker survives 10^9 rounds.** F iterated from (8, 145) for 10^9 rounds with exact integers by `c/fq.c`, which keeps X as a bit queue (a round costs time in proportion to the bits it reads and rewrites, not to the length of X; 10^9 rounds take 3 minutes). It agrees with `py/F25.py`, the transcription of F, on L and X in every one of the first 3,000 rounds from six starts (`c/check.sh`). Result: no halt, X odd in every round, L reaches 8.56 billion. From round 7 on, div2 X always has at least 8 one bits at even positions (the fewest, at round 25), and the count grows linearly: at least 36,312,853 in rounds 10^8 to 10^9 (3,630,409 from 10^7, 362,997 from 10^6); from round 100 on it is never below 0.294 times the round number (the lowest ratio at round 299). (`gcc -O2 -o fq holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/c/fq.c && ./fq 8 145 1000000000`)
- **The queue law.** For X odd, let p be the lowest odd position of a 1 bit of X (the 1 bit closing the first even gap of div2 X, where F stops). Then p = 2k+1, and the round gives L' = L + 5k + 3 (this part is plain algebra on F's definition: each odd gap g of div2 X adds 5(g+1)/2 to L and the last, even gap g adds 5g/2 + 2). Moreover X' = 2^L' + (X >> p) − V with V a correction of about 3.5p bits: X loses its p lowest bits, a short zone above them is rewritten, the rest of X moves down unchanged, and a new top bit is set 7k+4 above the old top bit. Checked in every round of the 10^9-round run except the first 3 rounds, where X is still short. So the two top bits of X' have different parities exactly when k is odd, which happened in 354,095,785 rounds (35.4%), and a marker made this way stays in X until the bottom has read up to it. The bottom read at most p = 3,035 bits in one round and never rewrote more than 10,589 bits above the bottom, while X grows by 5k+3 ≥ 3 bits each round: at round t the bottom has read about 38% of the queue, so the pushes of roughly the last 62% of rounds are still unread. (`holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/c/fq.c`)

- **Same map as its sibling, but not the same question (so far).** `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---` and `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---` run one counter model, busycoq's `SOC25Model` (`verify/Eqv_WordPairs.v`, modules TM93 and TM97, seeds `cfgL 2 3 1` and `cfgL 1 1 2`), whose rounds are the map F of busycoq PR 40 from (8, 145) and (1, 3). DeepMind's segmented reductions of the two (cryptids PR 72) also share invariant and macro rules and differ only in the start lemmas. The machines would halt together if the two orbits reached a common state. In the first 10^7 rounds of each (L up to 8.6·10^7) 1,168,673 values of L occur in both orbits, and at none of them do the states agree even in the number of 1 bits and the 64 lowest bits of X. The other pair of the family (1a/1b) runs a different model (`SOC23Model`: 3-cell right digits, a corner as the halt; DeepMind: 3 modes against 2), so the four machines do not share one map. (`python3 holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/py/seedmerge.py a.txt b.txt`, from `c/fq.c` runs with CHECK=2)

**Heuristic:**

- **What an unmarked round needs.** By the queue law, the unread part of X at round t is a row of 1 bits pushed in earlier rounds, each 7k+4 above the one before. An unmarked round needs every such gap to be even, that is, k even in every round whose push is still unread: about 0.6·t rounds in a row. Long runs with k even do occur, and they are not chance events: see the next section. The proof-status page earlier treated the rounds as independent and gave odds of about 10^-110,000,000; the lengths of the runs fall off much more slowly than that, and the odds of a halt after round 10^9 are roughly 10^-12 or less.

- **Growth shape: exp/fixed.** Left of the start, the visited part of the tape stopped growing in the second half of the run (bounded so far, or growing so slowly that no record fell in the last half). Right of the start it grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a *counter* or of a Collatz-like map whose values are written on the tape (fitted exponent 0.047). (`tools/py/bbtools/triage.py`)
- **The phase transition.** When E reaches 0 the floor block `1^(2s)` under it is popped into the top block, the next pass pushes s single 1s, and a new countdown starts with E = 2^s − 1 (s one bits; floor `1^2`) in the other mode (3 and 5 alternate); N stays on the right, but the cut leaves a gap of irregular size in front of it. Irregular gaps then act in a cascade of short sub-phases: a gap one too long (for 1a/1b; the analogous residue mod 5 for 1c/1d) collapses into a block `1^2`, a gap one too short followed by a single 1 is cut down and passes its defect on to the next gap; sometimes the whole of N is pulled to the left and N restarts at 0. The floor grows by 2 whenever E passes a power of two, so it is about twice the bit length of the largest E so far. Seen at every transition of the runs above; not proved, and no closed formula for the new (E, N) as a function of the old one is known. (`holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/py/jump2.py` (log of the tapes at each counter start))

**Open:**

- **Does it halt from blank tape?.** Not known. Coq reduces the question to the round map F: the machine halts exactly when F returns None, and that needs a round with X odd and div2 X unmarked (all 1 bits of X at even positions). Each round rewrites the low bits of X and sets one new top bit, so the marker is not obviously preserved; no invariant proving that it survives every round is known. In 10^9 rounds it never came close (at least 8 marker bits, and more than 36 million from round 10^8 on).

## Long even runs come from one number (31 December 2026)

Computed, apart from the two short arguments marked as such. The machine and its sibling `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---` stay open.

**The round on the low end.** Write X = 2m + 1. A round drops the low bits of m, subtracts a number V made from them, and puts one new 1 far above; call the first two steps G. [`py/evenruns.py`](py/evenruns.py) `rounds` compares G with
F on the first 3,000 rounds of both orbits. When V is larger than what is left below a long gap of 0s, the subtraction borrows from the 1 at the far end of the gap. The gap becomes a row of 1s, so the
next rounds see a negative integer, for as long as the row lasts.

**G on the negative integers.** `cycles 100000 5000`: every start from -1 to -100,000 ends in one of six cycles.

| cycle of | rounds | starts | k odd somewhere |
|---|---|---|---|
| -144 | 34 | 79,386 | yes |
| -260 | 2 | 16,513 | yes |
| -82 | 10 | 2,009 | yes |
| -270 | 41 | 1,370 | yes |
| -12 | 15 | 721 | yes |
| -7 | 1 | 1 | no, k = 0 |

- *-7 stays where it is* (argument). m = -7 is odd, so i = 0: it drops one bit, leaving -4, and subtracts V = 3. So k = 0 and m = -7 again. A row of n 1s above gives about n rounds with k = 0.
- *No other negative integer goes to -7* (argument). The rest before the subtraction would be V - 7. It is negative, so V < 7, and V is 3 or at least 227. V = 3 means i = 0 and rest -4, which is m = -7 itself. So the
  low part has to become -7 in the very round that borrows. (`before 1000000` finds none either.)

**All long even runs go through -7.** `RUNS=40 ./fq 8 145 200000000 0` and `./fq 1 3 200000000 0` list the runs of rounds with k even, and test whether m was -7 modulo 2^32 on the way:

| length of run, at least | 40 | 80 | 160 | 320 | 640 |
|---|---|---|---|---|---|
| runs through -7, both orbits, 4·10^8 rounds | 1,021 | 60 | 9 | 2 | 1 |

The longest are 280 rounds here and 805 for the sibling (378 and 805 in the first 10^9 rounds). The longest run that does not go through -7 has 49 rounds. Doubling the length divides the number by about 2 to 7: a power law with exponent about 2 to 3 from few data, not an exponential.

**What it means for the halt.** A halt at round t needs a run of about 0.6 t. With such a power law the sum over all t > 10^9 is about 10^-12 for exponent 2, less for 3. That is an extrapolation, but it replaces
the 10^-110,000,000 given here before, which took the rounds as independent. The mechanism feeds itself: a run of k = 0 is later read in one round as a long row of even gaps, which gives a large k and a new long gap of 0s.
A proof has to exclude that this chain ever produces a run as long as 0.6 t. A bound on even runs that does not grow with t looks unlikely to be true.

```sh
gcc -O2 -o fq holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/c/fq.c && RUNS=40 ./fq 8 145 200000000 0     # under a minute; the sibling: 1 3
python3 holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/py/evenruns.py rounds     # then: cycles 100000 5000, before 1000000
```

## Reproduce

From the repository root:

```
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/lean/check.sh
holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/lean/check_queue.sh      # the long run on the queue, 2 minutes, 4.6 GB
cd holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB--- && python3 py/gen_rules.py 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA--- H150065 | diff - ../1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/lean/Rules.lean
gcc -O2 -o holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/c/acc holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/c/acc.c && GB=4 GP=5 XEFF=0 python3 holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/py/accel.py 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA--- 200
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA--- 20000000000
sh holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/coq/build.sh /path/to/busycoq   # BB6 branch; fetches PR 40's SOC25_Iter.v; prints Closed under the global context
sh holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/c/check.sh
gcc -O2 -o fq holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/c/fq.c && ./fq 8 145 1000000000 100000000
```

## For later

Coq (SOC25_Marker.v) reduces halting to an unmarked round of F, and the queue law (`c/fq.c`) says where markers come from: a round reading p = 2k+1 bits pushes a top bit 7k+4 above the old one. Next: (a) prove the queue law in Coq (X' = 2^L' + (X >> p) − V with an explicit V, and the bound on the rewritten zone); (b) then a halt at round t needs k even in every round whose push is still unread; show that the bottom, a transducer reading the pushes, cannot produce such a run (the longest seen in 10^9 rounds: 378 rounds). The earlier plan, in the language of passes: the counter is proved (`lean/Counter.lean`), so what is left is the transitions. Next steps: (1) prove the transition events as symtm rules (floor pop, the cut that leaves a defect, the gap-collapse and defect-passing events; the event patterns need an explicit continuation after the gap or symtm stops with TouchContext); (2) define a defect-aware configuration (counter plus at most one defect, with its position and type) and try to show it is closed under a countdown followed by a cascade; if two-defect configurations are unreachable this gives non-halting with Lean, combined with `init_counter`; (3) failing that, log (E, N, defect) at each counter start from `py/jump2.py` and look for a closed form of the transition map, which would turn the question into a number-theoretic one.
