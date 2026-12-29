# 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it halts**, by a Lean proof that uses native_decide. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 58953. One of the six-state holdouts. **It halts**: proved in Lean (23 December
2026) and again in Coq (24 December, busycoq pull request 162), after a computation found the halt on 21 December; see below.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 1RC | 1RB |
| C | 1RD | 0RA |
| D | 0RE | --- |
| E | 1LF | 1LA |
| F | 1LA | 1LF |

## What it does

**Sample point**: the head in A at the left end. The tape is then a list of blocks `1^k 0` with k odd and **every 0
single**: k = 1 mod 4 in the left part, k = 1 or 3 mod 4 further right. Example at step 100,542 (each block as its k):

    9 1 5 1 1 1 9 1 5 1 9 1 5 1 1 1 21 1 1 1 5 1 5 1 1 1 1 1 1 1 17 1 1 1 5 1 1 1 1 1 1 1 5 7 1 3 1 5 1 5 1 5 15 ...

**Sweeps**: a bouncer. Leftward, F runs over 1s; at a 0 it fills it and A/E turn each `11` into `01` until the next 0.
Rightward, B runs over 1s and A/B/C turn `0101` into `1110`. Each sweep rewrites the blocks from their neighbours,
like one step of a cellular automaton: the space-time diagram is full of nested (Sierpinski-like) triangles. Most
sweeps turn back inside the left part; the right part stays frozen until a rare deep sweep reaches the right end (steps
1.9·10^6, 6.4·10^6, 1.9·10^7, 6.1·10^7, 1.9·10^8, 5.8·10^8: about 3.1 times apart, the logarithmic side). The depth of
the sweeps behaves like the carries of a counter. No exact macro rule is known: the block values look chaotic.

**Halting**: D on a 1 is the only halt; D comes only from C on a 0, C only from B on a 0. So it halts iff B meets
`0 0 1`: a double zero inside the tape. In 10^9 steps B read a 0 followed by another 0 only 42 times, all at the blank
right end; the closest call was `B> 0 1 0 0` (6 times).

## Status

**Halts** (Lean theorem `halts : HaltsFromBlank`, 23 December 2026; kernel-checked lemmas and 17 statements evaluated by
compiled Lean code, section "The halt as a Lean theorem" below). First found by computation on 21 December 2026: Lean
reduces the machine to one list question, it halts only if the list machine `astep`
fails from step 48 (`lean/Start.lean`). It does fail, at list step 245,194,932, and the tape of that list state halts
6,630,055,723 steps later (section "The list program fails" below).

- **Lean, kernel** (`lean/Rules.lean`, from `py/rules.py`): `b_run`, `f_run`, `e_run`, `a_run` (the sweep rules),
  `halt_shape` (`B> 0 0 1` reaches D on a 1 in 2 steps), `halt_after_shape`. `lean/Blank.lean`: no halt in 10^7 steps.
- **Trusted**: no halt in 10^9 steps (triage); the double-zero count (`c/nbhd.c`). Twin: the right-end tapes are identical to those of
  1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA, which takes 1.5 times as many steps (`c/tok.c`, observed).
- **Heuristic**: the sweep picture, frozen right part, deep sweeps 3.1 times apart (`c/samples.c`).
- **Computed, negative**: `bbtools.ctl` K = 2..6 closes but allows halts (its right automaton doubles with K); n-gram
  CPS widths 3..7 fail.

**The near-end orbit finds this halt (23 December 2026).** The README of `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` ("The near end runs on its own", `c/nearend.cpp`) follows only the nearest 2,500 letters of the zone. From this start (`START=E`) it stops at the same epoch with the same failure and the same 96 near letters as the exact run, and the real table run on that near end halts in state B, 21 cells left of the right end, for every far part tried. The same near end is predicted for `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` at a zone of about 2·10^18 letters (unconfirmed).

## The list program fails (21 December 2026)

**Result.** Run exactly from the start of `lean/Start.lean` (`EO [b,a,b,a,a,a]`, p = 1), `astep` returns none at list
step 245,194,932 (counted as `c/startlist.cpp` counts): "even bounce blocked by far part". E read the last 1 at list
step 245,194,928 with no crossing and a zone of 184,168,219 letters (nearest letters `1010001010100010`); the zone
became the far part of a crossing and the fourth bounce of that crossing is an even bounce that the far part blocks.
On the way: 135,803,200 plain turns, 109,391,693 crossing turns, 39 times E on the last 1, the last dangerous crossing
start at list step 52,826. Epochs end at list steps ..., 887,530, 1,555,356, 2,729,832, 4,790,585, 8,406,094, 14,748,926,
25,877,469, 45,402,993, 79,644,783, 139,738,814 and 245,194,928, about 1.75 times apart.

The tape `cfg` of the last list state (about 7.4·10^8 cells), run with the plain simulator (`c/halt.cpp`), halts after
6,630,055,723 steps, on D reading a 1 (the Pascal table's B), with **322,296,372 ones** on the tape. There is no break
(D with a 1 in one of the two cells ahead) before that. From blank tape that is 38,327,816,444,997,519 transitions in all, and the halting step is number
38,327,816,444,997,520 (exact count, 23 December; section below).

What it rests on: the Lean simulation of the list program (each list step is a stretch of the machine's run:
`lean/Start.lean` and the ported list files), the computed orbit, and the final direct run. The halt is not a Lean or
Coq certificate. Both computations were redone independently on 23 December (next section).

**How (`c/jump.cpp`): block jumps.** Store the zone far end first. Away from the near end a plain bounce maps it to
`Z' = x^2 Z/(1+x^2) + b·x/(1+x^2)` over GF(2), with `b` = 1 xor the zone's parity: even and odd positions never mix,
the even class gets no constant, and a sweep can stop at position k only where `Z'[k] = Z'[k+1] = 1`. So if the even
class is zero below an even cut `a` it stays zero there, no bounce stops below `a`, and the odd class `U` (q < a/2)
runs `U -> b/(1+y) + yU/(1+y)`. Above `a` (the window) the bounce needs from below only the parity `S_j` of `U_j`:

    S_j = XOR_{e subset of Q-1-j} V[e]  xor  XOR_{i<j, (j-i) subset of a/2} b_i,     V[e] = XOR_t U_0[a/2 - Q + e - tQ]

(Lucas' theorem; `Q = 2^LB` bounds the block). A block costs one pass to build `V`, a subset-sum transform of size Q,
the window's bounces with the exact bit-parallel code of `c/startlist.cpp`, and one pass to rebuild
`U_J = y^J U_0/(1+y)^J` + a part of period Q. In a crossing the far part is the bulk (it is swept only on even
bounces, with b = its parity) and the near part plus the near end of the far part are the window. Any bounce that
leaves these shapes is done by the exact step. About 1,000 times faster than the plain list program at these sizes.

**Checks.** `./jump test` compares the full state with the plain program after every block: 10^6 list steps from
starts A, D and E. Same full state as the exact run at list step 65,124,403 of start D (the long-run job of
1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB), and after 20,000 exact steps from this orbit's list steps 1.5·10^8
(a crossing) and 2.32·10^8 (a plain phase). Runs with LB = 10, 12, 13 and different margins reach the byte-identical
failing state.

**The slow twin** 1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA: the first break of this run is this halt (`D> 1`), where
the twin (on the same tape, `sim_at_D`) writes 0 and goes on (`break_one`). Run on from there it does not halt in
3·10^10 steps, so the twin stays open.

    g++ -O3 -march=native -fopenmp -o jump c/jump.cpp && START=E LB=12 ./jump run 245194932 E.bin   # ~20 min
    g++ -O3 -march=native -o halt c/halt.cpp && ./halt E.bin 10000000000
    TWIN=1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA H2=30000000000 ./halt E.bin 10000000000

## The halt checked a second way (23 December 2026)

**Result.** Everything in the section above reproduces, with programs that share no code with `c/jump.cpp`:

- **The last stretch.** `c/replay.cpp` builds the tape of `cfg` of the failing list state from the Lean definition
  (`lit.h`: `cfg`, `astep` and their parts written out literally) and runs this machine's own table
  `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`. It halts after 6,630,055,723 transitions, in D reading a 1, with
  322,296,372 ones on the tape, and D never has a 1 in the two cells ahead before that (no break). The literal
  `astep` returns none on that state: the right sweep over the far part (184,168,205 letters) of an even crossing
  bounce reaches its near end in state E.
- **The 245,194,932 list steps.** `c/pv.cpp` runs the list program bounce by bounce with no closed form for many
  bounces (no Lucas theorem, no power series). A sweep of the far list is `Z'[0] = 0`, `Z'[k+1] = Z'[k] xor q[k]`,
  `q[k] = c xor Z[0] xor ... xor Z[k-1]`, with `c` one bit made from the far list's parity; it is causal from the far
  end. So for a block of about 1,000 list steps the program first runs the last few hundred letters, the near part
  and the frozen word literally, taking each sweep's parity from a hint file, and then takes the rest of the far
  list through the same sweeps in cache-sized pieces, which gives the true parity before each sweep. Every hinted
  parity is checked against it (184,132,481 checks, none failed), so a wrong hint can only stop the program. The hints
  (one bit per list step) are written by `c/jump.cpp` with `HINT=file`. Run in 34 segments between checkpoints of
  `c/jump.cpp` (7.8 core-hours): at the end of every segment the state is identical to the block-jump
  program's, up to the failing state itself (`data/pv_segments.txt`).
- **Exact step count.** `c/pv.cpp` also counts the machine steps of every list step. From the first right turn
  (step 48) to the failing list state that is 38,327,809,814,941,748 steps, so the machine makes
  **38,327,816,444,997,519 transitions from blank tape** (about 3.832·10^16) and the halting step is number 38,327,816,444,997,520.
  The earlier figure of 8·10^16 was a rough estimate.
- **Lean, kernel** (`lean/HaltCert.lean`): `arun_steps_fin` (a finite run of the list program is a run of the
  machine) and `halts_of_list_run`: if `arun k (EO [b,a,b,a,a,a] none true) = some S` and the machine halts from
  `cfg S`, it halts from blank tape. The two hypotheses are exactly the two computations above.

**What this is and is not.** The decision still rests on computation: two programs for each half, agreeing, and a
kernel-checked statement of what the two halves must show. It is not a Lean or Coq certificate of the computations
themselves. (Later the same day the two computations were redone inside Lean, next section.)

**Checks of `c/pv.cpp`** (`./pv selftest 20000`): the sweeps below the cut against their bit-by-bit definition;
328,145 random list states stepped as the literal `astep` does (and 71,855 on which both return none); for 81,998 of
them the raw machine run from `cfg a` for the counted number of steps is exactly at `cfg (astep a)`; 20,000 list steps
of the real orbit against the literal `astep`; the machine from blank tape is at `cfg` of list state 3,000 after
exactly 48 + 5,875,837 steps. The first 3·10^6 list steps were also run with four different block sizes and margins,
with the same result.

    g++ -O3 -march=native -o pv c/pv.cpp && ./pv selftest 20000
    g++ -O3 -march=native -fopenmp -o jump c/jump.cpp && START=E LB=12 HINT=h.bin ./jump run 245194932 E.bin
    PV_STEPS=1024 PV_MT=128 PV_MX=4096 CK=pv.ck EXPECT=E.bin ./pv run E 245194932 h.bin     # about 8 core-hours
    PV_STEPS=1 ./pv run E.bin 245194933        # astep returns none
    g++ -O2 -o replay c/replay.cpp && ./replay E.bin 20000000000

## The halt as a Lean theorem (23 December 2026)

**Result.** `theorem halts : HaltsFromBlank` for 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF, accepted by Lean. Every
reasoning step is checked by the kernel; the only other ingredient is `native_decide` on 17 closed Boolean
statements, that is, compiled Lean code evaluating Lean functions whose meaning is proved (axioms: `propext`,
`Classical.choice`, `Quot.sound` and one `native_decide` axiom per evaluated statement). No C++ result is trusted:
the C++ programs only supply hints and the expected states, and a wrong hint or state makes an evaluation fail.

- **The list run in 16 segments.** `segRun P N H H2 ps` (`lean/Seg.lean`) runs `N` steps of the list program
  `astep` on a packed state: the last few hundred letters of the far list, the near part and part of the frozen word
  as lists, the rest of the far list (every other letter is `a` there) and of the frozen word as two big numbers.
  `segRun_sound`: its result is the state after `N` steps of `arun`, up to moving leading `a`s of a crossing's far
  part to the near part, which does not change the tape (`cfg_nf`). The far part is taken through `J` sweeps at
  once by one checked equation over GF(2): for the sweep constants `c`, `(1+y)^J Y = y^J u + C(c)` modulo
  `y^(m+J)` pins the new far part `Y` (`bulk_blockG`, `lean/Bits.lean`; the candidate `Y = (y^J u + C)(1+y)^(2^T-J)`
  is not trusted). The parities the short part needs come from two hint streams (one bit per list step each, from
  `c/jump.cpp` and `c/pv.cpp`), and every hinted parity is compared with the true one before a block counts.
  The 16 theorems `seg_A : segRun par (B - A) H_A H2_A B_A = some B_B` cover list steps 0 to 245,194,932 (15 segments
  of 15,728,640 list steps and one of 9,265,332); the boundary states `B_X` are literals of up to 23 MB, read from
  files by a small elaborator (`lean/CertLit.lean`). Each took 19 to 47 minutes of compiled evaluation
  (8.3 core-hours in all, four at a time).
- **The last stretch** (`lean/Tail.lean`). At list step 245,194,932 the even crossing bounce is blocked: the right
  sweep over the far part comes back to the lone 1 in state A. From there the machine makes nine more passes over
  the whole tape (A turns on a 1, left sweep from C, left end, right sweep back: `passG`, from the sweep lemmas of
  the list program), the turning point moving two cells to the right each time, and then meets D on a 1 seven cells
  left of where the stretch began. The few steps to the right of each turning point are run by a plain simulator on
  a finite list of cells (`loc`, `loc_sound`). `tail_halts : firstRun ps = true -> Halts (cfg (absP ps))`, and
  `firstRun B_245194932 = true` is the 17th evaluated statement (8 seconds).
- **Assembly** (`Final.lean`, written by `cert/gen.py`; a copy is `data/cert/Final.lean`): the segments chain by `Reach.trans`, and
  `halts_of_chain` (`lean/Chain.lean`) with `halts_of_list_run` gives the theorem. Log: `data/cert_final.log`;
  per segment: `data/cert_segments.txt` (duration and the sha256 of each module text and hint file).

**What it rests on.** The Lean kernel for all lemmas (`lean/check.sh`), and the Lean compiler for the 17 evaluations
(level "native", as for the 10^7-step run of `lean/Blank.lean`). The boundary states and hints are not in the
repository (about 0.4 GB); they are recomputed by the commands below, and the theorems are about the regenerated
files, whose sha256 sums are in the logs.

**To check** (about 20 core-hours, 5 hours on 4 cores; `cert/job.sh` is also the program of the four `longrun` jobs):

    . /etc/profile.d/lean.sh
    holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/cert/stage.sh /tmp/stage && cd /tmp/stage
    for J in 0 1 2 3; do LR_CKPT=/tmp/ck$J bash job.sh $J & done; wait      # work folder /home/user/certwork
    cert/final.sh /home/user/certwork /tmp/ck0 /tmp/ck1 /tmp/ck2 /tmp/ck3    # from the machine's folder

## The halt in Coq (24 December 2026)

A second proof, `halt : halts tm c0` on busycoq's definitions: `verify/Halt_1RB0LE_1RC1RB.v`, 2,582 lines, submitted as
[busycoq pull request 162](https://github.com/ccz181078/busycoq/pull/162) (merged into BB6 on 28 December; the file described here is
the one at commit `9811956`). It uses the same reduction to the list program, proved again in Coq, but evaluates it differently:

- **No data files.** The far part of the zone is two rows of 32-letter `Uint63` words. `2^t` sweeps are one running XOR with delay
  `2^t` (`flushW_spec`), so sweeps are put off and done in blocks. The window near the head needs only the parity of each row before
  each sweep; an untrusted function in the file predicts these parities, and each is checked when the block is done.
- **One evaluation** of the 245,194,932 list steps and the last stretch, by `native_cast_no_check`: 7,043 s on one core, about 2 GB
  (Coq 8.20.1, BB6 at `2e09779`). Stored states, as in the Lean proof, do not work there: Coq's native compiler cannot digest them.
- **What it rests on.** Coq's kernel and native compiler, and the axioms of the primitive `Uint63` integers (`Print Assumptions halt`
  lists nothing else). The step count is not part of the proof.

**What busycoq keeps.** After the merge the maintainer replaced the file with
[`verify/Fast162.v`](https://github.com/ccz181078/busycoq/blob/88c1f482/verify/Fast162.v) (860 lines, about 14 minutes by its commit
message). It follows the machine's own transitions near the head instead of the list program; the zone is cut into blocks of
power-of-two size, and queued sweeps are passed down the blocks 32 at a time. It also ends in one `native_cast_no_check` and proves no
step count. It was compiled here with Coq 8.20.1 on 29 December in 14 minutes 12 seconds, and Print Assumptions lists only the Uint63 primitives and their specifications.

## Pascal's triangle (21 November 2026)

This is the table of [`1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`](../1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/README.md) with the states renamed A→C, B→D, C→E, D→F, E→A, F→B, so that
machine's Lean results hold here: one bounce maps the zone (a word in `u = 1110`, `v = 1111`) to the next row of
Pascal's triangle mod 2, the rows have a closed form by Lucas' theorem, and a right turn at a frozen block of odd length
followed by `0 1` halts (`bounce`, `closed_form`, `halts_of_odd` in `lean/Pascal.lean` and `lean/Lucas.lean`, written
from the other machine's files by its `py/port_pascal.py`; in this machine's names the right turn is in A, the left
sweep in E/F and the right sweep in B). In 10^9 steps of this run every right turn in A has a word in the 2-cell
letters `11` and `01` right of the head (`c/twoletter.c` there, start state E of that table), so that never happens
(observed). See the other machine's README for what the halting question reduces to.

## The holdout as a question about lists (22 November 2026)

The rest of the other machine's Lean reduction also holds here with the states renamed: `lean/Absorb.lean`,
`Wall.lean`, `Crossing.lean`, `End.lean` and `Race.lean` are written from its files by `py/port_list.py` (state names in
their prose are the other machine's; a right turn is A here, E there). So every right turn of this run is a state of
the list machine `astep` (`T`, `T2`, or A on the last 1), each list step is at least one machine step (`astep_sim`), a
clean far part never blocks a crossing (`far_even`), and a frozen word with a witness rules out both failure cases
(`astep_T2_witness`).

Only the start is this machine's own (`lean/Start.lean`, kernel):

* `start`: the first right turn from blank tape is at step 48, A on the last 1, zone `b a b a a a` (nearest letter
  first), prefix 1. Tape: `1 11 11 11 10 11 10 | 1`.
* `not_halts_of_arun`: if `arun k (.EO [true, false, true, false, false, false] none true)` is defined for every `k`,
  the machine never halts from blank tape.

So the holdout is the same list question as the other machine's, from a different start state. Any result there that
is stated for every list state in some class (an invariant closed under `astep`) holds here too; a proof of
non-halting needs such an invariant that also contains this start.

Observed (`py/listrun.py`, which runs the other machine's `py/listmachine.py` and `py/race.py` from this start):

* `lockstep 2e8`: the list machine agrees with the real machine at all 17,546 right turns of the first 2·10^8 steps
  (9,414 `T`, 8,113 `T2`, 19 `EO`).
* `run 40000` (about 30 minutes): 40,000 list steps without failing (16,600 `T`, 23,381 `T2`, 19 `EO`), every far part
  clean, zones up to 22,714 letters.
* `race 40000`: 2,878 crossing turns with blank end, 2,874 with a witness. The other 4 are each the first bounce after
  A reads the last 1 during a crossing (list steps 19, 875, 1,646, 5,335), with frozen word `0`; the list machine gets
  past them. That is the same pattern as the other machine.

**The windows (`lean/Window.lean`, ported).** The other machine's `window_W3` holds here: for every prefix and every
clean far part, `EO (b a b a^6)` with a far part does not fail for 2 list steps and reaches a `Safe` state (the crossing
is over, or the frozen word has a witness and the far part is clean). All 4 witness-less turns above come right after
such an `EO` turn: at list steps 18, 874, 1,645 and 5,334 the near part is exactly `b a b a^6` and the far part is clean
(observed). So in the first 40,000 list steps every crossing turn with blank end is covered by a Lean lemma about
whole families of states. What stays open is the same as there: that witnesses never run out later in a crossing,
which depends on the far parts the growing phase builds (`eo_W1_fails`: the near part alone is not enough).

## The slow twin follows this run (9 December 2026)

[1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA](../1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/README.md) is the slow Pascal twin table started in the same state, and its folder now proves the tie
in Lean (`lean/TwinE.lean`, `JointE.lean`, `NoBreakE.lean` there): it is a slowed copy of this run up to the first
break (this machine in D with a 1 in one of the two cells ahead), one of the two halts iff a break comes, and this
machine's `not_halts_of_arun` hypothesis rules out every break. So the list statement of `lean/Start.lean` settles
both machines.

## Notes for later

- The natural conjecture is "every 0 inside the tape stays single". It would prove non-halting. It is not a regular
  invariant at window size 6; it may need the block values mod 4 (left part 1 mod 4) and the counter-like depth.
- Find the exact one-sweep map on the list of block values (a CA rule on k mod 4?).

## Reproduce

```sh
gcc -O2 -o samples holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/samples.c && ./samples 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF 200000 A L 100000 3
gcc -O2 -o nbhd holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/nbhd.c && ./nbhd 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF 1000000000 B 0
python3 holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/py/rules.py > holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/lean/Rules.lean
python3 holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/py/port_list.py
python3 holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/py/listrun.py run 40000
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 4 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: B with 0 under the head, 0 right, 1 two right.


<!-- wiki-family 2026-12-03 -->
## The six list orbits of the Wiki clusters (3 December 2026)

Every machine of the two Wiki clusters (the Pascal table `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` and its slow twin table `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF`, each
started in several states) follows the Pascal machine's list program `astep` (`lean/End.lean` there) from one of
six starts. `holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/startlist.cpp` is that machine's bit-parallel `c/bitlist.cpp` with the start as a parameter; it
matches the byte version state for state for 20,000 list steps from each start (`verify`), and `tmfind`/`tmcheck` run
the plain table from blank tape and check that the configuration of every list state occurs in the run, in order:

| table, start state | holdout | first right turn (step) | list start `EO W none p` | list states matched (machine steps) |
|---|---|---:|---|---:|
| Pascal, A | `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` | 12 | `b a`, 1 | 44,873 (10^9) |
| Pascal, C (mirror) | `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` | 26 | `b a b a`, 1 | 44,920 (10^9) |
| Pascal, D (mirror) | `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` | 46 | `b a b a a a`, 0 | 42,477 (10^9) |
| Pascal, E | `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | 48 | `b a b a a a`, 1 | 45,969 (10^9) |
| Pascal, F | `1RB1RA_1RC0RF_0RD---_1LE1LF_1LF1LE_1RA0LD` (halts) | 11 | `b a`, 0 | the list program fails after 5,127 states ("even bounce blocked by far part", step 17,619,323); the machine halts at 17,825,053 |
| twin, A | `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` | 14 | `b a`, 1 (= Pascal A) | 33,878 (10^9) |
| twin, B | `1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD` | 29 | `b a b a`, 1 (= Pascal C) | 33,839 (10^9) |
| twin, C (mirror) | `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD` | 28 | `b a b a`, 0 (its own) | 37,666 (10^9) |
| twin, E | `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA` | 60 | `b a b a a a`, 1 (= Pascal E) | 32,425 (10^9) |
| twin, F | `1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE` | 11 | `b a`, 0 (= Pascal F) until list state 5,127; then a new start | 5,127, then from step 26,845,278 another 28,672 (10^9) |

(The twin table's run is compared in its state E, which `Twin.lean`'s `Sim` pairs with the Pascal machine's E on an
identical tape.) So the Wiki's "same behaviour from every start state" (and DeepMind's "E1 sibling" labels) is
literally true at the level of the list program, but it is **not an equivalence**: the six list orbits are different.
`hashes` over the first 3·10^5 list states of the six starts (`A`, `C`, `D`, `E`, `baba:0`, the twin-F restart) finds
no state in common between any two. Each machine is its own run of the same list program, and one non-halting
argument covers the cluster only if it is an invariant closed under `astep` that contains all six starts.
(`Twin.lean`'s `sim_step` is about the tables, not the start, so each twin-table machine follows its Pascal partner
up to the first *break*; only for start A is it proved, `NoBreak.lean`, that the list hypothesis rules out breaks.)

**Long run.** `/mnt/project-files/jobs/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF-pascal-list-1e8` (registered with `longrun.py`, 10^8 list steps, not run yet); `START=E ./startlist lr K` follows the checkpoint contract of `notes/long-runs.md`.

## Pages

- [`pages/holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/explainer.html`](../../pages/holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/explainer.html)
- [`pages/holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/proof-status.html`](../../pages/holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`](../1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB/README.md): rename A→B, B→C, C→D, D→E, E→F, F→A and exchange left and right; it is this table started in state F, in a mirror
- [`1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`](../1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/README.md): rename A→E, B→F, C→A, D→B, E→C, F→D; it is this table started in state C
- [`1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---`](../1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---/README.md): rename A→C, B→D, C→E, D→F, E→A, F→B and exchange left and right; it is this table started in state E, in a mirror

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA`](../1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/README.md): 4,986,200 configurations, the last at step 6,657,506 here and step 10,000,000 there

<!-- end of related machines -->
