# What busycoq pull requests 132 to 137 teach (8 December 2026)

Between 3 and 6 December 2026 Alex Havrilla opened six busycoq pull requests, each deciding one holdout. All six
compile here (Coq 8.20.1 on BB6 69c20cb, closed under the global context, coqchk clean; logs in
`/mnt/project-files/upstream-watch/busycoq-prs/132-137/`) and are recorded by the upstream watch
(`holdouts/external.json`). This note explains how the proofs work and what transfers to our open machines.

**Result of the transfer.** One new decision: **`1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` never halts.** It is the
table of our proved `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` started in another state, and its run joins that
proof's closed family at step 77,699,191. Lean proof: `H152969Sib.never_halts` in
[`../1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/lean/Sibling.lean`](../1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/lean/Sibling.lean)
(first version with one `native_decide` for the first 77,699,191 steps); kernel only since the same day:
`H152969Sib.never_halts_kernel` in `SibKernel.lean` there (section 6). Details in section 4.

| PR | machine | verdict | proof size | compile here |
|---|---|---|---|---|
| 132 | `1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB` | never halts | 27,935 lines | 1,023 s |
| 133 | `1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF` | never halts | 27,952 lines | 1,020 s |
| 134 | `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF` | never halts | 28,034 lines | 1,015 s |
| 135 | `1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF` | never halts | 28,045 lines | 763 s |
| 136 | `1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB` | halts | 7,840 lines | 131 s |
| 137 | `1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE` | halts | 10,567 lines | 95 s |

## 1. PRs 132 to 135: one engine, `Word199`

### Why one engine covers four machines

The four files share their first 26,300 lines byte for byte. Only the last 1,600 lines mention a machine, and there
are only two machine tables in them:

- `tm199` is PR 132's machine itself.
- PR 133's machine is `tm199` with its states renamed (A, B, C, D, E, F to C, D, A, B, F, E), so its run from blank
  tape is `tm199`'s run from state C. This is our `related.json` "same table" pair.
- `tm258r` differs from `tm199` only in where the three "read 1, write 1, move left" transitions of C, D and F go:
  `tm199` chains C → D → F → B, `tm258r` chains C → F → D → B. Over a block `111` entered in C both end in B after
  three cells. PRs 134 and 135 are renamed copies of `tm258r`, started in its states C and D. Our `related.json`
  already had 133 and 134 as "same run", which is why one word-level system serves both tables.

So the four holdouts are really one dynamical system, and the engine is written for that system, not for a machine.

### The objects

- **Words.** The tape at the start of an *era* is `0^∞ u B> 0^∞` read from the head outwards: a list `u` over three
  words, `V = 1110`, `K = 000`, `Q = 111`. A list is canonical when it ends without trailing `K` and never has `V`
  before `K` or at the very end (`noVKB`, `canonEnd`).
- **The era map `step199Fn : list Word199 → option (list Word199)`.** One era is one pass of the head through the
  list. It is a *sequential transducer with one counter*: the head carries a mode (15 modes, such as `M_A4`,
  `M_BB_B2_CD`) and a natural number `k`. At each word it looks at the word and at a 3-word lookahead of the rest
  (a 22-state DFA, `dfaRun199`), picks one of 54 *tiles* (`pickTile199`), emits one word, and updates the mode and
  `k` by an affine rule (`4k + 1`, `k/2`, `2k − 2`, ... with parity tests). Some tiles also add a number into the
  unread part of the list as a binary number (`evalW1`: `K` is a 0 digit, `Q` a 1 digit, and `V` scales the next
  digits by 2 or 4). The era ends when the mode is `DONE` with `k = 0`.
- **The invariant `good199B`.** A list is good when it is canonical, it starts with at least 7 `V`s (the *clock*:
  `mv` = number of leading `V`s), the numeric value of the rest (`gp_u`, a weighted binary reading) is below
  `48·64·4^mv` (or `180·64·4^mv` with a leading `Q`), and the era map is defined on it.
- **Proof.** Blank tape reaches an explicit list after a few thousand steps (`creach_plus`), two or three explicit eras
  later the list is good (`vm_compute`), and `inv199_nonhalt`: every good list has a defined era map, the era is a
  real run of the machine of at least one step, and its result is good again. Preservation is the bulk of the 26,000
  lines: 53 tiles are checked against the machine by symbolic segment runs (`segRLs`, `prove_segRLs_c` on the
  mirrored machine `mtm`), and the numeric cap by tables of linear inequalities (`gp_dqT0` ... `gp_dqT6`, `lin_le`)
  covering every (mode, word, DFA state, parity of `k`) case.

In words: the clock grows by one `V` per era, while everything the transducer writes behind it stays below a
constant times `4^clock`. That domination is what our pages could not establish. Our page for PR 132's machine
proved the clock ("tick k applies P 2^k times whenever the trips return") and followed the run to 6·10^187 steps,
but had no closed description of P or of what happens at a phase end. Havrilla's era map folds all 2^k trips of a
tick into one pass by turning repeated trips into binary additions (`evalW1`), and the phase ends become ordinary
tiles.

### What transfers

The engine itself is specific to this table (its tiles are runs of `tm199`). What transfers is the template:

1. read the tape at era starts as a list over a few short words;
2. write the era as a left-to-right transducer with a small mode set, one counter with affine updates, and a
   "add a number into the rest" subroutine;
3. look for an invariant of the form *regular language ∧ numeric value of the tail < C · base^(clock length)*;
4. check preservation by finite tables (one row per mode, word and lookahead class).

Candidates are our "clock and word map" family, which PR 132's machine belongs to. Six of them are open:
`1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` (block grows by 4),
`1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` (by 4), `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` (by 3),
`1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`, `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` and
`1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` (by 2). For each, the clock is already proved in Lean here; the missing
pieces are steps 1 to 3. A cheap first test: at every tick, record the clock length and the length (or binary value)
of the word beside it, and see whether the word stays below a fixed multiple of base^clock. Our own G12 family 3 work
on `1RB1LE_1RC1LD_...` (PR 134's machine) had reached step 2 for that machine (a mixed-radix reading of the middle);
the PR shows the third step was within reach.

Our tools already contain the search side of step 3: `ARMC` and the closed-set tools find regular invariants, but
none of them carries a numeric bound. Adding one linear counter (the clock) and a bound on a weighted binary value
would make them able to find invariants like `good199B`.

## 2. PR 136: a halt proved without the step count

`1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB` halts. Our page had no halt in 2.3·10^16 steps (exact accelerated run)
and described a left counter whose gaps double and a window that drifts through a word W.

- **Encoding.** After 58,032 explicit steps the tape is a *left counter* (w cells, each `010` or `000`, a binary
  number v), then the head, then a list of 2-bit blocks `B0`..`B3`. A run of `B2`/`B3` blocks is a binary number x of
  `len` bits ("mode A").
- **The bounce map `stepA`.** One bounce of the head through mode A adds a constant depending on the low bits of x:
  `x + 6` if x ≡ 3 (mod 4), `x + 22` if x ≡ 5 (mod 8), `x + 2^(a+5) + 38` or `x + 2^(r+7) + 102` with a and r counts of
  trailing zeros or ones further up, and so on (`modeA_arith_bounce`, proved for every len and x). Each bounce adds 1
  to the left counter. An epoch iterates `stepA` until it fails (`iterModeA`) and adds the number of bounces to the
  counter (`advanceLC`).
- **Iterating `stepA` up to 2^368 times.** The certificate lists 202 *jumps* `(len, x0, M, x', b, …)`: iterating
  `stepA` from `x0` on `len` bits ends at `x'` after a number of bounces congruent to `b` mod `2^M`. They are checked
  by a dynamic programme over residues (`checkPartA`): `stepA`'s effect on the low K bits depends only on those bits
  and a carry, so iteration tables for K = 9 are lifted to larger K level by level (`Tree462` tables, `stepTbl`,
  `splitLiftUps`), a hashlife on binary digits. The largest jump has len = 368.
- **The counter modulo 2^M.** The run never needs the left counter exactly. The counter is eaten from its low end, one
  bit per left-end visit (`abzBlockStep` reads `v mod 2` and continues with `v / 2`), so only as many low bits matter
  as visits remain before the halt. The proof tracks the counter exactly at first (`a_ex`, M = 140) and then only mod
  `2^M`, with M falling as bits are consumed (140, …, 24, 16, …, 2, 1 along the jump list). This is why the PR gives no
  halting time: the step count is never computed.
- **Part B.** A run-length simulator over these objects, `runPowB` with k = 16 (2^16 macro steps), consuming the jump
  list in order, ends in `None`, a proved halt (`partB_end_sound`, `canHalt_to_halts`).

**What transfers.** (1) Bit-local additive maps can be iterated astronomically often by residue tables lifted from
K bits to 2K bits; our odometer and nested-counter machines with "add a constant depending on trailing bits" rules
are the natural users. (2) For halting candidates, a counter that is consumed from its low end needs to be tracked
only modulo 2^(bits still to be read). Our exact accelerators stop when numbers get too large to store; the halt-hunt
machines (`halt-hunt-ranking-nov26.md`) with binary counters read bit by bit could continue past that point with
this bookkeeping.

## 3. PR 137: a halt proved inside another start's machine

`1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE` halts. Our page had no halt in 1.41·10^116 steps.

- **The anchor machine.** The proof never simulates this machine. Its first step lands on a configuration of
  `tm766`, which is `1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE` (renamed and mirrored, `conj181`). That is our own
  decided machine 172044, which halts after 8.53·10^131 steps (Lean and Coq proofs here). So the two starts of this table both halt, and the PR reuses the anchor's encoding.
- **Tokens.** Both tape halves are stacks of tokens with binary-number counts: `LPair z o c` / `RPair z o c` (the
  word `0^z 1^(o+1)` repeated c + 1 times) and `LMid p c` / `RMid p c` (long words `(001)^(2p+2) 01101`,
  `(011)^(2p+3) 01`). Macro steps (`stepBase`) and "super-accelerators" (carry ripple, tower, odometer) move whole
  sweeps; a binary-exponent runner (`runBits`) checks segments between 10 explicit checkpoints.
- **The causal cone.** At the last checkpoint the left stack holds entries with counts like `0x2e57fc9411`. The proof
  does not simulate them. It splits the stack into a visible lower part and a hidden upper part `l_H`, and lists a
  *schedule* of about 100 operations the head will ask of `l_H` (`S_u0`, `S_uc`, batches repeated up to 1,974,238
  times). `checkSchedHalt` runs the visible part against the schedule to the halt. Separately, `SafeM M` says the
  hidden part answers every operation correctly within a budget M; it is proved for `l_H` with
  M = 2 + cost(schedule) by a strong induction over an 8-token weight system (`MasterInv`, layers 1 to 13).
- So the halt is shown by exact simulation of what the head can see, plus a potential argument that the part it
  cannot see behaves as scheduled.

**What transfers.** (1) *Prove one start inside another start's proof.* We tried this pattern before
(`followup/invariant-transfer.md`, 26 November) but without decided siblings that carried a closed family. It is
what decided `1RB0RE_1LC1RD_...` today (section 4). (2) *Cones*: a halting run whose deep tape is consulted only
through a few kinds of request can be proved without simulating the deep tape, if each request kind has a proved
answer and a cost. This fits our halt candidates with huge stacks of identical blocks.

## 4. Transfer screen: same table, another start

Every same-table group of `related.json` with one decided and one open member:

| open machine | decided sibling | sibling's verdict | outcome |
|---|---|---|---|
| `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` | `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` | never halts, closed family `Fam` (kernel) | **decided: never halts** |
| `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE`, `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` | `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` | halts | no transfer (a halt of one start says nothing about another; Collatz-type) |
| `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` | `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` | halts | no transfer (Collatz-type) |
| `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` | `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` | halts | no transfer (Collatz-type) |

**The new decision.** `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` is the table of `1RB0RA_1LC0LE_..._1LB---`
(proved never halting on 6 December, after the November screen) renamed A, B, C to B, C, A and mirrored, so its run
is that table's run from blank tape in state B. That run does the same things as the run from A (clean phases
`y → 4y/3` behind the counter `(110)^p 1111`, the `y ≡ 1` regime with secondary bouncers), first behind levels and tape
ends that are not among the proof's 32. A scan of every sweep start (`tools/sibling-fam/`) finds the first member of
the proof's closed family `Fam` at step 77,699,191: `cfg 2 (lv 0 3912 (encs [(2, 6)] (tl 9)))`, with p = 2,
y = 3,912, one big level (2, 6) and tape end 9. From there the other proof's `famStep` applies unchanged.

Lean (`Sibling.lean`, about 70 s on top of the other machine's check):

- `sib_list` / `sib_start`: 77,699,191 steps of the table from blank tape in state B reach that configuration
  (the list simulator of `TM/Fin.lean`, `native_decide`, about 60 s);
- `sib_fam`: it is in `Fam`; `never_halts_B`: with `famStep`, the run from B never halts (kernel);
- `trans_conj`, `step_mir`, `steps_mir`, `mir_blank`: the holdout's own table is the renamed mirror image
  (kernel, case by case), so `H152969Sib.never_halts : ¬ TM.Halts trans (blankCfg .A)` for the holdout's table.

`#print axioms H152969Sib.never_halts`: `propext`, `Classical.choice`, `Quot.sound` and the `native_decide` axiom
of `sib_list`. Cross-checks: the plain C simulator on the holdout's own table gives state B at the right end with the
same 11,838 cells at step 77,699,191; the scan finds the other machine's own entry at step 58,429, as its proof says.
A kernel-only version needs the 77,699,191 steps by the kernel: about 5.4 hours of `decide +kernel` at the measured
4,000 steps per second, or the other proof's `sweep` lemma for the 59.6 million steps that are plain sweeps of the
`cfg p (lv x y R)` shape plus kernel runs for the other 18.4 million.

## 5. DeepMind's transducer reductions (cryptids main 272ee41)

Not a verdict, but related to section 1: `HasTransducerReduction` (`Defs/Transducer.lean`) states that a machine's
run from blank tape is the orbit of a two-stack transducer with 2 to 8 modes and 2 to 8 tokens per side (words of
length at most 8 whose Kraft sum is below 1, so the token codes are not exhaustive), with a single halting exit, and
with bidirectional block transductions exercised on the orbit. The machine then halts exactly when the macro orbit
reaches the exit. Twelve holdouts got one (F05-family F-row variants such as `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---`,
`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_*`, `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA?RF_*`; built here, notes in
`/mnt/project-files/notes/deepmind-compile/main-272ee41/`). They are the stack-machine analogue of Havrilla's era
transducer without the counter and the numeric invariant. Turning one into a verdict needs exactly what PR 132 added:
an invariant of the macro orbit.

## 6. Follow-ups (8 December 2026, later)

### More copies of decided runs: none found

- **Same table, another start, against everything decided here.** `related.json` (all 720 renamings, both
  orientations) has, among open holdouts, exactly the four pairs of section 4; with today's decisions included
  (PRs 132 to 137) no new open–decided pair appears. The four of PRs 132 to 135 are only related to each other.
- **Same tapes / same run / slowed copies** with a decided partner: the only ones are 12 `same_tapes` pairs whose
  partner halts (a halting partner tells nothing about the open machine). No decided never-halting partner.
- **Runs from the other five start states of each open holdout** (`tools/sibling-fam/otherstart.py`, 2,440 pairs,
  10^6 steps, `cfgmatch` up to a shift): 352 pairs share configurations. Most merge within the first few steps
  (the run from state s writes 0s and walks into the holdout's own start, or the reverse); a few dozen merge later,
  up to step 221,776. None of the merged runs is, after renaming, another holdout or a decided machine of ours; as
  TNF machines they are not on the list of 608. Such a machine was removed from the list by bbchallenge's deciders or by its
  equivalence reduction, and we have no record of which, so none of these is a transfer we can use. DeepMind's
  never-halting tables were already compared with all renamings (`tools/deepmind/neighbours/screen.py`).

### The Word199 test on the clock-and-word-map machines: the word bounds the clock, not the reverse

`tools/sibling-fam/wphase.py` lists the phases (block L reset, word W) of five of the six machines (the sixth,
`1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD`, runs through its own mirror simulator and was not redone). Within a
phase the word keeps its length (±4 cells) while the clock ticks; the phase ends when the counter written in the
word overflows, and the next phase restarts from a short block with a longer word:

| machine | phase starts: word length | largest block per phase |
|---|---|---|
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | 32, 38, 43, 52, 68, 87, 96, 123, 162, 213, 283, 354 | 4, 3, 7, 13, 13, 7, 25, 37, 49, 67, 67, 75 |
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | 2, 10, 22, 40, 64, 94, 136, 192, 220 | 3, 7, 13, 19, 25, 37, 51, 23, 77 |
| `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | 5, 15, 28, 46, 72, 94, 132, 148, 198, 246 | 5, 7, 13, 21, 17, 33, 11, 45, 43, 53 |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | 53, 60, 67, 74, 91, 92, 106, 129, 161, 200, 207, 251 | 19, 19, 19, 19, 16, 25, 34, 30, 55, 55, 55, 58 |
| `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | 182 to 226 by 4 (one tick each), then 226 | 1, ..., 1, then 153 |
| PR 132's `1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB` (for comparison) | 27, 60, 101 | 34, 82, 109 |

(Runs to 10^12 or 10^13 steps.) In all of them the largest block stays below about a third of the word length: the
word is the counter and caps the clock. That is the opposite of `good199B`, where the leading clock grows by one
`V` per era and bounds the numeric value of the rest. On PR 132's machine too our "phases" end, but the next phase
starts with a large block (10, then 52), which is what lets Havrilla's era (one pass through the list) keep a clock
that only grows. For the three machines whose block resets to 1^1 at every phase end, the clock does not survive a
phase end, so an invariant of the `good199B` shape (a growing clock bounding the rest) cannot hold at era starts.
The template still applies one level up: the era would be a whole phase, the transducer the phase map
W ↦ W' (a binary counter in W run to overflow, then the phase-end rewrite), and the invariant a regular language
for the words at phase starts with a bound on how the length grows. That is a new project per machine, not a
reuse of `Word199`.

### Kernel-only proof of the new decision

`tools/sibling-fam/plan.py` splits the 77,699,191 steps: 19 clean phases (59,347,692 steps) go by the sweep lemma
`phase` of `Macro.lean` (`phase_lc` in `lean/SibKBase.lean`); the other 18,351,499 steps are 90 files of
at most 250,000 steps (`SibK000.lean` ... `SibK089.lean`), each a chain of kernel evaluations of the list simulator
of at most 40,000 steps (tapes written in runs of `110` and `100`, `rl`), all chained in `SibKernel.lean`
(`H152969Sib.never_halts_kernel`). Practical limits found on the way: one kernel evaluation keeps every
intermediate configuration (about 50 kB a step on these 12,000-cell tapes: 100,000 steps took 5 GB, 250,000 steps
ran out of memory), and long ones need `set_option maxRecDepth` raised; with 40,000-step pieces a piece takes about
16 s and 2.5 GB. The 90 files took about 2.7 hours of kernel time, run once as the long-run jobs
`1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA----kernel-c1` to `-c4`; they are checked by the anchor's `lean/check_big.sh`,
run by hand (too long for CI; about 90 s with the shared build cache), while CI's `check.sh` stops at `Sibling.lean`. `#print axioms H152969Sib.never_halts_kernel`: `propext`,
`Classical.choice`, `Quot.sound`. **The new decision is now kernel-only.**

## Next steps

1. Done: the new decision is kernel-only (section 6).
2. For the clock-and-word-map machines, the phase map W ↦ W' as a transducer (section 6: the Word199 shape itself does not fit).
3. Mod-2^M counter tracking in an exact accelerator, tried on the halt-hunt machines with bitwise-consumed counters.
