# 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA

bbchallenge id 55875. A stack machine on block counts. **Lean proves the whole round map and the halts-iff** (`lean/Orbit.lean`, 7 December 2026): the machine halts from blank tape iff the orbit of the stack map from A(103) stops, i.e. iff a run of pushes starts with a + 3 a power of two. The proved map ran 6,841,280 rounds on the GMP engine (1.87-million-bit numbers) without a halt. Earlier view: a Collatz-like map on C(e) = 0^inf 1 E> 0 (01)^e, odd e -> (3e+7)/2, even e a halving cascade.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 0LC | 1RE |
| C | --- | 1LD |
| D | 1LE | 0LB |
| E | 0RF | 0LD |
| F | 1RD | 1RA |

## Proved: the stack map and the halts-iff (7 December 2026)

Tapes at the left end (state E, head left of every 1): `A(a) = 0^inf E> 0 (10)^a 1 0^inf` and
`S(a; c1..ck) = 0^inf E> 0 (10)^a 1 1 0 [0 (10)^c1] ... [0 (10)^ck] 1 0^inf`. `lean/Orbit.lean` defines the map
`next` on these (plus a raw configuration for small shapes) and proves `halts_iff`:
`HaltsFromBlank ↔ ∃ n, orbit next (State.A 103) n = none` (kernel; axioms propext, Classical.choice, Quot.sound).

| from | condition | to | Lean |
|---|---|---|---|
| `A(0)`, `S(1; c, τ)` | | halt | `halts_a0`, `halts_s1` |
| `A(a)` | a odd | `A((3a+5)/2)` | `a_odd` |
| `A(a)` | a even ≥ 4 | `S(a/2 - 1; a/2)` | `a_even` |
| `S(a; c, τ)` | a odd ≥ 5 | `S((a-3)/2; (a-1)/2, c+2, τ)` (push; a = 3 gives `S(0; 1, c+2, τ)`) | `push`, `push_3` |
| `S(a; c1, ..., ck)` | a even ≥ 4 | the sweep `sweepF` below | `sweepF_spec` |
| anything else | a = 0 or 2 in S, empty stack, a sweep block below 7 (odd) or 4 (even) | one machine step at a time | `lands_raw` |

**The sweep** (`lean/Sweep.lean`). E packs the first block into 0111 words (`a_fwd`) and F goes right over the
stack a pair of blocks (c even, z) at a time (`fp`), leaving words `01` and `0111` behind it (`tk`). With f and t
the numbers of 01 and 0111 words so far (f = 3, t = a/2 - 1 after the first block; a pair adds z + 3 and c/2 - 1),
the pairs stop at the first odd first-of-pair block or at the end of the stack:

| where the pairs stop | end rule | phase | result |
|---|---|---|---|
| last block c = 2w + 7 (odd) | `t_odd_last` | absorb | `A(3(w + 4 + t) + f + 2)` |
| block c = 2w + 7, then v, τ | `t_odd`, `t_odd_end` | drain | `S(w + f + t + 3; v + w + t + 4, τ)` |
| last block c = 2n + 4 (even) | `t_even_last` | drain | `S(n + f + t + 2; n + t + 2)` |
| last pair c = 2n + 4, z | `t_pair_last` | absorb | `A(z + 3(n + 1 + t) + f + 6)` |

The drain phase (`bw`): B, going left, takes the words in groups `(01)^m 0111` (`G`, from `gdr_*`), each adding
m + 1 to the first run right of the head and 1 to the second; `ex` then gives the S-tape. The absorb phase (`qabs`):
E, going left, takes `01` for one and `0111` for three more `10`s at the right end (`q10`, `q1110`; the second is a
trip to the right end and back); `q_end` gives the A-tape. In the fitted notation (O = a + c1 + c3 + ..., E = c2 +
c4 + ...) these are the pop and the two sweep formulas of the section of 4 December below, now for every stack.

The blank run reaches A(103) at step 36,757 (`blank_A103`, kernel on the list simulator). The orbit is started
there because the first rounds from A(6) pass the small shapes S(2; 3) and S(2; 3, 10, 20, 40), which the map
would step raw. From A(103) on no small shape occurs in the run below.

**Run of the proved map** (`tools/sweep/maps/m_1RB0RF_0LC1RE_ZZZ1LD_1LE0LB_0RF0LD_1RD1RA.py`, the map case for case;
it raises `Stuck` where Lean would step raw). `gmp/difftest.py`: 0 mismatches. Against a direct run of the machine:
3,120 random A and S tapes (counts up to 60, stacks up to 6) give the same next tape or both halt. On the GMP engine
from A(103), 15 minutes: **6,841,280 rounds, no halt**, numbers of 1,873,174 bits at the end (each round crosses
the tape, so more than 10^563,000 machine steps). Branch counts: odd A 2,159,236; even A 1,165,463; push
1,269,141; sweep ends 907,228 / 631,081 / 450,897 / 258,234 (odd last / odd with more / even last / last pair).

**No halt in 10^300,000 steps, proved** (27 December 2026, `lean/Far.lean`, `lean/FarLong.lean`). Lean iterates the proved map itself for
3,650,000 rounds. The steps are not counted: in A(a) and S(a; ...) the tape has a 1 more than a cells from the head, which takes
at least a steps (`len_le`), and a gets larger than 10^300,000. Compiled evaluation (`native_decide`, about nine minutes, `lean/check_long.sh`);
the kernel alone checks 10,000 rounds, 10^845 steps (`no_halt_kernel`). The 6,841,280 rounds above stay a trusted computation.

Check: `holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/check.sh` (StackRules, Stack, Sweep, Orbit);
`python3 py/stackrules.py > lean/StackRules.lean` regenerates the rules.

**No halt in 10^50,000,000 steps, proved** (27 December 2026, `lean/Jump.lean`, `lean/JumpRun.lean`). A round only looks at the last digits of the first number and of
some of the blocks, as long as all numbers are large. From A(n) on, every number is m·n' + b, where n' are the digits of n not yet read, so the blocks can be kept as pairs
(m, b) in the state of a walk on the one number n' (`rule`). `tools/lean/TM/FallWalk.lean` then does many rounds at once: the last half of the digits decides the first half
of the rounds, and so on down. 609 rounds are made one by one, the rest in jumps, until the first number is larger than 10^50,000,000 (`native_decide`, 11 minutes,
`lean/check_jump.sh`).

## Few starts A(a) lead to a halt (27 December 2026)

Start the stack map at any A(a), the tape `0^inf E> 0 (10)^a 1 0^inf`. The real run is there with a = 103 at step 36,757.

**Lean (`few`, `lean/Few.lean`, kernel).** For all m and R: of the a with 2a + 5 < 2^m, fewer than **(7(m + R) + 1)^(R + 1)** stop within R + 1
stages. A stage is a row of pushes and the turn after it (below). To stop means to halt or to meet a block too small for the proved rules, so
the bound covers the halts. From every other a the machine makes at least R steps (`runs`). For example, of the a below 2^1,000,000 fewer than one in
10^26,000 stops within 40,001 stages. In that time the counters gain about 9,500 bits (measured rate, see below).

**Turns.** One turn is a step of A, a push, the entry into a sweep, or the sweep over the next two blocks (`turn`, proved to be what the machine
does in `turn_go`). It stops at A(0), A(2), at S(a; ...) with a ≤ 3, and when the sweep meets a block 0, 1, 2, 3 or 5. The halts are A(0) and
S(1; ...). There are 7 kinds of turns; at a stop the kind also says which small value it was.

**Why few stop.** Compare two states with the same number of blocks, where each block of one is shorter than the same block of the other
(`Lt`). In every rule of the map a new counter is a sum of old ones with positive factors, rounded and shifted by a constant. So if both states make the same kind of turn, they stay in this order
(`lt_turn`). At a stop of the same kind both would have the same small value, which is impossible (`lt_stop`). All starts are in this order, so
two starts with the same history cannot both stop, and there are at most as many stopping starts as histories. Below the size 2^m a row
of pushes is shorter than m (`run_lt`), which leaves fewer than 7m + 1 choices for a stage, and a stage at most doubles the size (`walk`).
The counting is in `tools/lean/TM/History.lean`, shared with 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB and
1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD.

**Counts** (`py/few.py`). Starts a in [2^j, 2^(j+1)) for j = 2, ..., 14, each followed until it is 2^30 times larger. Halts: 1, 1, 2, 1, 6, 4, 3, 4,
2, 1, 2, 2, 2. Small blocks: 2, 5, 6, 9, 5, 9, 9, 8, 6, 9, 7, 9, 6. So of the 16,384 starts in the last range, 8 stop. The first halting a are 4, 12,
17, 28, 60, 72, 74, 81. The script also checks the turns against the machine table (3 ≤ a < 50) and that no two stopping starts have the same history
(2a + 5 < 2^16, up to 10 stages). From random starts of 100 or 1,000 bits, 100 stages add 23 to 24 bits.

This counts starts. It does not say which kind a = 103 is, so the machine stays open.

## What it does

`C(e) = 0^inf 1 E> 0 (01)^e 0^inf`, `P(a,b) = 0^inf 111 (0111)^a 01 E> 0 (01)^b 0^inf`.

**Proved** (`lean/Macro.lean`, `odd_step`): for every i, `C(2i+1) -> C(3i+5)`, i.e. odd `e -> (3e+7)/2`:
`C(2i+1) -> P(i,2)` (`enter`, `pack`), `P(a+1,b) -> P(a,b+3)` (`round`, 6b+10 steps), `P(0,b) -> C(b+3)` (`finish`).

**Proved, even e, first stage** (`lean/Even.lean`, `even_start`): for every i, `C(2i+4)` reaches
`Y(i) = 0^inf E> 1 1 0 (10)^i 1 1 0 0 (10)^(i+4) 0^inf`: `enter`, then `even_pack` (F packs `(0101)^(i+3)` into
0111 words), then `half0` and i halving rounds (`half1`, `half`, induction `halving`: each 0111 on the left becomes
one 10 on each side of the marker 1100). From Y(i) the next pass packs the 10s in pairs, so the continuation depends
on the parity of i: i even is e ≡ 0 (mod 4), i odd is e ≡ 2 (mod 4) (which halves again: the cascade).
For i = 2w the run then packs the right run into 0111 words and E, going left, turns each into three more 10s of the
right run (`absorb_1011`: `L 1011 E> 110 (10)^b -> L E> 110 (10)^(b+3)`) and takes in single 10s (`absorb_10`);
the left part (words 1101 and 10) is absorbed the same way with a sweep per word. These rules are proved; chaining
them into the full e ≡ 0 (mod 4) map is not done.

**Simulated** (`c/phasemap.c`, e = 1..300): even `e`:

| e | next |
|---|---|
| ≡ 0 mod 4, e ≥ 8 | (3e+6)/2 |
| ≡ 6 mod 8 | (3e+12)/2 |
| ≡ 2 mod 8 | halving cascade, no single formula (18→41, 74→101, 90→167) |
| 2^k − 6 (2, 10, 26, ..., 1018) | **halts** |

Blank orbit (C(4) at step 67): 4, 17, 29, 47, 74, 101, 155, 236, 357, 539, 812, 1221, 1835, 2756, 4137, 6209,
9317, 13979, 20972, 31461, 47195, 70796 (step 9,357,982,502).

## Even branch, second stage (simulation, 21 November 2026)

With `Y(i, j) = 0^inf E> 110 (10)^i 1100 (10)^j 0^inf` (so `C(2i+4)` reaches `Y(i, i+4)`, `even_start`), the next
`C` or `Y` configuration, found by direct simulation and checked for every 2 <= i <= 120 and j in {0, 1, 2, 5, 8, 13,
30, 61} (`tools/collatz/` triage, not proved):

| Y(i, j) | next |
|---|---|
| i = 2w, j = 2u | C(3w + 3u + 3) |
| i = 2w, j = 2u + 1 | Y(w + u + 1, w + u + 1) |
| i = 4w + 1 | Y(2w, j + 2w + 2) |
| i = 8m + 7, m >= 1 | C(12m + 14 + j) |
| i = 8m + 3 | recursive (another halving); i = 2^k - 5 (3, 11, 27, 59, ...) halts for every j |

So every even e is decided by these rows except when the cascade reaches i = 8m + 3 (or the exception i = 7), which is
where the 2-adic recursion of the e = 2 (mod 8) branch lives. Closing that row would give the whole map, and with it a
big-integer iteration of the orbit far past C(70796).

## The even branch is a stack machine (simulation, 21 November 2026)

The recursive row above is a push. Write a tail as a list τ = (c₀, c₁, …) of counters and

* `X(a; τ) = 0^inf E> 1 (10)^a [0 (10)^c₀] [0 (10)^c₁] … 1 0^inf`,
* `Y(a, b; τ) = 0^inf E> 1 (10)^a 1100 (10)^b [0 (10)^c₀] … 1 0^inf`

(so `C(e)` reaches `X(e + 1; ())`, and the table's `Y(i, j)` is `Y(i + 1, j − 1; ())`). Each step below goes from one
of these configurations to the next one with the head at the left end; every rule was checked by direct simulation
on 16 random points of its class (a ≥ 4, b ≥ 4, c ≥ 6; `fast.py` / `fit4.py` style sampling, not proved):

| from | condition | to |
|---|---|---|
| `X(a; ())` | a even | `C(3a/2 + 2)` |
| `X(a; ())` | a odd | `Y((a − 3)/2, (a + 1)/2; ())` |
| `X(a; c::τ)` | a even | `Y(a/2 − 2, a/2 + c + 1; τ)` |
| `X(a; (c))` | a odd | `C((3a + 3)/2 + c)` |
| `Y(a, b; τ)` | a even | `Y(a/2 − 2, a/2; (b + 2)::τ)`: **push** |
| `Y(a, b; ())` | a odd, b even | `Y((a + b + 3)/2, (a + b − 1)/2; ())` |
| `Y(a, b; ())` | a odd, b odd | `C(3(a + b)/2 + 3)` |
| `Y(a, b; c::τ)` | a odd, b odd | `Y((a + b)/2 + 1, (a + b)/2 + c; τ)`: **pop** |
| `Y(a, b; (c))` | a odd, b even | `C((3a + 3b + 5)/2 + c)` |
| `Y(0, 2; τ)` | any τ | **halts** (17 steps) |

So halving a pushes a counter, and the counters come back one at a time when a is odd. The cases where an odd a meets a
tail of two or more counters and b is even (or X, odd a, two or more counters) are not closed: there the run crosses
several counters in one pass, and the outcome depends on their parities (for `X(a; (c₀, c₁))`, a odd: c₁ odd gives
`C(3a/2 + c₀ + 3c₁/2 + 2)`, c₁ even gives `Y((a + 1)/2 + c₀ + c₁/2, (a − 1)/2 + c₁/2; ())`). The small cases a < 4 are
not tabulated either. Halting configurations reached from blank-like starts are `Y(0, 2; (8, 16, 32, …))`, the
2^k − 6 values above. Next step for a halts-iff: close the multi-counter pass (an induction over τ), then prove each
row with symtm, with τ as an abstract tape where it is passed through.

## Halting

Only C0 halts; C is entered only from B0 (0LC): halts iff `0 B> 0`. CTL K = 3..6: halts remain; n-gram CPS fails;
no invariant mod 2..12.

## Notes for later

- Finish the even branches from Y(i) (`lean/Even.lean`): for i = 2w, `0^inf E> 110 (1010)^w 1100 (1010)^(w+2)`
  becomes (symbolic run) `0^inf 0 1 (1101)^(w-1) 110 101010 (1011)^(w+2) E> 110 10`, then w+2 `absorb_1011`
  rounds, three `absorb_10`, then one sweep per 1101 word on the left (symbolic runs: the first,
  `L 1101 110 E> 110 (10)^(b+1)` -> `L 110 (10)^3 E> 110 (10)^b 1`, puts a trailing 1 on the right; the later ones,
  `L 1101 110 E> 110 (10)^(b+1) 1` -> `L 110 E> 110 (10)^(b+4) 1`, keep it). At the left end
  (`0^inf 0 1 110 E> 110 (10)^b 1`) the run does not finish directly but starts another packing pass, so even
  e ≡ 0 (mod 4) has a second level; this is where to continue. For i odd the 10s cannot be paired and a
  second halving starts (the e ≡ 2 mod 8 cascade, probably a recursion on the 2-adic valuation of e + 6).
- With the whole map proved, the blank orbit gives a kernel-checked lower bound far past 10^10 steps.

## Pages

- [`pages/holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/explainer.html`](../../pages/holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/explainer.html)
- [`pages/holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/proof-status.html`](../../pages/holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/check.sh
python3 holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py/few.py            # stopping starts against the bound of lean/Few.lean
holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/check_long.sh      # 10^300,000 steps, about nine minutes
holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/check_jump.sh      # 10^50,000,000 steps, 11 minutes
```

## The stack map T in closed form, and a run to 10^51,839 steps (4 December 2026)

Write the tape at a left-end visit (state E, head left of every 1) as

* `A(a)         = 0^inf E> 0 (10)^a 1`
* `S(a; c1..ck) = 0^inf E> 0 (10)^a 1 10 0 (10)^c1 0 (10)^c2 ... 0 (10)^ck 1`

(so `A(a)` is the README's `C(a - 2)` at its next left-end visit, and the c's are the stack of the X/Y table above).
The round from one left-end visit to the next is, for every visit of the blank-tape orbit so far, one of five rule
families (the tails c2.. are always even on the orbit):

| from | condition | to |
|---|---|---|
| `A(a)` | a odd | `A((3a + 5)/2)` |
| `A(a)` | a even | `S(a/2 - 1; a/2)` |
| `S(a; c1, τ)` | a odd (c1 even) | `S((a - 3)/2; (a - 1)/2, c1 + 2, τ)`: **push** |
| `S(a; c1, c2, τ)` | a even, c1 odd | `S((a + c1 + 3)/2; (a + c1 - 1)/2 + c2, τ)`: **pop**; for k = 1: `A((3a + 3c1 + 7)/2)` |
| `S(a; c1, ..., ck)` | a, c1 even | one sweep over the whole stack. With O = a + c1 + c3 + ... and E = c2 + c4 + ...: k even: `A(3O/2 + E + 3)`; k odd: `S(O/2 + E + k + 1; O/2 - (k + 1)/2)` |

The **halt**: `S(1; τ)` halts after 15 steps for every stack τ (checked). A run of pushes maps a to (a - 3)/2, i.e. it
halves a + 3, so the machine halts exactly when a run of pushes starts with **a + 3 a power of two** (a ≥ 5), which
includes `A(2^(m+1) - 4)` (the README's e = 2^k − 6). This is the same doorway as in the sibling
1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA (x0 + 3 a power of two).

How it is computed (`py/leacc.py`, trusted, not proved): the round is affine in every count once the count's parity
is fixed and it is at least 16, so each count above 16 is cut to 16 or 17, the cut-down tape and the tapes with one
count 2 and 4 larger (and two counts 2 larger, for the step count) are run on the plain machine (C, `py/lesim.c`),
and the result is extended linearly (counts) or quadratically (steps, Newton form). Every new cut-down tape checks
affinity on its own second difference. `py/orbit.py` iterates it from blank tape; `py/validate.py` compares it with
the plain machine: the first 41 rounds from blank tape (to step 9,358,407,285, at `A(70798)`) agree exactly, tape and
step count, and 2,813 random configurations of the 15 orbit shapes (counts 0..6 or 16..90) agree exactly (another
187 halt in both).

Run (`python3 py/orbit.py 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA E 10 1000000000 1440`): **314,598 rounds from
blank tape in 24 minutes, no halt, 2.139·10^51,839 steps** (exact; 172,207 bits; sha256 of its hex
`374ef5d6a54749d4…`). It ends at `A(a)` with a of 86,103 bits. The whole run used 58 cut-down tapes (affine pieces);
the longest stack had 18 counters; 113,528 rounds were single `A`.

Not proved: the parity invariant (on the orbit a push always has c1 even and a pop always gives a', c1' of the same
parity, which needs a mod-4 relation on the tails), and the rule families for all k as theorems. Next: state the five
families as symtm rules (counts symbolic, τ an abstract tape) and prove the reduction in Lean.
