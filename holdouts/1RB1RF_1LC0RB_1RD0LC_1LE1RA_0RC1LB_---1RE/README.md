# 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE

bbchallenge id 147183. One of the six-state holdouts whose halting from blank tape is open. Family: Counter-like growth on both sides (exp/exp); one round is one pass of 28 rules over a word of letters.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1LC | 0RB |
| C | 1RD | 0LC |
| D | 1LE | 1RA |
| E | 0RC | 1LB |
| F | --- | 1RE |

**Verdict.** **The question is open.** No halt in 1,000,000 rounds, more than 10^29515 steps (proved in Lean with compiled evaluation, 28 December 2026, last section).

## What it does

The tape is blocks of 1s, mostly `1^3` on the left and `1^3` or `1^4` on the right, separated by gaps of one, two,
four or five 0s. Both ends grow like the logarithm of the step count (the left one by 3 cells at a time in every
snapshot seen). The left end is made of the words `1110`, `11100`, `1100` with a marker `0000` travelling along it.

## What is established

**Proved in Lean, kernel only:**

- **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (F0); the generated statement covers every configuration. (`step_none_iff`, `lean/Blank.lean`)
- **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. (`blank_runs_kernel`, `lean/Blank.lean`)

**Proved in Lean with `native_decide`:**

- **No halt in the first 10^29515 steps** (`no_halt_big`, `lean/BoundBig.lean`, about 10 minutes; 1.58·10^64 in `lean/Bound.lean`, about a minute): 1,000,000 rounds of the round program proved in `lean/FastRound.lean` (kernel only; last section).

- **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. (`blank_runs_native`, `lean/Blank.lean`)

**Trusted computation (C/Python, not Lean):**

- **No halt in the first 10^10 steps.** The C simulator `tools/c/tmrun.c` runs 10^10 steps from blank tape without a halt; at the end the tape holds 1,224 ones. (`tmrun 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE 10000000000`)
- **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 1,538 cells have been visited and 949 of them hold a 1. (`holdouts/triage.json`)
- **Where a halt can be.** A closed tape language of windows of 5 cells (`tools/py/bbtools/ctl.py`, closure checked by the script, not by Lean) contains every configuration reachable from blank tape, and its only halting configurations have F reading a 0 with three 1s just left of the head (`1 1 1 F>0`). (`python3 -m bbtools.ctl 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE 5`)
- **Not decided by n-gram CPS up to width 14.** The n-gram Closed Position Set decider (`tools/c/ngramcps.c`) with equal widths 4, 6, 8, 10, 12 and 14, plain and with the fixed-length (1) and LRU history augmentations, either reaches a halting local configuration (UNKNOWN) or stops at 3·10^7 local configurations: it does not prove non-halting at these settings. (`ngramcps MACHINE N [-H 1 | -U] -m 30000000`)

**Heuristic:**

- **Growth shape: exp/exp.** Left of the start, the visited part of the tape grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a *counter* or of a Collatz-like map whose values are written on the tape (fitted exponent 0.099). Right of the start it grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a *counter* or of a Collatz-like map whose values are written on the tape (fitted exponent 0.089). (`tools/py/bbtools/triage.py`)
- **The blocks.** At the last left records before 10^9: `C>0 0^2 1^3 0^2 1^3 0 1^3 0^2 1^3 0 1^3 0^2 1 0^2 ...`; at the right: `... 1^3 0 1^4 0 1^4 0 1^4 0 1^4 ...`, with gaps of one, two, four or five 0s. Hundreds of blocks, changing at many places between visits to the ends. (`tmrun 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE 1000000000 records 100000`)
- **The ends grow three cells at a time.** In snapshots of the leftmost 60 cells taken whenever they change (4,922 snapshots in 10^9 steps), the left end moved 176 times, every time by exactly 3 cells. At the 312 visits to the right end (the head arriving after being more than 50 cells away) in 10^9 steps it had grown by 3 cells 294 times. The left end is made of words `1110`, `11100` and `1100`, with a marker `0000` that travels along it; what they encode is not known. (`c/leftsnap.c` (`./leftsnap 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE 1000000000 60`), `c/rvisits.c` (`./rvisits 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE 1000000000 50`))

**Open:**

- **Does it halt from blank tape?.** Not known. The macro configuration family has not been found.

## The right side is a counter behind doublers (13 December 2026)

The gear screen of [`holdouts/recent-proofs/gear-screen-dec13.md`](../recent-proofs/gear-screen-dec13.md) answers part
of "which words are digits". Take as a *call* the head entering a right half-tape in state A and the return, one
cell further left, in state C (busycoq's `sideRL` with hubs `(A, [])` and `(C, [])`). Under one call:

- `000 -> 010` and `010 -> 000` passing one call on: a binary digit (`000` = 0, `010` = 1, the carry passes);
- `1110 -> 1110` passing two calls on: a doubler, like Long49's `t`;
- `01110 -> 01110` passing one call: transparent;
- `00 -> 01` at the blank end, passing nothing.

At 98.8% of the 7.4 million calls in the first 10^8 steps the whole right half-tape from the head parses into these
words (heuristic: `gear.c` in `holdouts/recent-proofs/tools/gear-screen/`). A typical right side reads
`01110 1110 010 000 010 | 01`: transparent words, a doubler, then a binary counter with its low digit first. The
four letter laws are proved for every number of calls in busycoq style
([`BinDblGears.v`](../recent-proofs/tools/gear-screen/BinDblGears.v), gears from busycoq's `SOC_Long49b.v`; 0.8 s,
not yet in Lean). This is the shape of busycoq's Long49 proof (doublers in front of binary digits, priced by a weight
per letter). Still unknown: the round, that is what sends calls into this zone from the left end.

## The round as a letter system (14 December 2026)

This continues the section above. Write the letters as `D = 1110` (doubler), `o = 01110` (transparent), and
`0 = 000`, `1 = 010` (binary digit). Let `V(X)` be one call into X: the head enters X's first cell in A and comes
back one cell to its left in C. Let `P(X)` be one call into `110 X`, a port, like Long49's "insert `10`, then call".

**The round.** At each return to the left end the tape is `0inf C> 0 1110 Z`. One round, from one such return to
the next, is exactly `Z -> P(Z)`: one call on `110 Z` (the left end grows 3 cells). From blank tape the first such
tape comes at step 53, with `Z = 1110 000 01`.

**The laws.** The four gear laws `V(D X) = D V(V(X))`, `V(o X) = o V(X)`, `V(0 X) = 1 X` and `V(1 X) = 0 V(X)`, plus
24 more found by symbolic runs (each a bounded run of the machine with the rest X opaque), are all a run of 2,500
rounds ever uses ([`py/roundmodel/laws.txt`](py/roundmodel/laws.txt)). For example:

```
P(D X) = D V(P(V(X)))      P(o X) = o V(P(X))      P(0 X) = [0] o X
P(1 1 X) = o D V(V(X))     P(1 0 1 X) = o 0 [0110] X     V([0110] X) = D V(V(X))
```

The fragments are `[0]`, `[01]`, `[0110]` (a doubler with its first 1 erased) and the end words `01`, `001`, `011`,
`0111`.

**Checked.** `py/roundmodel/model.py` applies the laws to letter words, with V^k on a doubler or a digit done at
once. It reproduces all 247 left-end tapes of the real run to 2·10^10 steps exactly (`kw.c` writes them). Run on,
it reaches round 2,500 with no halt and no law outside the 28 (word length 4,593 letters). By the trend of the
real run, that is far past 10^40 steps (a rough extrapolation).

**Where a halt can come from.** Only a port can halt: `V` halts on no word of up to two letters or fragments followed by an end word or an
opaque rest, and every halting case found is `P` reading `0110` (the fragment `[0110]`, or
`[011]` / `[001]` at the end after one more call). So the machine halts exactly if, in some round, a port reaches a
damaged doubler before a call repairs it (`V([0110] X) = D V(V(X))`). Inside the tape `[0110]` is born behind a
digit 0, which stops ports (`P(0 X) = [0] o X`). At the right end the transient end words `001` and `011` exist
only briefly: in 1,500 rounds the ports reached the end 5 times and the calls reached the end word 2,722 times
(`py/roundmodel/endlog.py`).

**Not a proof yet.** A regular invariant over windows of up to 6 tokens (`py/roundmodel/sat.py`, a k-gram
saturation of the laws) still allows a port to reach `1 001|end` or `011|end`: in that over-approximation the end
transient and a port can meet. Whether they ever do in the real run depends on the counts, as for the other counter
holdouts. The next step is a Long49-style invariant that tracks the right end's phase, or a busycoq proof of the
laws (each is a bounded run, so `small` checks it) to make the round model a theorem.

```sh
cd py/roundmodel
gcc -O2 -o kw kw.c && ./kw 20000000000 | grep -v '^odd' | tail -n +2 > kw.txt    # left-end tapes, 80 s
python3 model.py             # replays every round with the laws: ok 247 of 247
python3 far.py 2500          # model run, about 12 min
python3 collect.py && python3 sat.py 6 600      # k-gram saturation (finds the end meeting)
python3 gen.py 200 BinDblRound.v   # rewrites ../../busycoq/BinDblRound.v (28 laws)
python3 bwalk.py 1700        # right-end counter length per round (writes bwalk.txt), about 25 min
```

## The laws in Coq, and the right end (14 December 2026, later)

**The laws are Coq theorems.** [`busycoq/BinDblRound.v`](busycoq/BinDblRound.v) (written by
`py/roundmodel/gen.py`) states the two call kinds as busycoq hubs: `cV` enters X in A, `cP` enters X in C with
`110` on its left (the port), and both return in C one cell left of X. Each of the 28 laws (all a model run to
round 1,000 uses, the four gear laws included) is one `segRLs` fact, "this call on this word prefix leaves this
prefix and passes these calls on to the rest, in order", or, at the right end, one `sideRLs` fact over the blank
tape. busycoq's bounded checkers prove each one (`small`, `edge`). The lemma `round` says `K Z ->+ K Z'` whenever a
port call takes `Z` to `Z'`, where `K Z = 0inf C> 0 1110 Z`. Everything compiles in under a second against busycoq
BB6 1db1e73 and is closed under the global context (`sh busycoq/check.sh /path/to/busycoq`). What is still missing
is the invariant: a set of words, closed under the round, on which the port never meets `0110`.

**The right end is a counter that the port nibbles.** The word ends in a block B of pure digits (`000`/`010`)
followed by `01`. B is a binary counter, least significant digit on the left: calls arriving from the left add to
it (`V(0 X) = 1 X`, `V(1 X) = 0 V(X)`, `V(01|end) = 0 01`). The port, which passes doublers and transparent letters,
reaches B's low end in most rounds and eats a few digits there (`P(0 X) = [0] o X`, `P(1 1 X) = o D V(V(X))`, ...).
After round 102 no port reached the end word and every call that did found `01` (`py/roundmodel/endseq.py`). In a
model run of 1,705 rounds (`py/roundmodel/bwalk.py`), the port never got more than 7 digits into B after round 150,
B lost at most 10 digits in one round, and the smallest |B| in each window of 150 rounds was 5, 22, 35, 56, 75, 79,
84, 103, 112, 123, 149 (|B| = 160 at round 1,705). The last time B was short (2 digits) was round 103.

**Why a local invariant cannot finish it.** B's length is about the base-2 logarithm of the number of calls that
reach it each round, and that number is set by the whole middle: every doubler on the way doubles the calls and
every digit halves them (`V^k` on a digit leaves `k/2` rounded). A halt needs |B| to fall to about 2, so a proof
must bound "doublers minus digits" along the middle from below in every round. Windows of letters (the k-gram
saturation above) and the right end's own state cannot see that count. The margin looks like a random walk with
upward drift, as for the probabilistic cryptids. A proof would need either a structural reason that the middle
keeps enough doublers ahead of its digits, or a bound on how far a port can get into a digit block together with a
lower bound on the calls that reach it.

## The round program in Lean (27 December 2026)

`lean/Round.lean` makes the letter system of the sections above a Lean theorem, with step counts, and without a
list of laws: a law is found by running the machine on a window of the first one to six pieces of the word, in
which the rest of the tape is never read. Each time the head would enter the rest in state A that is a call `V` on
the rest; each time it stands in state A on a final `110` of the window that is a port `P` on the rest; the calls are
applied to the rest afterwards, in order (`crun`, proved by `crun_sound` for every tape on both sides). Runs of k
calls go through a doubler as 2k calls, through `01110` unchanged and through a digit as a binary addition at once
(`calls_D`, `calls_o`, `calls_dig`, each from one window run). `evo` evaluates runs of calls on a word and counts the steps,
`evo_sound` proves it right, and `round` is one round `0^inf C> 0 w -> 0^inf C> 0 w'` (`round_sound`); all kernel
only. The first round starts at step 54 with `w = 1110 1110 000 01` (`start`), and the round starts it computes
(54, 229, 820, 1971, 3722, ..., 24288) are those of the direct run.

`evo` also works on a stretch with the tape beyond it unread (`closed = false`): it hands on, in order, the calls
that reach beyond. That gives the speed-up of `c/rounds.cpp`: a stretch at the left of the word that the calls
coming in leave unchanged, passing the same calls on, does so in every later round, so it is checked once (`Seg`)
and then skipped (`walk`, `fround`, `frounds`, proved by `walk_sound`, `fround_sound`, `frounds_sound`). Every 100
rounds the largest of 9/10, then 7/8 of that, ... of the non-digit part that freezes is frozen, as in `rounds.cpp`.
The fast rounds give the same step counts as the plain ones (400 rounds: 998,953,811,284,152,400 after step 54).

- `lean/Bound.lean` (in `check.sh`): 2,000 rounds by compiled evaluation (`native_decide`, about a minute):
  **no halt in the first 54 + 15,839,264,961,312,841,432,542,764,532,025,747,431,237,669,548,227,733,411,087,631,168
  steps** (more than 1.58·10^64, `no_halt_far`).
- 20,000 rounds of this program took 18 minutes and gave 10^594 steps. At the end 34,727 pieces were frozen in 200
  stretches and 2,011 were active, most of them digits at the right end. `lean/FastRound.lean` replaces it for longer
  runs (last section).

The kernel alone gets through 40 plain rounds (1,008,344 steps; 40 s, 5 GB), less than `lean/Blank.lean`.

## For later

The rules are known (sections above). What is missing is a rule for the digits of the right-end counter when the port
arrives.

## Reproduce

From the repository root:

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE/lean/check.sh
gcc -O2 -o triage tools/c/triage.c && ./triage 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE 1000000000
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE 10000000000
cd tools/py && python3 -m bbtools.ctl 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE 5
```

## Family screen (F09, 13 November 2026)

The 22 machines of family F09 were screened in one way, to decide which family each belongs to. `holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/screen/screen.py`
runs the machine from blank tape for 2·10^10 steps and, at the first new leftmost and rightmost cell after each
threshold 10^6·4^k, compresses the tape twice: repeats of a word of at most 40 cells (level 1), then repeats of
groups of such tokens (level 2). A bounded description keeps the number of level-2 tokens bounded while the tape
grows. The long runs use the macro simulator `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c`, sampled at one record per leading digit of the step count.
Everything in this section is observed in one run; none of it is proved.

| record | step | visited cells | cells in no repeat | repeats | level-2 tokens | largest repeat / tape |
|---|---|---|---|---|---|---|
| left | 272,473,080 | 1,302 | 96 | 65 | 101 | 0.27 |
| right | 272,931,140 | 1,305 | 72 | 58 | 97 | 0.27 |
| left | 1,035,523,665 | 1,551 | 109 | 71 | 112 | 0.23 |
| right | 1,036,761,542 | 1,554 | 90 | 72 | 113 | 0.22 |
| left | 4,104,025,694 | 1,935 | 111 | 78 | 126 | 0.18 |
| right | 4,164,164,597 | 1,938 | 111 | 85 | 132 | 0.18 |
| right | 16,540,838,531 | 2,055 | 102 | 79 | 132 | 0.17 |
| left | 18,077,824,728 | 2,058 | 108 | 84 | 126 | 0.17 |

**Proposed family: F06, block-list counters** (not a bouncer: a counter on a tape that grows like the logarithm of the time).

The tape is short: 1,302 visited cells at 2.7·10^8 steps, 1,551 at 10^9, 1,935 at 4.1·10^9 and 2,058 at 1.8·10^10. Both ends grow like the logarithm of the step count, which is the mark of a counter, not of a bouncer.

The tape is runs of 1s of length 3 (some 6 or 9) separated by one, two or five 0s, with stretches of the words `01110` and `10011` of up to 70 copies; about 100 to 130 level-2 tokens, in proportion to the length. Nothing is periodic on a large scale.

Among the three families offered it is F06 (a counter); by its shape it would sit better with the counters on a logarithmic tape (F02 or F03).

Next step: Read the tape as digits (the gaps of one, two and five 0s) and look for the increment rule; the two sides seem to hold two counters.

## Pages

- [`pages/holdouts/1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE/explainer.html`](../../pages/holdouts/1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE/explainer.html)
- [`pages/holdouts/1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE/proof-status.html`](../../pages/holdouts/1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE/proof-status.html)

## What a Long49-style price has to control (15 December 2026)

**Where a port can go.** In `laws.txt` a port continues only through `D` (`P(D X) = D V(P(V(X)))`), `o`
(`P(o X) = o V(P(X))`) and the pair `1 o` (`P(1 o X) = o 0 P(V(X))`); a new port is also started by
`V([01] D X) = 0 P(V(X))`. It stops for good on a digit 0, on `1 1`, `1 D` or `1 0` ("stoppers"). So a port can
halt the machine only if it starts on a fragment (`[0110]`) or runs out of stoppers before the end word. In a model
run of 1,500 rounds (`py/roundmodel/pin.py`) there were 1,958,340 port calls (about 1,300 a round): 1,554,342 began on
`o`, 249,852 on `D`, 150,651 on `0` and 3,495 on `1`, and **none** began on a fragment or an end word. The fewest
stoppers left in the suffix of any port, per window of 150 rounds, was 1, 7, 23, 36, 56, 76, 84, 84, 104, 113: the
margin grows by about one stopper every 13 rounds, in step with the right-end counter B.

**Comparison with Long49.** In `Long49.v` the right end is a binary number that the calls only *increase*; the
price (a doubler halves it, a digit doubles it and adds a constant) bounds how many calls the tape can send to the
end relative to what the end can absorb, and the bound 32 is kept letter by letter. Here the right end is also
*decreased*: ports eat B from its low end, each eaten digit paid for by calls that arrive after the port stopped
(`[0] o -> [01] D -> 0 P(...)`). So a price for this machine needs two sides, an upper bound on the ports that
reach B in a round (from the doublers and digits in front of it, as in Long49) and a lower bound on the stoppers
left in B. The measured numbers say the second side has a growing margin, but the round sends about 1,300 port
calls through the middle, and the stoppers there are rewritten every round, so the middle has to be priced too.
Not found yet; this is the next step, and it is multi-day work.

## The price itself, measured (15 December 2026, later)

Scripts in [`py/price/`](py/price/); run each from `py/roundmodel` (they import `model.py` and read `kw.txt`).

**Long49's price is a running total of calls.** Price the word right to left: end `01` → 3, digit b → 2a + 4 + 7b,
`D` → a/2, `o` → a (Long49.v's constants). Then one call entering at weight w (2 to the power digits minus doublers
to its left) adds exactly 7w, whatever it meets, so the gear laws only add to it; port laws are the only other
change.

**It stays in a band and corrects itself.** On every fragment-free round from 100 to 1,393 (`pw.py`),
log2(price/7) is between 3.92 and 6.59. It tracks the balance Φ = |B| − (#D − #digits left of B) (`qb.py`), which
is always 3, 4, 5 or 6, while #D − #digits itself grows (window minima 2 to 108). When log2(price/7) is below 4 the
next round lowers it by at most 0.05 (mean +0.52); at 5.5 the mean change is −0.90. So a lower bound like
price ≥ 7·2^3.8 would keep |B| ≥ 3, and a port could never meet the end transient.

**Flux and ports (`flux.py`, `origin.py`).** The calls reaching B in one round number about 2^|B|, so B overflows
about once a round and grows by one digit. Ports reach B in about 40% of rounds (1 to 6, each eating at most 3 low
digits). Of 221 such ports in rounds 150 to 399, 106 were restarts of a port stalled just left of B
(`V([01] D X) = 0 P(V(X))`, each paid for by 2 absorbed calls) and 115 crossed the D/o stretch before B. A proof
still needs to bound those restarts per round against the flux into B; that step is open.

## The balance law and the price as a two-map system (21 December 2026)

Scripts in [`py/price/`](py/price/) (`rounds.py`, `lawprice.py`, `frozen.py`); run each from `py/roundmodel`. All
of this is measured on the letter model (rounds 100 to 1,656), not proved.

**The port restarts are not what the end counter pays for.** The restarts `V([01] D X) = 0 P(V(X))` (about 116 a
round) are neutral: a port stalled on a digit 0 waits for two calls and goes on, just as two calls on a 0 give a 0
and one carry. What costs something is the three *stoppers* `P(1 1 X)`, `P(1 0 1 X)` and `V([0] 1 X)`.

**Balance.** Let Φ be the number of digits minus the number of doublers in the whole word (fragments `[0]`, `[01]`,
`[0110]` count +1, +2, −1). In every round Φ changes by exactly (calls that reach the end word `01`) − 3 × (stoppers),
plus port events at the end word, of which there are none after round 101. Each round has one port, and it ends once,
so a round has at most one stopper. Φ stays 3, 4, 5 or 6: at Φ = 3 a round with a stopper always overflows B at least
3 times, and a round without one at least once.

**The price follows two affine maps.** With Long49's price p, from round 250 on, a round without a stopper gives
p' = p + 7g with g between 15.7709 and 15.7715, and a round with a stopper gives p' = p/8 + 7g' with g' between 13.387
and 13.417. Both maps keep p/7 ≥ 8g'/7 = 2^3.935, and the observed minimum of log2(p/7) is 3.9386: the run sits on
the fixed point of the stopper map. `lawprice.py` explains it. With the fragment prices `[0]` = digit 0,
`[01]`Y = 4y + 11 and `[0110]` = D, every law adds +7w per call (w the weight at the call). The exceptions are the
port's steps (+7w), its neutral ends (+3w, −w, −4w) and the stoppers, which take 7/8 of the local price
(for example 4a + 33 → a/2 + 7).

**Why g is a constant: the left part is frozen.** The left part of the word never changes once it has formed. The
prefix common to all later words is 134 letters long at round 100 and 2,586 at round 1,500. For a prefix π of it, a
bounded symbolic run (`frozen.py`) gives the round law P(π X) = π V^b P V^a X, with π unchanged: for
π = `DoDoD1oDooDD`, a = 47 and b = 63; for the first 80 letters, a = 27 and b = 47. So every round feeds the active
zone a fixed number of calls and one port.

**Still open.** (a) That law for one fixed π as a busycoq `segRLs` fact. (b) The inequalities on the active zone X,
q' ≥ q/8 + 7(a + b) − 10.25 w (stopper) and q' ≥ q + 7(a + b) − 4w (otherwise), from the law table. (c) The step from
a lower bound on q to |B| ≥ 3, which needs D − digits ≥ 0 in front of B and a bound on the middle's own share of the
price.

## The frozen prefix in Coq: the open question is now about the active zone only (21 December 2026, later)

**Proved in Coq** ([`busycoq/BinDblFrozen.v`](busycoq/BinDblFrozen.v), [`busycoq/BinDblReach.v`](busycoq/BinDblReach.v),
written by `py/roundmodel/genreach.py`; about 12 s, all closed under the global context, `sh busycoq/check.sh`):

- `P_pi80`: for the first 80 letters π of the frozen part, one port call on π X leaves π unchanged and
  passes 27 calls, the port, then 47 calls to the rest X. The 12-letter prefix has the same kind of law with
  47 and 63 calls (`P_pi12`). Both are bounded runs checked by busycoq's `segRLs` checker.
- `frozen_round80`: so a round of the machine maps K(π X) to K(π X′) whenever 27 calls, the port and 47 calls
  take X to X′.
- `reach80`: from blank tape the machine reaches K(π X43). It takes 53 steps and then 43 rounds, each checked by
  bounded simulation, about 1.29 million steps.
- `nonhalt_if_closed`: the machine runs forever if some set of right half-tapes holds X43 and is closed under that
  round of the active zone.

So the halting question is now one about the active zone alone: the part right of π, driven each round by a fixed
27 calls, one port and 47 calls. What remains is to find that closed set. Its two parts are the price lower bound
(the inequalities of the section above, now with a + b = 74 fixed) and the step from that bound to "the port never
reaches the end word".

**How a port moves inside B (measured).** In B a port passes a digit 0 by stalling and needs two carries at that
position to go on. After `1 0 0` it leaves a pending marker `[0]` that moves up one digit per carry
(`V([0] 0 X) = 1 [0] X`) and stops at the next 1 (`V([0] 1 X)`, a stopper). So a port can reach the end word only
if every digit of B above it is 0 and enough carries arrive in the same round. That means B overflowing during the
port's walk. In the model run the port never got more than 12 digits into B. In rounds 600 to 700, B still held at
least 26 ones above the port's deepest point (`pen2.py`, `pen3.py` in the shared notes).

## The last step looks like a cryptid condition (24 December 2026)

Scripts: [`py/price/race.py`](py/price/race.py), [`py/price/danger.py`](py/price/danger.py), run from `py/roundmodel`.

**An overflow cannot happen while a port is alive in B.** A carry that reaches a stalled port or the pending
marker `[0]` stops there. Either it ends the port (`V([0] 1 X) = [0110] X`) or it moves the marker up one digit
(`V([0] 0 X) = 1 [0] X`). So the end word is reached only if the marker climbs all the way to the top of B. In the
model run, every port action inside B, in rounds 600 to 700, had at least 18 ones of B above it.

**Which values of B are dangerous.** `danger.py` lets a port enter every B of n digits, then sends calls one at a time.
The port or its marker reaches the end word for only 14 of 64 values (n = 6), 17 of 128 (n = 7) and 20 of 256
(n = 8), that is 3n − 4 values. They are 0, 1, 2, 2^m, 2^m + 1, 2^m + 2 and 2^m − 2^j + 2, so B (lowest digit first)
reads `0 1`, a run of 0s, a run of 1s, then 0s. Even then the marker needs about 2^(n−1) more calls. So a halt needs
B's value, when the port arrives, to be one of about 3n special values out of 2^n, with |B| between 50 and 160 and
growing. That is the shape of the probabilistic cryptids. The price cannot exclude it, because it fixes B's fill
only up to 2^−H. Parked unless B's value at the port's arrival turns out to have arithmetic structure. That value is
B's previous value plus the round's flux, modulo 2^n, and the frozen prefix's 27/47 law fixes the flux.

## 100,000 rounds, and rough odds (27 December 2026)

[`c/rounds.cpp`](c/rounds.cpp) runs the 28 laws exactly and fast. The left part of the word stops changing. For a
stretch s of it the program runs one round on s followed by an opaque rest X. If s comes back unchanged and only
V^a, P, V^b pass on to X, this holds for every X, and later rounds start behind s. (The Coq law `P_pi80` is the case
of the first 80 letters.) A round costs only the active letters.

| round | letters | fixed | digits at the right end |
|---|---|---|---|
| 20,000 | 36,738 | 34,553 | 1,963 |
| 40,000 | 73,356 | 69,198 | 3,959 |
| 60,000 | 109,436 | 103,440 | 5,670 |
| 80,000 | 145,845 | 138,060 | 7,552 |
| 100,000 | 182,328 | 172,774 | 9,346 |

**No halt, more than 10^2814 steps** (the calls that enter the active letters in the last round alone, at least one
step each; 52 seconds; trusted). No port event reached the end word after round 102.

**How deep the port gets.** For every round from 201 on, the deepest digit of the right-end counter that a port event
used (0: none), and the number of rounds:

    0:64503 1:12102 2:6164 3:4389 4:4362 5:3126 6:2059 7:1305 8:727 9:463 10:270 11:154 12:65 13:50 14:32 15:13 16:11 17:4 23:1

From 5 on each further digit is reached about 0.55 times as often. A halt needs all digits, 9,346 of them by now and
about one more every 11 rounds. If the tail goes on like this, the chance of a halt is far below 10^-2000. This fits
the count of dangerous values above (3n - 4 of 2^n). It is not a proof: no rule for the digits met by the port is known.

```sh
cd c && g++ -O2 -o rounds rounds.cpp -lgmpxx -lgmp && ./rounds 100000 20000
cd ../py/roundmodel && gcc -O2 -o kw kw.c && ./kw 1000000000 | grep -v '^odd' | tail -n +2 > kw.txt
python3 cmp_rounds.py        # same word as model.py after each of 700 rounds, 181 of them machine tapes
```

## 1,000,000 rounds in Lean (28 December 2026)

`lean/FastRound.lean` (kernel only) proves a second round program. It differs from `lean/Round.lean` in three ways.

- A row of d binary digits is one number N. Then k plain calls on the row are one addition: the row becomes
  (N + k) mod 2^d, and (N + k) / 2^d calls go on beyond it (`goes_num`).
- All calls that reach a letter go through it together (`overD`, `overo`, `ev`), and equal calls next to each other
  are one group.
- The frozen letters are not kept. `Front pre cur` says that a round leaves `pre` as it is and makes the calls `cur`
  on the rest, whatever the rest is.

Steps are not counted but bounded from below: a round takes at least one step for each call that enters the rest.

After 100,000 rounds this needs 23 pieces instead of about 9,500 letters, and these rounds take 33 seconds. The bound
is then 2^9343 steps, more than 10^2812. (`c/rounds.cpp`, which freezes other stretches, gives 10^2814.)

`lean/BoundBig.lean` (`lean/check_big.sh`, about 10 minutes) runs 1,000,000 rounds by compiled evaluation:
**no halt in the first 10^29515 steps** (`no_halt_big`). The word then has 24 pieces that are not frozen, and
98,059 binary digits in them, so the counter at the right end still gains about one digit every 10 rounds.
