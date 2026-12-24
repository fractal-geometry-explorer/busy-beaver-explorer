# 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 128426. One of the six-state holdouts whose halting from blank tape is open (group G11).

Family **G11-X** (nested transfers between counters, `1RB---_0LC0RB`): this machine is the twin of 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE (D, E and F written differently): at all 34 visits of the head to a new cell in the first 1.5·10^9 steps the two machines have exactly the same tape, this one about 5% sooner (step 1,022,064,510 against 1,078,844,998 for the 34th).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 0LC | 0RB |
| C | 1RA | 1LD |
| D | 1LE | 1LF |
| E | 1LB | 0LF |
| F | 0RC | 0LA |


## Decided upstream (12 December 2026): never halts

[busycoq pull request 154](https://github.com/ccz181078/busycoq/pull/154) (FireflySentinel; upstream on 12 December 2026 as BB6 00d1ef0 `verify/Long56.v`, theorem `TM3.nonhalt`; rebuilt here: Coq 8.20.1, 36 s, closed under the global context) proves `nonhalt : ~ halts tm c0`.
Compiled here on 12 December 2026 (Coq 8.20.1, BB6 b1156ea, 14 s, closed under the global context, coqchk OK). The proof studies 'visits': the head enters a half-tape at its first cell and leaves one cell beyond it, having replaced the half-tape by another. Seven local rules reduce visits to longer half-tapes to visits to shorter ones. Written with the 4-cell letters D = 1100, o = 0110 and i = 0010, a visit acts as a binary increment on words over o and i, and a visit to D x is D followed by two visits to x. Each epoch of the run then becomes an explicit map on words, driven by an integer counter; the proof checks by computation that the first words keep the counter in a safe range, and proves an invariant on words (a fixed prefix and suffix with a linear balance condition) that the map preserves and that implies safety for all later epochs. All four machines FireflySentinel submitted on 11 December (pull requests 152 to 155) use this same method.


DeepMind's cryptids also proves it in Lean (pull request 105, merged 12 December 2026 as main d2b8e4c: `BusyBeaver/BB6/NonHalt/M_1RBHHH_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA.lean`, theorem `is_not_halt`), a second, independent formal proof. Compiled here on 24 December 2026 with Lean 4.35.0-rc4 at their main b4d84c3: `is_not_halt` rests only on `propext`, `Classical.choice` and `Quot.sound`, and the transition table is this machine's.

## What it does

Read the tape as words: `a` = `1000`, `b` = `1100`, `c` = `1110`, `d` = `10`, `e` = `110`, `f` = `100`, `g` = `11110`,
`i` = `11000`. `a`/`b` are the digits 0/1 of counters counting down, `b`/`c` the digits 0/1 of counters counting up.

- **The engine.** Most of the time the tape is `L · i e x i d · R`: `L` (digits `a`/`b`, highest on the left, `x` its
  lowest digit) and `R` (digits `b`/`c`, lowest on the left). Each visit of the head to the engine takes 1 from `L` and
  adds 1 to `R` (reference machine, from step 9,937,953: `L` = …bbb·b, bbb·a, bba·b, bba·a, … while `R` = bbb, cbb, bcb,
  ccb, …). `R` continues past separators (`e c g b e g`, `e c g`) that the carries cross: three pieces, 3 + 10 + 7 digits.
- **Epochs.** The head reaches the right end with a burst of 45–61 new cells at steps 50,631; 4,943,138; 66,904,148;
  591,307,944; 2,120,776,816; 7,329,720,424 (widths 127, 183, 244, 297, 366, 427; 516 at 10^11 steps). Each epoch
  then visits the left end, the right end and the left end once more. At each epoch start the middle of the tape holds
  one more counter (`i`; `ieai bbb eaibei`; `ibebabaabieiebbibei bbbb eibei`; …) before the fixed tail
  `bbbbbbbbbb e b i bbbbbbb ee i^k`, k = 5, 6, 7, …: nested loops, one level deeper per epoch.
- **Where it can halt.** Only in A reading 1 (A entered from C0 = 1RA and F1 = 0LA). No transition is
  rare (each at least 2.6·10^7 uses in 10^9 steps).

The twin `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` has the same tape as this machine at every one of the 34 end-of-tape records of the first 1.5·10^9
steps (this one is about 5% faster).

## The epoch recursion, decoded (5 December 2026)

This machine runs the same recursive program as its twin; see
[the twin's README](../1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/README.md#the-epoch-recursion-decoded-5-december-2026)
for the program, the level map and the epoch table. Here the visit state is E, and from step 52 the run is
`S_4 = 0011100`, `S_(k+1) = 0 · V(S_k)` (read from the head leftward), with the same seven window rules

    R1 V(01 S)      = 00 S                     R5 V(00110 S)   = 01100 V(S)
    R2 V(000 S)     = 011 S                    R6 V(0011100 S) = 0110110 V(S)
    R3 V(0010 S)    = 0110 V(S)                R7 V(1101100 S) = 1100 V(110 V(S))
    R4 V(1100 S)    = 1100 V(V(S))

proved for this table in `lean/Visits.lean` (kernel only), with step costs 3, 5, 10, 23, 14, 20, 33 and 12 per
round (the twin: 3, 5, 12, 23, 12, 22, 33 and 10). The two runs therefore have the same tape at every round for as
long as the rules apply, and this machine's step count over the twin's tends to 18/19.
`python3 ../1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py/vx.py 2 124` runs it; it matches direct simulation at
all 32 top visits up to 1.0·10^9 steps and at round 44 (step 10,971,051,402).

## The transfer engine, third round

An engine visit (event) is the head in state A on the 0 of `d` = `10` in `L' i e x i d R` (cell −129 in the
transfer phase). Words: `a` = `1000`, `b` = `1100`, `c` = `1110`, `i` = `11000`, `e` = `110`, `g` = `11110`, and
two more digit words of the left counter, `z` = `0000` and `v` = `0100`.

- **The rule** (`lean/Events.lean`, 12 theorems, kernel, every size; `py/events.py`):
  - left: x = b → a; or x = a → b with a borrow over m digits `a` (they become `b`), stopped by the first other
    digit, which drops one step: b → a, z → b, v → z. So the left digits are v, z, b, a = 3, 2, 1, 0 in a binary
    counter that may hold digits 2 and 3 (fresh digits come as v); borrowing from an a gives a b, as in binary.
  - right: +1, lowest digit first, b = 0 and c = 1, with the carry crossing the separators S1 = `e c g b e g` and
    S2 = `e c g c` unchanged: `c^k b` → `b^k c`, `c^j S1 c^k b` → `b^j S1 b^k c`, `c^j S1 c^h S2 c^k b` → `b^j S1 b^h S2 b^k c`.
  - steps: x = b: 12k + 50; x = a: 12k + 10m + 96 (+2 for z); across S1 +144; across S1 and S2 +252 + 12h.
- **Coverage** (`python3 py/events.py --coverage 1000000000`): from step 9,410,541 to 120,015,313 the engine is
  visited 1,023,987 times, all at cell −129, and all but 21 visits are instances of the theorems (b_r 511,993,
  ab_r 383,991, ab_s1 127,843, ab_s2 117, az_s1 18, av_r 2, av_s1 2). A borrow that reaches the left end reads the
  blank cells as `z` digits: `a^4` at the end becomes `b^5`, the left counter restarts one digit longer.
- **The right counter shrinks.** It has 19 digits (3 + 10 + 6). The 21 uncovered visits are its overflows, at visit
  499,692 (so it started at 24,596) and then after 2^18, 2^17, …, 16, 8, 8, 4, 2, 1 more visits: each overflow runs
  the carry to the right end (the first is the epoch at step 63,383,081) and leaves the counter a digit shorter, and
  the phase ends at visit 1,023,987 (step 120,015,313), when no digit is left.
- **The next level.** After the phase the engine is one level deeper. In the reference machine, at step 3·10^8, the tape reads
  `L1 i b e L2 i e i e x y d R` with L1 = `baababaaababa`, L2 = `aaaabb`: at each visit (every 50–310 steps) the
  two-digit counter `x y` counts down (bb, ab, ba, aa), L2 drops by one every fourth visit, and the right counter, now
  with a one-digit piece in front (`b`/`c` `e g` …), counts up. So an epoch is a transfer in which the left counter
  is itself fed by a slower counter, one more level per epoch. These rules are not yet proved.

## One visit function, shared by four machines (14 November 2026)

A *visit* of E at cell q is the run from the head arriving at q in state E until it first reaches q-1. On
the mirrored tape (read right to left) it is a function V of the half tape from q on, and in the run from blank tape it only ever uses seven window
rules (found by `zvis`, which derives them by local simulation and checks the tape against direct simulation):

    V(0 1 S)     = 0 0 S                  V(0 0 0 S)       = 0 1 1 S
    V(0 0 1 0 S) = 0 1 1 0 V(S)           V(0 0 1 1 0 S)   = 0 1 1 0 0 V(S)       V(0 0 1 1 1 0 0 S) = 0 1 1 0 1 1 0 V(S)
    V(1 1 0 0 S) = 1 1 0 0 V(V(S))        V(1 1 0 1 1 0 0 0 1 1 0 S) = 1 1 0 0 1 1 0 0 0 1 1 S

The same seven rules, for the same windows, come out for 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE, 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE and 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE
(mirrored for the two machines starting `1RB---_0LC0RB`). The two pairs differ only in what happens between visits at
the end of the tape. `1100` is a *doubler* (a visit that crosses it becomes two), as `1010` is for
[1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF](../1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/README.md); the tape is runs of `1100` separated by `0110` and a few other words, with a prefix that
settles and an irregular tail.

**Words (second pass).** Cut into 4-cell words, the mirrored tape is almost only `1100`, `0110` and `0010`.
On these the seven rules are the same counter as for [1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF](../1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/README.md): `V(0110 W) = 0010 W`,
`V(0010 W) = 0110 V(W)`, `V(1100 W) = 1100 V(V(W))`: digits 0 and 1 and a doubler. The other rules are the
misaligned cases, the defects of that machine. A run-compressed tape would not help the simulation: only a fifth of the
cells are in runs of four or more equal words (the longest run is 15 words); the digits are irregular.

Run: `zvis m:1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA E1B - run 0 1200` reaches top visit 208 in 20 minutes with no halt; the tape is then 1,453,185 cells
long and the visit counts reach 70,542 bits. The tape grows by about 5% per top visit, so this engine cannot go much
further; a tape kept as runs would be needed. Not decoded: the rule for one top visit, and which windows would halt.

## The epoch in Lean: non-halting reduced to one counter lemma (7 December 2026)

Kernel only, no `native_decide`, for both twins (`lean/Epoch.lean`, `lean/EpochRun.lean`, `lean/Counter.lean`).

- **Batched symbolic evaluator.** `ev` runs `n` visits on a tape `w . T k`, where `w` is a concrete word in front of
  the `k`-th tape of a sequence `T`. It batches the rules: a doubler turns `n` visits into `2n`, a digit turns them
  into `n/2`. `ev_sound` proves it correct whenever the tapes `T k` form a chain of visits.
- **Epoch lemma** (`epoch`). Let `F = 0011100 (1100)^8 0110 01 (0110)^11 0`. For every tape `B`, four rounds take
  `(00110)^m F B` to `(00110)^(m+1) F B'`. Here `B'` comes from `B` by 2047 visits, then one visit of `110 . B_2047`
  that leaves `1100 . Z`, then 253952 visits of `Z` (`Epoch B B'`). The proof runs `ev` on `F` with a symbolic
  counter, in the kernel (`front_run`). The front never reads the counter except through those visits. This is the
  epoch map of the section above, proved for every counter.
- **Base** (`base`, `base12`). The same evaluator, with no symbolic part, runs the rounds from top visit 4 to top
  visit 28 and to top visit 48 (epoch 12). At top visit 48 the tape is `(00110)^11 F B12`.
- **Reduction** (`not_halts_of_inv`, `not_halts_of_counter_lemma`). Take a property of the counter that holds at
  some reached epoch and is kept by `Epoch` (the epoch's visits exist and the result has the property). Then the
  machine never halts. The property used is `InvStar`, found by the window-avoidance work on this machine. The
  counter is `P f I`, where `P` is a fixed 40-token prefix. Every prefix of `P f` has excess (digits minus doublers)
  at most 1, and `P f` has excess 0. `I` is `iooiiiiiiiiiioiii` or `oooiiiiiiiiiioiii`. Finally `S(P f) <= 9`, where `S` sums `2^e` over the
  tokens and `e` is the excess before the token. A carry reaches excess `e` about once per `2^e` visits, so `S`
  bounds the widget's walk. `S` is 8.262 at epoch 12 and 8.245 from epoch 14 on. `B12` has this shape.
  `CounterLemma` (InvStar is kept) is the whole open part. A weaker property, "excess 17 with every proper prefix at
  most 16", is not kept. For `P o^19 i^5 D o o`, the junction made by the epoch's `110` visit needs 262,154 visits
  to flush, more than the 253,952 available.
- **The counter lemma as a computation** (`lean/Pure.lean`, `lean/CounterEv.lean`). `inc n w` is what `n` visits do
  to a pure counter `w`, proved (`inc_sound`); visits never change which tokens are doublers (`inc_shape`).
  `evEpoch` runs the counter's epoch with the evaluator (2047 visits, the `110` visit, 253952 visits). `evEpoch_sound`
  turns a successful run into `Epoch`, and on the real counter it takes epoch 12 to epoch 13 (`evEpoch_B12`, kernel).
  `counterLemma_of_ev` reduces `CounterLemma` to `CounterLemmaEv`. That statement says: for every fraction part `f`
  and both integer parts, `evEpoch` succeeds and returns a word of the same shape. It concerns one terminating
  function only.
- **Toward the counter lemma.** `phase1` (`lean/Pure.lean`) proves the first part of the epoch for every counter
  `Pre f I` of the shape. The 2047 visits turn the first token of `Pre` into `i` and leave `f` unchanged, because the
  count reaching `f` is a multiple of `2^9`, so halving never meets an odd count. They pass exactly 2046 visits to `I`.
  `lean/Widget.lean` has the visit rules for a widget in front of a token. The open part is the widget's walk through
  `f` (the wave) and the visits after it.
- **The widget walk** (`lean/Walk.lean`). Here the tape is a pure word on the new grid, then possibly a widget and
  an old-grid pure word. `vis`, `wstep` and `uvis` compute `m` visits on such a tape at token level. They pass
  through the pure part like a counter and apply the widget rules at the widget. `walk_sound` proves all three
  against the machine. On the real run they take epoch 12 to epoch 13 (`walk_B12`, kernel). With the window-avoidance
  analysis (value accounting: a widget needs at most 3 carries per token, and a carry reaches excess `e` about once
  per `2^e` visits), the open counter lemma has two parts. First, `vis` flushes the widget for every counter of the
  shape (measured: at most `4 S + 4200` visits, against 253,952). Second, the result has the shape again, with
  `S <= 9`. That second part is only measured: `S` returns to about 8.25 in every test.
- **No one-epoch invariant found yet.** `InvStar` is not closed in one epoch. For example, `f = D^20 o^28` puts a
  doubler in the top for one epoch, and the next epoch brings the real shape back. Every other one-epoch candidate
  tried also leaks. So `EpochRun.lean` also proves `not_halts_of_inv'`, where the property only has to come back after
  some number of epochs. `Counter.lean` states two-epoch candidates. `CounterLemmaK` uses `InvStar`. `CounterLemma2`
  uses `InvC 2000`: the counter is pure, starts with `Pre`, has excess 17 with every prefix at most 17, and `S` without
  the top 17 tokens is at most 2000. Without the prefix bound it fails: a doubler in the top lets the excess reach 18
  and the widget then needs 794,890 visits. With the bound, in adversarial searches the worst `S` after two epochs is
  78, and the slowest widget crossing found takes 206,090 visits out of 253,952. `CounterLemmaK` is open;
  `CounterLemma2` is false (next section).

## The epoch's widget walk, solved for its doubler pattern (8 December 2026)

The same files as the twin's, for this machine (see the twin's README for the full section).

- `lean/Conv.lean` (kernel only): the conversion automaton. Run `m := 0` over the counter after its first 2047
  visits. A doubler sets `m := 2m + 1`. A digit with bit `b` sets `m := (b + m) / 2`, and it becomes a doubler of
  the new counter exactly when `b + m` is even. `walk_pattern` and `epoch_pattern`: whenever the epoch's widget
  walk ends in a pure counter, its doubler pattern is this one followed by digits.
- `lean/Counterex.lean` (kernel): `Pre o^10 o^9 i^6 D o` satisfies `invC 2000`, and the computed epoch leaves an
  impure counter, so `CounterLemma2` is false.
- Why the deep middle resists an invariant (twin's README, `py/conv.py deep`): the counter's final run of digits
  has length `2(c_H + z_R) + 4` in the next epoch, and it only keeps growing because of conversions in the middle,
  which are parities of carries with hundreds of digits. This looks Cryptid-like.

## Status

Open. Lean, kernel only: the seven visit rules, the round law and the start of the run (`lean/Visits.lean`); the halting configurations and 10^4 steps (`lean/Blank.lean`), the sweeps of the run
(`lean/Rules.lean`). Every engine visit of the transfer phase, for every size, 12 theorems (`lean/Events.lean`). `native_decide`: 10^7 steps. C: no halt in 10^11 steps.
Also kernel: the epoch lemma, the run to top visit 28, and non-halting from one counter lemma (`lean/Epoch.lean`,
`lean/EpochRun.lean`, `lean/Counter.lean`, section above). The counter lemma is open.

## Next steps

The epoch is now a recursive program (above, and in the twin's README). Next: a language of tapes closed under the
round law that never offers a visit one of the windows `10`, `111`, `1101` (not followed by `100`), `001111`,
`0011101`.

## Scripts

`py/events.py` writes `lean/Events.lean` (`--coverage STEPS [SHOW]`: every engine visit of the run against the rules, with `c/xdump.c` of 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE).
`py/rules.py` writes `lean/Rules.lean`; `py/g11rules.py` (shared by the batch) generates the rule files. The C tools
of the batch are in `c/` here (`gcc -O2 -o X X.c`): `raw.c` (the tape at every end-of-tape record), `snap.c` and
`every.c` (snapshots), `hist.c`/`hist2.c` (where the head turns), `chg.c` (change counts per cell), `ymax.c`, `usage.c`,
`trlog.c`, `lockstep.c`, `longrun.c`.


## First look

Growth class **exp/exp** (left: exp, exponent 0.08; right: exp,
exponent 0.047). After 1,000,000,000 steps: 302 cells visited (264 left of the
start, 32 right), 173 ones.

- left, step 582,023,553: `D>0 1 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^4 0 1^2 0^2 1^2 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^4 0 1^2 0 1^4 0 1^2 0 1^3 0 1^3 0 1^4 0 1^3 0 1^2 0 1^4 0 1^3 0 1^3 0 1^2 0^2 1^2 0^2 1^2 0 1^4 0 1^3 0 1^2 0 1^4 0 1^2 0^2 1^3 0 1^2 0^2 1^3 0 1^3 0 `
- right, step 560,187,155: `1 0^3 1 0^3 1 0^3 1^2 0^2 1^2 0^2 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1^2 0^2 1^2 0^2 1 0^3 1 0^3 1^2 0^3 1^2 0^2 1^2 0 1^2 0^2 1 0^3 1^2 0^2 1 0^3 1 0^3 1^2 0^2 1^2 0^3 1^2 0 1^2 0^3 1^2 0 1^2 0^2 1^2 0^2 1^2 0^3 1^2 0^2 1^2 0 1^2 0^3 1^2 0^2 1^2 0^2 1^2 0^2 1^2 0^2 1^2 0 1^2 0^3 1^2 0^2 1^2 0 1^2 0^3 1^`

## Pages

- [`pages/holdouts/1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA/explainer.html`](../../pages/holdouts/1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA/explainer.html)
- [`pages/holdouts/1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA/proof-status.html`](../../pages/holdouts/1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE`](../1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE/README.md): rename A→E, B→C, C→D, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE`](../1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/README.md): 8,947,615 configurations, the last at step 9,474,108 here and step 10,000,000 there

<!-- end of related machines -->
