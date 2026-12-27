# 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA

bbchallenge id 45336, group G08. Whether it halts from blank tape is **open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LA |
| B | 0RC | 1LF |
| C | 0RD | 0LA |
| D | 1LD | 0LE |
| E | 1RB | 1LF |
| F | --- | 1LA |

## What it does

The tape is a list of short blocks of 1s separated by single 0s, and the whole run is a short recursion on the list of
block lengths. The head makes two moves on the list, always at its right end: `h`, a turn with a block 3 in front, and
`s`, a turn after the last block grew by one. With `L n` a list ending in `n` and `L+k` the list with its last block
grown by `k`:

| last block | h | s |
|---|---|---|
| 1 | `L+4` | halt |
| 2 | `(L+1) 3` | `h(L)` |
| n = 3 + z (for h) | `h^(z/2)(s(L))`, then 6 if z is even, 3 3 if odd | |
| 3 | | `L+3` |
| 4 | | `(L+1) 2` |
| n = 5 + z (for s) | | `h^(z/2)(s(L))`, then 5 if z is even, 3 2 if odd |

A list of one block has its own rules (`runA` in `lean/ListRec.lean`), the only ones that make a block of 1. At each
arrival at the blank right end the machine applies h to the list in front of the last 3.

**The right end splits off.** With `K` = 6 5 7 4 6 3 2 3 3 2 3 2 4 3 9 6, four arrivals turn `L 3^(2n) K` into
`Phi(L) 3^(2n+2) K`, where `Phi` applies `s s s h s h` in that order. The run has this form from step 16,063 on, with
L = 3 5 6 6 4 3 3 6 6 6. Nothing comes back from the left, so iterating `Phi` on this list decides the machine.

**The settled part and its signal.** At round 80 the left list begins, next to the lattice, with 41 blocks `P` that come
back after every 32 rounds. Those rounds add a stretch of about 12 blocks left of `P` and hand one word of moves to the
rest `L` of the list. Stretch and word depend only on the previous stretch and word, and from the 76th on they repeat with
period 160. So every 5,120 rounds the settled part grows by the same 1,950 blocks and sends the same 10,072 moves: 9,932
times s and 140 times a lone h, with 67 to 74 s between two h. What remains is the list `L1` of 59 blocks (round 80)
under this signal.

**The rest of the list: drifting h moves.** Outside of collisions a block is in one of three states, and an h followed by
g ≥ 2 times s passes it and leaves g + δ:

| block when h arrives | δ | block when the next h arrives |
|---|---|---|
| 5 | +1 | 6 if g is even, 2 3 if odd |
| 6 | 0 | 2 3 if g is even, 6 if odd |
| 2 3 | -1 | 5 |

The changes at one block cancel up to one. From block to block the distances wander like random walks. When two h meet they
mostly use each other up: of 280,628 h sent in 10,242,512 rounds, 86,874 reach the leftmost block, a number that grows
about like the 2/3 power of the time. At the leftmost block, a 3, a lone h adds a block 5.

**How the run could end.** Two h that reach the last blocks close together can, on some lists, halt the machine or take
the last block away; then the head runs left for ever and the machine never halts. On random lists of 20 blocks or more this
happens about once in 20,000 tries. Groups with at most three s between neighbours do keep reaching the leftmost block: 2,
4, 10, 6, 4 and 13 of them in the last six full doublings of the arrivals.

**Why it has not happened.** The dangerous lists do not seem to occur. Each lone h adds a new 5 next to the leftmost 3, and
with that 5 in place 6.6 million random groups of 2 to 5 h never ended the run (`c/pairs.cpp`). In the run, all 17,379 h
that found the last 40 pieces settled (rounds 6,480 to 1,152,080) met that 5, and 193,540 extra groups of 2 or 3 h put into
those lists never ended the run or removed the 5 (`./signal N probe`). The blocks near the left end are young and form only
about 200 patterns of eight blocks out of 6,561. Larger groups can remove the 5, and the next lone h puts it back, so an end
needs a very large group or two groups with no lone h between them. This is an observation, not a proof: a close pair can
grow into 19 h and more on its way, and searches for a finite closed set starting from the 5 do not close. An earlier version
of this page said that no word of fewer than 21 moves does harm; that holds only for a list that is the single block 3.

**What the 5 withstands.** `lean/LeftEnd.lean` proves that a row of h with wide distances always leaves a 5 next to the
leftmost 3 (`row_keeps`), and that up to five h with any distances leave it there on the bare list 3 5 (`five_keep`). Six h
can remove it (`six_lose`), and twelve can halt the machine (`twelve_halt`). `c/groups.cpp` tried all rows on short lists:
the shortest one that ends the run has 12 h on 3 5, 11 on 3 5 5 and on 3 5 6, and more than 11 on 3 5 3 2.
Longer lists with random usual blocks were met by long rows of h with two to five s after each: 3 of them ended the run,
in 1.9 billion h (`row_halt` is one of them). So the 5 does not protect against dense rows for good.

**How dense a group can get.** Give each h the weight 2, each addition of k the weight k and each s the weight −1. Every
block passes the weight on, except for the change of its own length (`balance` in `lean/Balance.lean`), so m usual blocks
change it by at most m (`chain`, `few`). It is the only such linear count on the 816 one-block steps that were compared. In
25,602,512 rounds the heaviest stretch in front of any block weighs 15, and at the leftmost block 5 (`./drift 5000 800076
dense`). On 3 5 the shortest rows that end the run, of 12 h, need a stretch of weight 8 (`./groups weight 12 3 5`); longer
rows on longer lists need less.

**Do the changes cancel?** On average, not for every list (`lean/Cancel.lean`). `m` blocks 2, 3 bring two h closer by `m`
(`pairs_shrink`). But for a fixed row the three states of a block stay three different states at every h (`next_inj`), so over
all 3^m lists of m blocks each distance ends exactly like a walk of m steps +1, 0, −1 (`walk`), with the mean unchanged
(`cancel`); this needs distances of at least m + 1, so that no h meet. In the run the three states are found equally often
(33.3 to 33.4 percent each behind the first 128 blocks, `./drift 1000 160076 dense`). The run is one fixed list, so the
average proves nothing about it.

The machine halts only when F reads a 0. F is entered from B or E reading a 1 and moving left, so `0 B> 1` and
`0 E> 1` halt at once, and `0 1 1 D> 0` after three steps.

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10⁴ steps (kernel) and 10⁷ (`native_decide`).
- `lean/Rules.lean` (kernel, written by `py/rules.py`): C carrying a 0 through a block of 1s (`walk_ones`), C on
  runs of `0111` (`shift_0111`), and the halting situations (`halt_B`, `halt_E`, `halt_D`).
- `lean/ListRec.lean` (kernel unless noted): the recursion for every list (`ev_sound`, `run_sound`), the split (`split`,
  `split_halts`), the start (`settled`), and the reduction: the machine never halts if `Phi` can be iterated for ever on
  the ten blocks (`not_halts_of_orbit`) and halts if an application breaks with a halt (`halts_of_break`). 100 rounds by
  the kernel (`rounds_ok`), 2,000 by `native_decide` (`rounds_ok_native`).
- `c/leftlist.cpp` (trusted, our code): the left list alone, 65,536 rounds without a halt, exactly 453,825,411,361
  machine steps. The first 1,500 rounds agree with the machine, tape and step count.
- `lean/Signal.lean` (kernel, but the two sizes by `native_decide`): the settled part runs by itself (`signal_step`), the
  signal has period 160 words (`sig_periodic`), and the 59 blocks under the signal decide the machine
  (`not_halts_of_signal`, `halts_of_signal_break`).
- `c/signal.cpp` (trusted, our code): the 59 blocks under the signal, 1,280,080 rounds without a halt, exactly 172,196,097,477,637
  machine steps. The step count at round 65,552 is that of `leftlist.cpp`.
- `lean/StepCount.lean` (kernel): round n takes at least 183 n steps (`split_count`), because the word of a round crosses
  the n pairs of 3s of the lattice. Nothing else is counted, so the bounds are a little low.
- `lean/RowRun.lean` (kernel, but `runs_e10` by `native_decide`): a fast program for the 59 blocks under the signal, proved
  right (`runs_of_check`). As in `drift.cpp` the whole row of moves goes through one block, then the next; a stretch of s
  is one number.
- `lean/RowFar.lean` (`native_decide`, `lean/check_big.sh`, about 6 minutes, not in `check.sh`): **no halt in 10^16
  steps** (`runs_e16`), 2,043 periods of the signal or 10,462,592 rounds.
- `lean/Drift.lean` (kernel): the drift at one block for rows of any length (`drift`), the changes cancel up to one
  (`total`), and two h in a row that halt the machine on a list of 49 usual blocks (`two_halt`).
- `lean/LeftEnd.lean` (kernel): what a 5 next to the leftmost 3 withstands (`row_keeps`, `five_keep`, `six_lose`,
  `twelve_halt`, `row_halt`).
- `lean/Balance.lean` (kernel): the weight that every block passes on, and the limit for dense groups.
- `lean/Cancel.lean` (kernel): the changes of a distance over all lists of m blocks.
- `c/drift.cpp` (trusted, our code): 25,602,512 rounds without an end (about 6.9·10^16 steps by estimate). Lists equal to
  those of `signal.cpp` after 77, 1,000 and 8,192 words of the signal.
- `c/visits.c` (trusted, our code): in the first 2·10⁸ steps the machine is in state F 9,297,309 times, always on a 1.

## What is open, next steps

Whether the signal can be applied to `L1` for ever. A third outcome besides "for ever" and "halt" is a
turn that runs left for ever; it would also mean no halt.

Searches for a finite set of local situations without a halt all failed (25 December 2026): windows of 2 to 8 blocks,
the last moves seen by a block (up to 42 letters, or up to 4 h moves with their gaps), and combinations. The words near
the right end are crowded with h and those at the left end are not, so a proof needs something that tells the two apart.

**Next step.** A proof needs something special about the list of this run, and none is known. The last lead is
closed too: the row of moves behind each block repeats with 140 h up to the 104th block of the list, but from the
105th block on the period triples at every block (420, 1,260, ... up to 102,060 h at the 110th, the last one measured). So no single
repeating pattern describes the whole run.

**Parked on 25 December 2026.** Tried without success, so that nobody has to repeat it:
- A finite closed set of short situations (the last 4 to 10 moves in front of a block, lists cut into pieces of 4 to 6
  blocks): every set tried reaches an end, also when it starts from a 5 next to the leftmost 3 and h at least two s apart.
- A property of words that every usual block keeps and that protects the list 3 5: there is none for h only two s apart,
  because such rows can end the run (`row_halt`). For the wide distances of the signal the question is open.
- Going back from a row that ends the run to rows with wider distances, block by block: no such row found within the few
  blocks that the search got through. This is not evidence that there is none.

NGramCPS (n ≤ 10) and window CTL (K ≤ 7) leave the machine open.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 20, history 1 up to width 20, history 2 up to width 18, history 3 up to width 15, LRU history up to width 7 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: D with 0 two left, 1 left, 1 under the head.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA/lean/check.sh
holdouts/1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA/lean/check_big.sh   # no halt in 10^16 steps, about 6 minutes
g++ -O2 -o leftlist holdouts/1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA/c/leftlist.cpp && ./leftlist 1500 check && ./leftlist 65536
g++ -O2 -std=c++17 -o signal holdouts/1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA/c/signal.cpp && ./signal 8192
g++ -O2 -std=c++17 -o drift holdouts/1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA/c/drift.cpp && ./drift 1000
python3 holdouts/1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA/py/rules.py     # rewrites lean/Rules.lean
python3 holdouts/1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA/py/turns.py 3e6 50
```

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the left. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).
