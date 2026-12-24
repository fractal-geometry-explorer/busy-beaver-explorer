# The pair-list map of `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`

24 December 2026 (item 18 of the 24 December brainstorm). The round trip is an explicit map on the list of pairs,
checked against the machine away from the two ends of the tape. The machine stays **open**. The local rules (the
four rightward cases, the bounce, the walk through a block, the edges of a block for each `a mod 4`, and the first
step of a defect) are theorems of `lean/Rules.lean`, checked by the kernel; that the tape stays in the two formats,
and all statistics, rest on direct simulation.

**Corrected later on 24 December.** The first version said that a halt needs a defect to cross the whole list, gave
odds below 10^-1000, and said that every piece with `a = 0 mod 4` stops a defect. All three were wrong: halts inside
the tape exist, there is no odds estimate, and `(4, 1)`, the commonest piece, does not stop a defect.

## Two formats

**After a completed rightward sweep** (the last new cell on the right before the next new cell on the left) the
whole tape is

```
0^inf  P1 P2 ... Pn  1 00 1  B> 0^inf        Pi = 1^a 00 (10)^k,  written (a, k)
```

with every `a` even and at least 2, and `k` at least 1 (`k` at least 0 for `Pn`). Checked at all 11,584 completed
rightward sweeps between a tape of 200 cells and 10^10 steps (`c/evencheck.c`); the 5 exceptions are on tapes of
fewer than 200 cells. At 10^10 steps the list has 4,127 pieces.

**After a completed leftward sweep** the tape is a run of two ones, then runs of ones of odd length, separated by
single 0s: `0 11 0 1^r1 0 1^r2 0 ...`, every `r` odd (checked on the 142 leftward sweeps of the check below).

## Leftward sweep: pieces to runs, reading a mod 4

C walks a block of ones four cells at a time (`1 1111 <C` becomes `<C 0111`), so a block leaves runs of 3 and
what happens at its left edge depends on `a mod 4`. From right to left, each piece `(a, k)` becomes:

| a mod 4 | the block `1^a` becomes | the `(10)^k` on its right becomes |
|---|---|---|
| 0 | runs `1, 1`, then `a/4 − 1` runs of 3 | one run of `2k + 1` |
| 2 | `(a − 2)/4` runs of 3; the last two ones join the run of the piece on the left | one run of `2k + 1` |

So the run that comes from `(10)^k` has length `2k + 1`, or `2k + 3` when the piece on its right has
`a = 2 mod 4`. Exact on 141 of 141 sweeps in the check below.

## Rightward sweep: runs to pieces, reading run lengths mod 3

A moves right with one piece `(a, k)` under construction on its left and reads two cells at a time:

| A reads | effect | cost |
|---|---|---|
| `0 1` | the piece gains a `10` pair: `k + 1`; two cells on | 2 steps |
| `1 1` | bounce: the head runs back to the block of ones and returns, `a + 1`; the second cell becomes 0; one cell on | about `6k` steps |
| `0 0` | bounce: `a + 1`; the second cell becomes 1; one cell on | about `6k` steps |
| `1 0` | the piece is finished as `(a, k − 1)`; a new piece starts with `a = 1` | 3 steps |

The bounce is the exact rule `1^a 00 (10)^j 1 <C y → 1^(a+1) 00 (10)^j A> y` for `j` at least 1 (`bounce`,
`pair_11`, `pair_00` in `lean/Rules.lean`); in the bulk the piece being built always has `k` at least 1. A run of `r` ones is first entered
by `0 1`, then eaten three cells at a time (`1 1` then `0 1`: `a + 1`, `k + 1`), so what is left over at its
end, and with it where the next piece starts, depends on `(r − 1) mod 3`:

- 0 left over: the next run is entered the same way.
- 1 left over: `1 0`, the piece is finished and a new one starts.
- 2 left over: three bounces in a row (`a + 3`), and the next run is entered one cell late.

Each piece starts on a cell of the same parity (a new piece starts three cells before a separating 0, and the
separating 0s all have the same parity because every run is odd): this is why every finished `a` is even. Exact
on 142 of 142 sweeps in the check below; the 20 pieces nearest the right end are not compared, because the turn
there rewrites them.

A round trip therefore sends `(a, k)` to about `3a/4 + 2k/3` and `2k/3` plus carries, with the carries decided by
`a mod 4` on the way left and by run lengths mod 3 on the way right. The carries of one piece move the boundaries
of the next, which is why no fixed-width window rule fits.

## Where a halt can come from

C0 is the only halting transition. Going back two steps, the halt is C entering from the right a block of ones
of length 3 mod 4 that has `00` on its left: `0 0 1 1 [1]C`. (The other route listed in the README, E turning
left, cannot happen: E is entered only by A writing a 1 on the cell to its left.)

In a leftward sweep the block of piece `i` has `00` on its left only if piece `i − 1` has `k = 0`, or if the
block is the leftmost on the tape. Completed rightward sweeps have every `a` even, so a leftward sweep over them
meets only `a = 0` or `2 mod 4` and cannot halt. Odd blocks exist only during the turn at the right end:

- **Near misses.** In 10^10 steps C entered a block of length 3 mod 4 with `1 0` on its left 3,574 times, all
  during turns at the right end. The number `k'` of `10` pairs between that block and the one before it was 1 in
  1,518 of them, 3 in 581, 5 in 317, 7 or more in 1,099, 2, 4 or 6 in 59, and never 0.
- **Cascades.** When A first reaches the blank at the right end, the last piece has `a` even (state B) or odd
  (state E). Even `a` and `a = 1 mod 4` settle at once (1 or 2 pieces change). `a = 3 mod 4` starts a cascade,
  described in the next section. Of 10,849 turns at the right end (10^10 steps, tapes over 3,000 cells), 1,735
  changed 3 to 14 pieces: 571, 519, 285, 180, 96, 40, 19, 8, 10, 4, 2, 1 of them. Each further piece is reached
  about 0.55 times as often.
- **Synthetic tapes.** Tapes in the class above with random even pieces do halt, in two ways.
  - *At the left end:* a defect reaches the leftmost piece. 642 of 1,296 two-piece tapes, 1,914 of 4,096 three-piece
    tapes, 44 of 300 random four-piece tapes, 1 of 300 with twelve pieces, 0 of 200 with forty (`c/synth.c`).
  - *Inside the tape*, 29 to 117 cells from the right end, with most of the list untouched. This is rare, and in
    `c/turns.c` (random tapes of 4 to 14 pieces) all 18 such halts came in the first two turns after the random
    start: none in 9.8 million later turns.

So the class of completed rightward sweeps is **not** closed against halting, and a halt does not need a defect to
cross the whole list. The left-end route gets less likely as the list grows (no cascade on the real tape has gone
deeper than 14 pieces). The inside route does not depend on the length of the list. That it was never seen after the
second turn suggests that one or two round trips rule out the endings that lead to it, but this is not proved, and
no probability is claimed.

## How a defect moves (rules proved in Lean)

A defect is an odd block being entered by C from the right during a leftward sweep. With `(a', k')` the piece on
its left:

| the odd block | piece on the left | what happens | theorem |
|---|---|---|---|
| `a = 1 mod 4` | any `k'` | bounce: `a' + 1`, the head turns and sweeps right again from that piece | `odd_1`, `bounce_k0` |
| `a = 3 mod 4` | `k'` at least 2 | no turn: the stretch becomes a run, the block on the left becomes `a' + 1` and C enters it. The defect has moved one piece left | `odd_3` |
| `a = 3 mod 4` | `k' = 1` | D enters the block on the left (`walk4_D`, `edge_D_0`, `edge_D_2`) | `odd_3_k1` |
| `a = 3 mod 4` | `k' = 0`, or blank tape | **halt** | `halt_route` |

With `k'` at least 2 the defect therefore goes on through a piece with `a' = 2 mod 4` and is stopped by a piece with
`a' = 0 mod 4`. Pieces with `k' = 1` need separate treatment. Measured from the entry of the defect until the head
is back at the entry point:

- A **stopper** is a piece with `a = 0 mod 4` other than `(4, 1)`. The head never got further than one piece past
  the first stopper (18,943 of 18,943 random lists without `(2, 1)` and `(6, 1)`).
- `(4, 1)` is not a stopper: with only `(6, 3)` pieces around it the defect goes through and the machine halts.
- `(2, 1)` and `(6, 1)` can let a defect through a stopper further left. On the real tape `(2, 1)` is 0.3% of the
  pieces and `(6, 1)` was not seen.

`check_defect` in `py/pairmap.py` tests these.

A second halting pattern exists for D: `0 0 1 D> 1`, D entering a block of length 2 mod 4 with `00` on its left.
It needs the `k' = 1` case first.

## What is open

Stoppers are 39% of the pieces on the real tape (`a = 0 mod 4` is 65%, `(4, 1)` alone 26%). They stop one entry of a
defect, not a whole turn: the head rebuilds the pieces to the right and can send a new defect. In 10^10 steps one
turn changed at most 3 stoppers; on synthetic tapes that start with a turn at the right end it changed up to 5 in a
row (1.6 million trials). So no fixed small number of stoppers has been shown to be a barrier.

Two separate statements would be needed for a proof:

1. **Right end.** The endings that the map produces never lead to an inside halt. The last piece when A reaches the
   blank is very restricted on the real tape: when it is 3 mod 4 it is one of (11, 5), (11, 7), (11, 8), (15, 9),
   (15, 10), (15, 11), (15, 12), (19, 12), ... and never `(7, k)`, the ending behind most synthetic inside halts.
   A closed description of the endings is the natural next step.
2. **Left end.** No turn reaches the leftmost piece.

## Check

```sh
python3 holdouts/1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB/py/pairmap.py       # one defect pass; both sweep rules against the machine, 8·10^6 steps
. /etc/profile.d/lean.sh && holdouts/1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB/lean/check.sh   # the local rules, 20 s
gcc -O2 -o /tmp/evencheck holdouts/1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB/c/evencheck.c && /tmp/evencheck 10000000000   # 50 s
gcc -O2 -o /tmp/synth holdouts/1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB/c/synth.c
gcc -O2 -o /tmp/turns holdouts/1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB/c/turns.c && /tmp/turns 6 100000000 25 12 50   # halts by turn number, 50 s
/tmp/synth exhaustive 2 12 6 1000000 && /tmp/synth exhaustive 3 8 4 1000000 && /tmp/synth random 40 200 30000000 3
```
