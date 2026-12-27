# 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---

bbchallenge id 37843.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1RC | 0RA |
| C | 1LA | 0LD |
| D | 1LE | 0RB |
| E | 1RB | 1LF |
| F | 0LA | --- |

## Status

**Open.** Seen only in state A the machine is a rewriting system of ten rules, proved in Lean for every tape, and it
halts exactly when state A reads a 1 with `1101` on its left. On the tape these rules move *cursors* through a list
of runs of `01`, tripling each run they cross; cursors are created at the left end, stall behind each other and
collide. Lean proves that a collision of two cursors can halt (`m+2 | a+2 "0" 1 "1110" |` halts for all m, a). The
run from blank tape does build `1111`: at step 20,328,981,448 a cursor reaches a stalled `| 1 "110"` with an odd gap
(8 December 2026, below), so "cursors always arrive with an even gap" is false. That `1110` keeps moving and is
followed by a run, not a separator, so nothing halts. A halt along the known route needs three things the run has
never shown together: a `"110"` directly before a separator, an odd arrival there, and the budget running out in the
one round when `| 1 "1110" |` stands. No halt in 10^11 steps (C), none in 1.7·10^13 steps (accelerated, not proved).

## What it does

**The ten rules (Lean, `lean/Rules.lean`).** From any configuration in state A, the next configuration in state A is
given by one of these (L, R: any tape; `py/macro.py` is the exhaustive case split):

    R1   A> 01             ->  10 A>                 (2 steps)
    R2   A> 00 1^k 0       ->  1 0^k A>1 1           (3k+3 steps: k ones erased, the head turns)
    L1   10 A>1            ->  A>1 10
    L2   10101 A>1         ->  A>1 01100
    L3   111 A>1           ->  A>1 101
    L4   1101 A>1          ->  halt (state F reads 1, 4 steps later)
    L5   00 A>1            ->  A>0 10               (the head turns right; at the left end: a new round)
    L6   00101 A>1         ->  A>0 01100
    L7   011 A>1           ->  A>0 101
    L8   001 A>1           ->  10 A>0 0

So the machine halts iff `1101 A>1` ever appears (`bad_halts`).

**Runs, separators, cursors.** At the moments the head is in state A at the left end (an *event*; a *round* is the
time between two) the tape is a list of runs `(01)^n` with other cells between them. Write `n` for a run, `|` for
the separator `00110`, and the other cells in quotes. The run from blank tape starts

    4  ->  3 | 1  ->  2 | 1 | 1  ->  1 | 1 | 1 | 1  ->  | 1 | 1 | 1 | 1  ->  5 "10" 1 | 1 | 1 | 1  ->  ...

In a round the head flips runs (R1) and crosses separators (R2 with k = 2, then L5, R1, R1: `pass_sep`) until the
first *cursor*, a single odd cell: at a `1` it turns at once, at a `0` it turns by R2. On the way back every
separator it crosses moves two pairs from its left to its right (`back_sep`), and the left end gives the first run
one pair (`left_end`). Net effect of a round on `m | a1 | ... | ak "c" b ...`: the first run loses a pair, the runs
between separators keep their length, and the cursor moves:

    a "1" b  ->  a+2 "0" b          a "0" b  ->  a+4 "1" b-2      (round_one, round_zero; first_one, first_zero
                                                                     when the cursor is in the first run)

so a cursor walks through a run of length b in about b rounds and leaves about 3b pairs behind. At the end of a run
it crosses the separator in a few rounds (`zero_sep`, `onezero`, `zerozero`, `zero_at_sep`) and enters the next
run in one of two modes. The law of a whole crossing (`py/laws.py`, checked on random run lists):

    mode A:  b odd -> 3b      (next run in mode B)        b even -> 3b + 4  (next run in mode A)
    mode B:  b even -> 3b + 4 (next run in mode B)        b odd  -> 3b + 8  (next run in mode A)

That is where the layers of the first look come from: (1, 1) -> (3, 11) -> (9, 41) -> (27, 131) -> (81, 401), a
period-2 list in modes A, B, A, B.

**The budget.** Every round costs the first run one pair. A cursor in the first run feeds it instead (three pairs
per pair it moves), so each new cursor starts with a budget of about twice the first run it ate, and spends it one
pair a round while it walks. When the first run is empty the first separator turns into a new cursor (`| a` becomes
`4 "1" a-2`) and the old cursor stays where it is: only the first cursor ever moves. The tape therefore carries a
stack of stalled cursors (six cursors after 10^10 steps), and each new cursor triples the runs up to the next
stalled one and then collides with it. Collisions seen: two cursors `1` side by side vanish (`annihilate`); `1`
one pair behind `1` leaves a separator and one cursor; `0` two pairs behind `0` merges into one cursor `10`. With
no cursor left the head runs to the end of the tape and appends `| 1` every round until the first run is empty.

**Why it is open.** The halting pattern `1101 A>1` needs a cell 1 where the right pass normally leaves a 0, for
instance a separator whose left neighbour is a run of exactly one pair after such a cell; a single cursor among
long runs never makes one (the rounds above), so a halt can only come out of a collision of cursors with short
runs. Which collisions happen depends on the run lengths (parities of numbers that have been tripled many times,
plus 0, 4 or 8) and on when each budget runs out, and no invariant is known that excludes the bad ones. A note on
an outside tracker (not checked here) describes the machine as two arrays of balanced-ternary codes that must
avoid bad values, and says that relaxed versions of the rules do halt.

## Collisions (22 November 2026)

**What a halt needs.** `py/scan.py halts` runs one round from 573,370 event tapes made of runs, separators and short
cell words: every round that halts starts from a tape containing `001111`, or beginning with `000111` (the left end).
So a halt needs four 1s in a row at a round start.

**Rounds with any number of separators (Lean, `lean/Seps.lean`).** For every list of runs `xi = yi + 2`:

    m+2 | x1 | ... | xk | a "1" R       ->  m+1 | x1 | ... | xk | a+2 "0" R       (round_one_sep)
    m+2 | x1 | ... | xk | a "0" b+2 R   ->  m+1 | x1 | ... | xk | a+4 "1" b R     (round_zero_sep)

by induction over the list (`round_sep` takes what the cursor does as a hypothesis).

**A halting collision (Lean, `lean/Collide.lean`, generated by `py/collide.py`).** A walking cursor `"0"` one pair
before a stalled `"1110"` followed by a separator halts:

    m+2 | a+2 "0" 1 "1110" |   halts in 2a+2m+127 steps, for all m, a      (collide_halt, collide_halts)

with three other collisions proved for all lengths: `m+2 | a "0" 2 "0" R -> m+1 | a+4 "10" R` (`merge_zero`, two
cursors merge), `"0" 1 "1" b+1 -> | 2 "0" b` (`zero_one`, a separator is born) and `one_one`. This is the shape of
the halt found by hand in a synthetic search over two-cursor tapes; the minimal one is `2 | 2 "0" 1 "1110" |`.

**Why the run from blank does not get there (observed).** `py/tok.py` is a token simulator: runs are numbers, and the
double rounds of `lean/Seps.lean` are applied in bulk when two explicit ones agree with the formula
(`python3 py/tok.py check 3e7`: the same tape and step count as `py/engine.py` at all 6,756 events).
`python3 py/scan.py run 1e10` runs it 1.04·10^10 steps (110,575 rounds, 120 bulk jumps): **no round start contains
`1111`**. The walking cursor is always one of `"0"`, `"1"`, `"10"`, `"00"`, `"110"`, `"11"` (counts 1234, 1099, 149,
149, 136, 2; the windows are in `py/lead_windows.json`); `"1110"` never walks. The only way to build `1111` found is a
cursor reaching a stalled `| 1 "110"` with an odd gap:

    "0" 1 | 1 "110"  ->  "10" 1 "110"  ->  "00" 1 "110"  ->  | 1 "1110"  (1111, but after a separator: no halt)  ->  | 4 "10"

To 10^10 steps every arrival at a stalled `| 1 "110"` came with an even gap (`"0" |`, `"0" 2 |`, `"0" 4 |`). The
first odd one comes at step 20,328,981,448, so this parity is not kept (8 December, below).

**Experiments (not in the repository).** 174 runs of a C simulator from snapshots of the real run (at 3·10^8 and
2·10^9 steps) with one run length or the budget changed by ±1, ±2, ±4 or ±6, or the budget cut to 1, 2 or 3 at a
random round, each for 2–3·10^9 steps: none halted. A closure search that sends a cursor `"0"` or `"1"` at every
moving-cursor window as a stalled pattern grew to more than 1,000 patterns without finding a halt and without closing.

## A relaxed budget: even gaps are not a parity fact (22 November 2026)

The lead was to prove that every cursor reaching a stalled `| 1 "110"` arrives with an even gap. The tripling law
keeps the parity of every run, and the budget loses one pair a round while the cursor's phase flips, so the hope was
that parities alone fix the gap. They do not.

**The relaxed run (`py/relax.py`).** Let the budget run out early: at a round start the first run may be removed
(or, with `KEEP` = 2, 4 or 8, cut to a smaller value with the same residue). Every tape of the real run is a tape of
the relaxed run, so a proof that the relaxed run never halts would settle the machine without knowing any budget.

- With the residue of the budget kept mod 2, 4 or 8, odd arrivals happen within a few hundred rounds and 1111 forms
  (`| 1 "1110"`, after a separator, as in the README route above). So the even gaps of the real run come from the
  sizes of the budgets, not from parities: an invariant on parities cannot prove them.
- Yet none of these runs halts. `python3 py/relax.py cuts 1-12 20000 0` (any stall) and `... 2` (parity kept):
  24 runs, 183,924 rounds, 22,621 cuts (most at moments when the moving cursor is next to a separator or another
  cursor), 843 round starts with 1111, no halt. Runs stop at 3,000 tokens.

**What a halt needs (`python3 py/relax.py route`).** The halting collision of `lean/Collide.lean` has a stalled
`"1110"` directly before a separator (the only halting collision known). One way to get it: a stalled `| 1 "110" |` receives an odd arrival, which
gives `| 1 "1110" |` three rounds later; if the budget runs out exactly then, any even arrival (`"0" |`, `"0" 2 |`,
`"0" 4 |`) halts. But no `"110"` or `"1110"` has ever been seen directly before a separator: in the real run (no
cut, to round 120,000) and in relaxed runs (`python3 py/relax.py words 1-6 8000 0.02`, 21,000 cursor words), the only
words before a separator are `"0"`, `"1"`, `"00"`, `"10"`, `"11"`. A crossing writes `"110"` at the start of the
next run (`"0" | b` becomes `| 1 "110" b`), never at its end.

So the target is better stated as: **no `"110"` or `"1110"` is ever directly followed by a separator, even in the
relaxed run.** That is a local statement about the relaxed run, which needs no budget sizes.

**Tried and stopped.** An n-gram closed-set search over the relaxed run (a window around the moving cursor, runs
longer than 4 pairs kept by parity, the rest of the tape as the set of its 4- or 6-grams) ran without a halt to
about 8,000 windows but did not close: rounds where the head crosses a whole region (a new cursor's first round
reaches the next stalled cursor and moves it) make the windows explode. The scratch code is kept with the project
notes, not here.

## A round as a transducer (23 November 2026)

**`py/sweep.py`** computes a round as a crossing-sequence transducer. The tape is split into maximal runs (01)^n and
the cell words between them. Unlike the old tokens, that split never shifts when the tape changes to its left: the old
tokens re-read a chain of stalled `"1"` cursors (`| 1 "1" | 1 "1" ...`, cells (0011)^k) after any change at its left
end. At every token boundary the head crosses a number of times, and the crossing sequence lists its states. One
round of a whole language is then a finite product graph, and no window or stand-in is needed. This matters because
a round can change several places and sweep more than once:
- after a collision the head may go on and move the next cursor in the same round
  (`4 "0" 1 "110" 3 | 9 | 3 | 9 | 1 "110" 3` -> `10 | 9 | 3 | 9 | 4 "0" 3`);
- after `"0" 1 "1110"` the passed tape holds a stray 0, the head bounces off it and sweeps right again
  (`5 "0" 1 "1110" 8 "0" 1 "110" 8 "0" 1 "110" 8 | 5 | 3` -> `5 | 29 | 5 | 3 | 1`).

Runs longer than K pairs, and words with more than A1 ones, stand for all their values. The behaviour is the union over
small values and two large ones, and the two large ones must agree. Words with many 1s really occur in the relaxed run:
a stalled `"1110"` hit by `"00"` gains a 1 (`16 "00" 1 "11110"` -> `16 | 1 "111110"`).

`python3 py/sweep.py check 1-2 400` computes every round of two relaxed runs on the exact tape with the transducer:
all 746 agree with `py/tok.py`.

**Closures (not a proof).** `python3 py/sweep.py closure 300` closes the 6-gram language of the tape at round 300
under rounds and cuts. It finds no halt and no `110`/`1110` before a separator, but it does not close. The language
doubles every round, to about 200,000 6-grams. The same holds with 8-grams, with n-grams of whole segments (the
stretches between separators; 3- and 4-grams, up to 400,000) and with K = 2. Most new patterns are several stalled
cursors with single runs between them. These clusters are real in the relaxed run: up to 4 cursors in one segment in
eight relaxed runs (`relax.py`, 48,000 rounds).

**What else was tried:**
- A backward search: the tapes that can reach a bad one, as a DFA. The subset construction of the first preimage
  passed 1.3 million states and was stopped.
- The two-automaton SAT search for a closed tape language on cells (`tools/py/satctl.py`): UNSAT for (left, right)
  automaton sizes (3,6), (4,8), (5,10), (6,12), (8,16), (8,24), (10,20), (10,30), (4,40) and (6,30); (12,24) and
  (12,40) did not finish in 50 minutes.

## The relaxed target is false (23 November 2026)

**`py/relaxbfs.py`** searches the relaxed run exhaustively: at every round start whose tape is `m | ...` it tries
both the plain round and the round with the first run removed. (In the real run the budget only ever runs out as
`1 | ...`, checked to round 100,000. `relax.py` also cut while a cursor was in the first run, which never happens.)
`python3 py/relaxbfs.py 92` from the tape `4`, tapes up to 400 tokens: 4,774,767 tapes and **no halt**, but 882 have
`"110"` directly before a separator and 19 have `"1110"`:

    13 "0" | 1 "1"  ->  12 | 1 "110" 1 "1"  ->  11 | 4 "0" 1 "1"  ->  10 | 4 | | 1     ("0" 1 "1" at the tape's end)
    cut:  | 4 | | 1 | 1 | 1  ->  4 "1" 2 | | 1 | 1 | 1 | 1  ->  ...  ->  9 "0" | | 1 ...  ->  8 | 1 "110" | 1 ...
    9 "00" 1 "110" | 1  ->  8 | 1 "1110" | 1

So the target of the section above, "no `"110"` or `"1110"` before a separator, even in the relaxed run", is
false. The first examples go through a double separator `| |` (an empty run), which a collision makes: `"0" 1 "1"`
at the tape's end, or `"1" 1 "10" |` anywhere (`12 "1" 1 "10" | 1 | 1 | 1` -> `13 | | 1 | 1 | 1`). The real run
never has `| |` (to round 100,000). But excluding it is not enough. `python3 py/relaxbfs.py 85 4 400 nodouble` drops
every tape with `| |` and still finds 242 tapes with `"110" |` (2,380,059 tapes, no halt, no `"1110" |`). In these a
walking `"0"` merges with a stalled `"10"` before a separator:

    10 | 3 | 3 "0" 2 "0" | 1  ->  ...  ->  9 "10" 7 "10" | 1  ->  ...  ->  4 | 15 "0" 2 "10" | 1  ->  3 | 19 "110" | 1

The README's list for the real run already includes `"10"` before a separator. What keeps a `"0"` from arriving two
pairs behind it is then the size of the budgets. None of 600 random relaxed runs with heavy cuts halts either.

So an invariant of the relaxed run must allow `"110" |`. It could forbid `"1110" |` (with `| |` excluded), or the halt
itself. This also explains the closures above. They invent many tape ends and cursor chains that the relaxed run
does not make. Real relaxed runs (16 runs, 96,000 rounds) show 2,837 distinct 6-grams, while the closure has 86,000
by its 20th round. Keeping only the parity of the runs (K = 0 or 1) is too coarse: those closures soon reach false
halts or bad patterns.

## One cut of 2 pairs is enough: no parity abstraction proves the even gaps (7 December 2026)

Leads item 6 of 7 December proposed abstracting the ten rules to gap parities and searching for a closed set of
cursor configurations without 1111. That cannot work, and the reason is sharper than the relaxed runs above (which
cut the budget to small values, sometimes while a cursor was in the first run):

- **A gap's parity is fixed when the cursor enters the run.** A walking cursor takes `a "1" b` to `a+2 "0" b` and
  `a "0" b` to `a+4 "1" b-2`, so the gap to a stalled `| 1 "110"` keeps its parity during the whole walk. The real
  run does enter odd runs in front of a stalled `| 1 "110"` (`E "1" O | 1 "110"` five times in `py/lead_windows.json`);
  it is the budget running out first that keeps those cursors from arriving.
- **One even cut of a large budget gives an odd arrival.** `python3 py/evencut.py`: run from blank tape to round 200,
  where the tape is `37 | ...`; change only the budget, 37 to 35. 137 rounds later the moving cursor stands at
  `"0" 3 | 1 "110"`, then `"0" 1 | 1 "110"`, and three rounds after that the tape holds `| 1 "1110" 3 |` (1111).
  Both budgets are odd and above 34, so the two tapes look the same to any abstraction that keeps run lengths mod 2
  (or exactly up to 34): a closed set of such an abstraction contains the odd arrival.
- **Mod 2^k does not help.** `python3 py/evencut.py mod 64 40 3000` cuts the budget only by multiples of 64 (16 with
  `mod 16`), never below 20: odd arrivals in 3 of 40 runs (1 of 40 for 16), no halt.

So the even gaps are a statement about how large the budgets are compared with the runs they must cross, not about
residues. A proof has to carry sizes (an inequality between each new cursor's budget and the odd runs in front of the
stalled cursors), and none of the abstractions tried here does. None of the cut runs halts, which is consistent with
the halting route above needing a stalled `"1110"` directly before a separator.

## The even-gap lemma is false: the run builds 1111 at step 20,328,981,448 (8 December 2026)

The target of the sections above was "every cursor that reaches a stalled `| 1 "110"` arrives with an even gap", to be
proved as a size inequality between each cursor's budget and the odd runs it must cross. The run from blank tape
breaks it. `python3 py/oddarrival.py run` (on `py/tok.py`, 2 seconds):

    round 134,326   55877 | ... | 107 | 51 | 98 "1" 1 | 1 "110" 3 | 11 | 3 | ...
    round 134,327   55876 | ... | 107 | 51 | 100 "0" 1 | 1 "110" 3 | 11 | ...      a cursor "0" one pair (odd) before | 1 "110"
    round 134,328   55875 | ... | 107 | 51 | 105 "10" 1 "110" 3 | 11 | ...
    round 134,329   55874 | ... | 107 | 51 | 107 "00" 1 "110" 3 | 11 | ...
    round 134,330   55873 | ... | 107 | 51 | 107 | 1 "1110" 3 | 11 | ...          1111, at step 20,328,981,448
    round 134,331   55872 | ... | 107 | 51 | 107 | 4 "10" 3 | 11 | ...            the 1110 walks on

A plain C simulation (no acceleration) to step 20,328,981,448 ends in state A at the left end with exactly this
tape, cell for cell, and it contains `1111`. The stalled `| 1 "110"` had stood unchanged since round 10,250
(as `33 | 1 "110" 3 | 11 ...`, with the odd run 33 in front); this cursor had budget enough (55,873 pairs left) to
cross the odd run in front of it. The
earlier statement "no 1111" covered only the first 10^10 steps (round 110,575).

**The four rounds in Lean** (`lean/OddArrival.lean`, generated by `py/oddarrival.py lean`, kernel, for all m, a and
every tape R on the right):

    odd_zero    m+2 | a "0" 1 | 1 "110" R    ->  m+1 | a+5 "10" 1 "110" R      (4a+4m+38 steps)
    odd_ten     m+2 | a "10" 1 "110" R       ->  m+1 | a+2 "00" 1 "110" R      (4a+4m+30)
    odd_meet    m+2 | a+2 "00" 1 "110" R     ->  m+1 | a+2 | 1 "1110" R        (4a+4m+42)
    move_1110   m+2 | a+2 | 1 "1110" R       ->  m+1 | a+2 | 4 "10" R          (4a+4m+62)

**What a halt now needs.** `python3 py/oddarrival.py stalls` sends a second cursor at a 1110 that stays where it is
(504 tapes `30 | 5 C G | 1 "1110" R T`, 60 rounds each). It halts exactly when R is empty, that is, a separator
follows the 1110 directly, and the arrival is even (`"0"`, `"1"`, `"110"` with an even gap, `"10"`, `"00"` with an
odd one). An odd arrival there makes `"11110"` and walks on. So the known route to a halt is:

1. a stalled `"110"` directly before a separator (`| 1 "110" |`). A crossing leaves `| 1 "110" b` with the rest b of
   the run it enters, so this needs b = 0 or a collision. The relaxed search (`py/relaxbfs.py`) makes it from a double
   separator `| |` or from `"0" 2 "10" |`. The real run never had a `"110"` before a separator: the words seen before
   a separator are `"1"`, `"0"` and `"11"` (to 1.7·10^13 steps, below);
2. an odd arrival at it (as at round 134,330);
3. the budget running out in exactly the round when `| 1 "1110" |` stands (first run 0 after `odd_meet`), so the 1110
   stays instead of walking on;
4. a later even arrival (`collide_halt` in `lean/Collide.lean` is one).

Item 2 alone has now happened once. Items 1 and 3 are coincidences of sizes. Item 3 asks a budget that has carried
a cursor to a stalled one to end in one given round, and at round 134,330 the budget had 55,873 rounds to go. So the
open statement can be made weaker than before: **no `"110"` (hence no `"1110"`) ever stands directly before a
separator**, or, weaker still, **no cursor stalls as `| 1 "1110" |`**. Each makes the known route impossible. Neither
is proved, and the reduction "every halt goes through a stalled `"1110" |`" rests on the one-round scan
(`py/scan.py halts`) and the 504 tapes above, not on Lean.

**Further run (observed, not proved).** A version of `py/tok.py` that also jumps over the rounds with no cursor
(the head appends `| 1` and the first run shrinks by one) and over cursors crawling through the `| 1 | 1 | ...` tail
(each jump is checked on one explicit period first) reached 1.7·10^13 steps (round 3,156,038) without a halt. In
that time the run made `1111` only at round 134,330, it returned to a tape with no cursor at rounds 1, 60, 549, 827,
134,436, 1,056,282 and 2,020,073, and the only words directly before a separator were `"1"`, `"0"` and `"11"`. The
jumping simulator agrees with the plain C simulator at step 124,921,351,624, cell for cell. It is kept with the project
notes, not here.

## Results

- `lean/Rules.lean` (generated by `py/rules.py`, kernel): the ten rules `R1`, `R2`, `L1`..`L8` for every tape, with
  `bad_halts` (`1101 A>1` halts); the passes `pass_run`, `pass_sep`, `back_run`, `back_sep`, `left_end`; and nine
  rounds for all run lengths (`round_one`, `round_zero`, `first_one`, `first_zero`, `zero_sep`, `onezero`,
  `zerozero`, `zero_at_sep`, `annihilate`).
- `py/macro.py`: the case split behind the ten rules (finite; one halting case).
- `py/engine.py`: an exact run-length simulator (machine steps plus the jumps `pass_run` and `back_run`).
  `python3 py/engine.py check 3e8`: the same step count at each of the 22,399 events of the first 3·10^8 steps of the
  C simulator and the same tape at the 409 compared (every event of the first 3·10^7 steps was compared tape for
  tape while writing it). `python3 py/engine.py run 2e10`: no halt in 2·10^10 steps (133,716 events, seconds).
- `py/laws.py`: the crossing law on 300 random run lists.
- C (`tools/c/tmrun`): no halt in 10^11 steps.
- `lean/Seps.lean` (kernel): `round_sep`, `round_one_sep`, `round_zero_sep`, the rounds with any number of
  separators.
- `lean/Collide.lean` (kernel, generated by `py/collide.py`): `collide_halt` / `collide_halts` (a two-cursor tape
  that halts), `merge_zero`, `zero_one`, `one_one`.
- `py/scan.py halts`: which tapes halt in one round. `py/scan.py run 1e10` (on `py/tok.py`): no `1111` in 10^10 steps.
- `py/relax.py`: the relaxed run (the budget may run out at any round): odd gaps and 1111, no halt; the halting
  route through a stalled `| 1 "1110" |`; the words seen before a separator.
- `py/sweep.py`: a round as a crossing-sequence transducer on canonical tokens (746 relaxed rounds agree with
  `py/tok.py`), and n-gram closures under it (no halt and no 110/1110 before a separator seen; none closes).
- `py/relaxbfs.py`: the relaxed run searched over every choice of cuts. To 92 rounds (4,774,767 tapes) it finds no
  halt, but it does find `"110"` and `"1110"` before a separator, after a double separator `| |` made at the tape's
  right end or by `"1" 1 "10" |`. Without `| |` it still finds `"110" |`, from `"0" 2 "10" |`, though not `"1110" |`.
  So the relaxed target is false.
- `py/evencut.py` (7 Dec): one cut of the budget by 2 pairs (37 to 35, at round 200) gives an odd arrival and
  1111; cuts by multiples of 16 or 64 do too. No abstraction to run lengths mod 2^k can prove the even gaps.
- `lean/OddArrival.lean` (8 Dec; kernel, generated by `py/oddarrival.py lean`): `odd_zero`, `odd_ten`, `odd_meet`,
  `move_1110`, the rounds of an odd arrival at a stalled `| 1 "110"`. `py/oddarrival.py run`: the run from blank tape
  holds 1111 at step 20,328,981,448 (round 134,330); a plain C simulation agrees. `py/oddarrival.py stalls`: a stalled
  1110 halts on a second cursor exactly when a separator follows it and the arrival is even (504 tapes).
- Not done: an invariant of the relaxed run that allows `"110" |` but excludes the halt (for instance no `"1110" |`
  once `| |` is excluded, which would need a proof for the real run), and the complete list of collisions.

## Five more holdouts on the same core (9 December 2026)

The ten rules are not special to this machine. `py/split.py` runs the A-to-A case split on the three tables
`1RB0LC_1RC0RA_1LA0LD_1LE0RB_?1LF_0LA---` with E0 = 1RB (this one), 1LC and 1RD: the nine rules R1, R2, L1..L7 are
the same in all three, and only the rule at `001 A>1` differs, because that is the only place where state E reads 0
(1RD: `001 A>1 -> 10 A>1 1`, no turn; 1LC: the head runs left over blocks `001` and halts on `1101 (001)^j A>1`).
On rounds this changes only the birth of a cursor, when the first run is empty:

    E0 = 1RB   | a+2 ...  ->  4 "1" a ...      this machine; 1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---
    E0 = 1RD   | a+1 ...  ->  3 "1" a ...      1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---, 1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---
    E0 = 1LC   | a ...    ->  1 "110" a ...    1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---, 1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---

The `1RB0RC_..._0LC---` machines are the same tables with A->C, B->A, C->B renamed, started in this frame's state B.
Walking, crossings, collisions, the odd arrival and `collide_halt` are the same rounds with the same step counts in
all six. `py/core.py lean` writes `lean/Core.lean` (all of these rules, in each machine's own letters) and
`lean/CoreSeps.lean` (this folder's `Seps.lean`, ported) into the five other folders; all are kernel-checked there.
`py/hunt.py MACHINE STEPS` is the exact block-list hunt used for them (`py/tok.py` rounds, the budget thread's jumps
in `py/sim4.py`, and `py/skip.py`: a round whose cursor sits behind a chain `| x1 | ... | xk` with every xi >= 2
skips the chain, which `round_sep` leaves unchanged, adding 20 + 4·xi steps per element; the constants are measured
on test tapes at start and every 500th skipped round is also run in full and compared).

## A stalled 1110 can halt: no local "no stall" lemma (14 December 2026)

Leads item 20 of 14 December asked for a proof that the odd arrival can never meet a stalled `"1110"`, to close the
known route to a halt in all six cursor-core machines at once. **That statement is false as a local fact**: the
coincidence is a legal tape of the core, and it halts. Proved in Lean for all six machines:

    2 | a "0" 1 | 1 "110" (| 1)^(k+1)   halts, for every j, k     (stall_halts; a = 2j+1 for E0 = 1RB, 1LC; a = 2j for 1RD)

With a first run of exactly 2 pairs when the odd arrival starts, the birth of the next cursor falls in the round that
makes `| 1 "1110"`, so the 1110 stays (`stall_birth`: `4 "1" 2j+6 | 1 "1110" ...` for 1RB, `3 "1" 2j+6` for 1RD,
`6 "1" 2j+6` for 1LC). The new cursor walks the first run (`first_two`, `walk`), crosses the separator, meets the 1110
as `| 4 "0" 1 "1110" |` and the machine halts (`stall_end`). `python3 py/stallhalt.py scan` runs every first run
0..7 and gap 0..9 with three tails: the odd arrival halts exactly when the first run is 2, the gap has the right
parity and a separator follows the 110; at first run 3 or more the 1110 walks on (`move_1110`), at 0 or 1 the
arrival is cut short.

So the item cannot close by a local argument: any proof must show, for the run from blank tape, that a `"110"`
never stands directly before a separator (never seen, to 10^13 steps and more, in all six hunts), or that no odd
arrival starts with a budget of exactly 2. Both are statements about the sizes of budgets and runs, which earlier
sections already showed no residue abstraction can capture. Status unchanged: **open**.

## The block-list hunt, 100 times further (14 December 2026)

**No halt to 6.11·10^15 steps** (round 94,825,174; observed, not proved), up from 1.7·10^13 in the 9 December hunt.
`1111` stood at one round start only, round 134,330 (the odd arrival of 8 December); the only cell words seen directly before a separator were `"0"`, `"1"` and `"11"`. So the run never had a `"110"` or
`"1110"` directly before a separator, which every known route to a halt needs (a stalled `| 1 "1110" |`). The run
was started from blank tape; it passes the old 1.7·10^13 in under two minutes and reproduces the known events exactly (the `1111` at step 20,328,981,448 and the cursorless rounds 1, 60, 549, 827, 134,436, 1,056,282 and 2,020,073).

The hunter is `py/hunt6.py` (simulator `py/skip6.py`), the 9 December `hunt.py` with these changes, which keep
the same rounds: the leading chain `m | x1 | ... | xk` and its per-round step cost are cached instead of rescanned;
only the tape near the first cursor is kept in the working list; when the head runs to the end of the tape, a round
over K units `| 1` is run with 16, 17 and 18 units and extrapolated (the first such round of every chunk is also run
in full and compared); and a **block-crossing jump**: when the first cursor crosses a periodic stretch `C V V ... V`
and leaves a periodic stretch behind (for instance `"0" (3 | 11 |)^21785` leaving `(| 33 | 17)^n`), three periods
with the same local window, the same round count and the same loss d of the first run give the inserted block W, the
removed block V and the step costs; a fourth period is run explicitly and must match the prediction (tape, first
run, `| 1` count, steps); then n periods are applied at once, keeping at least two blocks V and a first run of at
least 64 + d. Only blocks W made of separators and runs of at least 2 are jumped. `py/validate.py` compares the new
simulator with the 9 December one from a checkpoint (the same tape, `| 1` count and step count after 300 to 2,000
rounds, with and without a block jump; it agreed on all five checkpoints), and `py/verify6.py` repeats that on
every restored checkpoint of the long runs (longrun jobs `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA----cursor-hunt-100x` in the project files).

## First look

Growth class **fixed/sqrt** (left: sqrt, exponent 0.483; right: fixed,
exponent 0.0). After 1,000,000,000 steps: 71,228 cells visited (53,938 left of the
start, 295 right), 35,574 ones.

- left, step 970,211,403: `C>0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- left, step 985,863,915: `C>0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 6.03x10^14 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.03x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 695 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- 400
```

## Whole runs in one operation (25 December 2026)

**No halt in more than 10^2376 steps** (10,408 births of a cursor, 1,623 phases without one, more than 10^1188 rounds;
computed, not proved). This table is one of the cursor-core tables, up to renaming and mirroring. The law of a whole
crossing (a run n becomes 3n, 3n+4 or 3n+8, for n+1 to n+3 rounds) is proved in Lean for lists of any length in the
folder of [`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md), on that machine's table; `py/births.py` there applies it to whole periodic stretches
of the list at once (300 seconds for this run; the step count is a lower bound). For this machine it gives the same
tape as the round-by-round simulator after each operation that ends within the first 6,000 rounds (`py/births.py check`). `1111` stood
at 18 round starts, and the only words directly before a separator were `"1"`, `"0"`, `"11"`, `"10"`, `"00"`; every known halt needs `"110"` or `"1110"`
there. The machine stays **open**.

    python3 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/py/births.py run 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- 300

**Further in C++:** 36,134 births, more than 10^4136 rounds, no halt and never a `"110"` or `"1110"` before a separator
(`c/births.cpp` in the same folder, `run 1RB A 480`). Its random lists say why a halt is unlikely: the word appears
only when the numbers near the front are small (a heuristic, see there).

## Halting odds (26 December 2026)

**About 10^-8 or less** (heuristic). The known way to halt needs two exact stops of a cursor. The sizes are linked by tripling, so near
misses do happen between numbers of 25 digits, but they thin out like 1/log(round), and a halt needs two at once. The measurements, for all 12
machines on these tables together, are in the folder of
[`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md) (`c/births.cpp plant`, `hazard`).

## Pages

- [`pages/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/explainer.html`](../../pages/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/explainer.html)
- [`pages/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/proof-status.html`](../../pages/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/lean/check.sh
python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/tok.py check 3e7
python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/scan.py halts
python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/scan.py run 1e10
python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/relax.py route
python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/relax.py cuts 1-12 20000 2
python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/evencut.py
python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/oddarrival.py run
python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/oddarrival.py stalls
python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/oddarrival.py lean   # regenerates lean/OddArrival.lean
```

## No halt in the first 10^1000 steps, in Lean (27 December 2026)

`far_1 : Runs t1 1000` in [`FarRun1.lean`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/lean/FarRun1.lean): this machine makes 10^1000 steps from
blank tape without halting (`native_decide`, about 80 seconds). The program behind it moves whole crossings of a cursor at once and
follows the meetings of cursors cell by cell; it is proved correct for all twelve machines of the cursor core together. See the same
section in [`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md). The machine stays open.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---`](../1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---`](../1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F; it is this table started in state B

<!-- end of related machines -->
