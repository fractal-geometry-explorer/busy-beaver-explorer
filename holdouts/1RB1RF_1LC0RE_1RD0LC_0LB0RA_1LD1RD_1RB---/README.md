# 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---

bbchallenge id 40361. Halting from blank tape is open. **The machine is a ternary counter, and halting is proved
(Lean, kernel, no hypothesis) to be equivalent to an explicit counter model reaching one pattern.**

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1LC | 0RE |
| C | 1RD | 0LC |
| D | 0LB | 0RA |
| E | 1LD | 1RD |
| F | 1RB | --- |

## What it does

Write `x = 1110` and `a = 10`. Whenever the head, in C, is at the left end of the tape (blank to the left), the tape
is a **counter configuration**

    C> 0 10 x^n0 [1 a^d1 x^n1] [1 a^d2 x^n2] ... [1 a^dk x^nk] 1 0^∞          state (n0; (d1,n1), ..., (dk,nk))

with ternary digits `d_i ∈ {0,1,2}` (least significant first). Consecutive visits from step 2,297:

    (2; (2,10), (2,1), (2,0))   (3; (1,10), (2,1), (2,0))   (4; (0,10), (2,1), (2,0))   (5; (2,9), (1,1), (2,0)) ...

**One bounce is a ternary decrement.** C sweeps right, turning the `x` of the first block and of each group with
digit 0 into pairs `a`, removes one `a` at the first nonzero digit, and the head zig-zags back left (each zig-zag eats
`a a` on its left and leaves an `x` on its right):

    C> 0 10 x^n0 [1 x^(m1+1)] ... [1 x^(mj+1)] [1 a^(e+1) x^n] rest  →  C> 0 10 x^(n0+1) [1 a^2 x^m1] ... [1 a^2 x^mj] [1 a^e x^n] rest

The first nonzero digit drops by one, the zeros below it become 2, every group passed loses one `x`, the first block
gains one.

**Rounds.** A round starts with every digit 2 (value 3^m − 1 for m groups) and counts down; group i is passed
3^(m−i) − 1 times. When every digit is 0 the borrow runs off the right end, the head converts the tape back
(`exhaust`), and the next round starts as `(0; (1,n0+1), (0,n1), ..., (0,n_k − 1), (0,0))`; two bounces later all
digits are 2 again with one more group. With the blocks `c_1..c_m` at the start of a round, while nothing runs out:

    (c1, ..., cm)  →  (3^m + 1, c1 − 3^(m−1), c2 − 3^(m−2), ..., c(m−1) − 3, cm − 2)

This is the "geometric decrements" of the plain run: at the right end, the blocks of pairs `10` (two per `x`) lose
4, 6, 18, 54, 162, ... per round and the front block is 5 + 2·3^m (1463, 4379, 13127, ...).

**Running out and merges.** An exhausted block becomes `(2,0)`, `(1,0)`, `(0,0)` (just `1`). An empty group followed
by a group with digit 1 reads `1 · 1 10 = 1110`: one more `x`, so both join the block before them (an identity of
tapes). Empty groups at the right end act as extra digits: one `(0,0)` is used up (`D`), two stay (an endless supply
of borrows, the "A phase", until the last group runs out), three become `(1,0)` (`F`).

**Halting.** F reads 1 exactly when the borrow meets an empty group `(0,0)` followed by a nonempty group with digit
0 (the head then reads `1 1 1 1`), or by `(0,0), (0, n+1)`, or by two more empty groups and anything else (four
empty groups at the end).

**The cases that do not occur in the run** (proved all the same, so that the model is total):
- every digit `e + 1 >= 1` is decremented the same way (not only 1 and 2);
- a round ending with no group: `(n0; ) -> (0; (1,n0), (0,0))`;
- the borrow meeting one or two empty groups and then a group with digit `e + 2`: the machine turns round there as
  at the end of a round, `(n0; Z, (0,0), (e+2,n), rest) -> (0; (1,n0+1), Z, (0,0), (e,n), rest)` (`Z` the passed
  groups, unchanged; the same with `(0,0), (0,0)`). With digit 2 this leaves `(0,0), (0,n)`: a halt two bounces
  later if `n >= 1`;
- `(0,0), (1,n)` and `(0,0), (0,0), (1,n)` are other spellings of one more `x` / of the group `(0, n+1)`: the model
  first reads the list the way the borrow sees it (`norm`, an equality of tapes).

## What is proved (Lean, kernel; `lean/check.sh` prints ALL CHECKED, no `sorry`)

- `lean/Counter.lean`: `bounce_gen` (one bounce = one decrement, for every n0, every list of passed groups and any
  tape after), `bounce_t1`/`bounce_t2`/`bounce_t3` (empty groups at the end), `exhaust` (end of a round, for any
  number of groups), `merge_mid`/`merge_first` (merges as tape identities), `bounce_halt`. The pieces are generated
  by `py/counter.py` (bbtools.symtm); the inductions over the groups are by hand.
- `lean/Counter2.lean` (12 November): `bounce_any` (the decrement for every digit), `exhaust0`, `mid1`, `mid2` (the
  cases above).
- `lean/Model.lean`: `bounceM`, the counter model as a function on every state; `bounceM_ne_stuck` (it always
  answers `next` or `halt`), `bounceM_next` (a `next` is a run of >= 1 machine steps), `bounceM_halt` (a `halt` is a
  halting configuration); `blank_to_counter` (blank tape reaches `(0; (1,5), (0,0))` at step 403); and

      theorem halts_iff_model :
          HaltsFromBlank ↔ ∃ k, runM k (.next 0 [(1, 5), (0, 0)]) = .halt

  In words: the machine halts from blank tape iff iterating the model's bounce from `(0; (1,5), (0,0))` reaches
  `halt`. Nothing is assumed (axioms: propext, Classical.choice, Quot.sound). The earlier version had the hypothesis
  "the model never gets stuck"; it is gone.
- `lean/Charge2.lean` (7 December): `goodF_step` and `halts_needs_front_merge`, a halt from blank tape needs an
  earlier bounce in which the first group merges into the front block (section "Charges come only from front merges").
- `lean/Frame.lean`, `lean/OldCharge.lean`, `lean/Budget.lean`, `lean/OldCharge49669.lean` (8 December):
  `old_charge_harmless` and `round49669_harmless`, the charged pair made in round 49,668 never causes a halt (section
  "The old charge is harmless for all time").
- `lean/Charge.lean` (13 November): `good_not_halt`, a list in which every pair is neutral (see "Charged pairs"
  below) does not halt at the next bounce.
- `lean/Rules.lean` (sweep rules), `lean/Blank.lean` (halting configurations; no halt in 10^4 / 10^7 steps).

## Evidence (computation)

- `c/cdump.c` reads the counter off the real machine at every bounce; `py/model.py check` confirms the model at all
  87,809 bounces up to step 4·10^9 (trusted).
- `py/model.py random 3000`: one bounce of the model against the machine itself on 3,000 random states, all cases.
- `py/model.py far` (exact integers, many bounces per jump; the jumps are checked against single bounces): 332,875
  rounds, about 10^292 bounces, without a halt or a stuck state (880 s). The list grows to 608 groups. A phases started only
  at rounds 23 and 49,668.

## Charged pairs: what a halt needs (13 November)

Call two neighbouring groups `(d, n), (d', n')` **neutral** when `n ≡ d' + 2 (mod 3)` and **charged** otherwise
(residue `n − d' − 2 mod 3` equal to 1 or 2).

- **A halt needs a charged pair (Lean, kernel).** In a neutral pair an empty group is followed by a digit 1, and the
  two merge. Every halting pattern starts with an empty group followed by a digit 0. `lean/Charge.lean`,
  `good_not_halt`: if every pair of the list is neutral, the next bounce is not a halt, for every `n0`. The pairs
  behind the empty groups that the end-of-round events leave at the very end of the list (`[X, (0,0)]`,
  `[X, (1,0)]`, `[X, (0,0), (0,0)]`) are exempt: this is the "tail" of the earlier notes, and it turns out to need
  no size argument.
- **Where a charge comes from (checked on all small states, not proved).** A decrement changes `n` and `d'` of
  every pair by the same amount mod 3, and when a group runs out in a neutral pair the merge leaves the residues
  of the pairs around it as they were, so a charge stays on its block. The only new pair is made at the end of a round, `(1, n0+1), (0, m1+1)`, and it
  is neutral exactly when `n0 ≡ 1 (mod 3)`. `n0 + d1 ≡ 1 (mod 3)` holds from the start and is kept by every
  bounce except one in which the first group runs out and merges into the front block. `py/charge.py exhaust`
  checks all three statements on every good list of up to 6 groups with digits < 3 and blocks < 5 (230,592 states).
- **In the run (observed, `py/charge.py run 50000`).** The first group runs out in rounds 22, 183 and 49,668.
  The first two leave `n0` right by the end of the round. Round 49,668 is the second "A phase": the last group
  runs out at the end of a round, two empty groups stay at the end and supply borrows without end, and the counter
  wraps round millions of times while the groups at the right end are used up one after the other. In those wraps the
  whole front of the list runs out, and round 49,669 starts with a **charged pair of residue 1**. It has been there ever since (seen to
  round 255,000, `py/charge.py run 255000`, 9 minutes): the charge sits on one block of about 1.3·10^113 copies of `x`, 214th from the right end.
- **What the charge means.** If the charged block runs out while the group after it is nonempty, the borrow finds an
  empty group followed by a digit 0, which is the first halting pattern. So **the model halts if that block ever
  runs out before its right neighbour does** (read off the definition of the model; for residue 2 the turn `M1`
  comes first and the halt two bounces later).
- **Why it has not happened, and will not soon (heuristic).** A group with p − 1 groups to its right loses
  3^(p−1) per round (the last group 2). At that rate the charged block lasts 3·10^11 rounds and its right neighbour
  1.9·10^11 (the table printed by `py/charge.py run`), so the neighbour would go first, and a group that runs out
  in a neutral pair merges the group after it into the group before it, here into the charged block. The charged
  block is also fed from the left: the young groups born at the front run out sooner (the three to its left would last 10^7 rounds at
  round 255,000) and the last of them merge into it. The first event among the 213 groups to its right is due about 1.9·10^7 rounds
  later, when the second group from the right end (5.7·10^7, losing 3 per round) runs out. A round costs 3^m bounces
  with m > 200 groups, and `py/charge.py` does about 400 rounds a second; the round-skipping simulator of the next
  section follows it further.

So the earlier guess, that a halt would have to come from the tail during an A phase, was wrong: the tail is
harmless, and the A phases matter because their wraps empty the front of the list and can leave a charge there.

## Round-skipping run to round 33,199,619 (13 November, trusted)

`py/skip.py` keeps the state at the start of each round. Between events the group with q groups to its right
loses exactly 3^q per round (the last group 2), so the groups at the right end are stored as "size at some round"
and never touched; only the young groups at the front are run bounce by bounce, against a single counter that
stands for all the groups behind them. When a group is about to run out, or anything other than a plain decrement
happens, the round is done by the exact model (`py/model.py`). A halt is only ever reported by the exact model.

- **Test.** `py/skip.py test 60000` compares every round start with the exact model from the first round to round
  60,000 (59,997 agree, none differ; 58 rounds were handed to the exact model, among them the A phase of round
  49,668). The same from saved exact states at rounds 49,660 and 100,000, 3,000 rounds each.
- **Run (observed).** No halt up to round 33,199,619 (about 2.5 hours in all). The one event behind the front:
  in round 19,080,842 the second group from the right end ran out, as forecast, and the last three groups merged
  into one. This was not an A phase and it made no new charge. There is still exactly one charged pair, residue 1,
  now 212th from the right end instead of 214th.
- **What the event did to the race.** With two groups fewer on its right, the charged block and its neighbour
  both lose 9 times less per round. At round 33,199,619 the charged block (114 digits) would last 2.7·10^12 more
  rounds and its right neighbour 1.7·10^12, so the neighbour would still go first. The eight groups at the right
  end have between 1.0·10^8 and 5.5·10^8 rounds left at their present rates, so events of this kind recur about
  every 10^8 rounds, and each one that removes groups stretches the lifetimes again. On this one observation the
  charged block's remaining life grows faster than the round count; nothing about that is proved.
- **Speed.** The front that has to be simulated grows like the square root of the round count (6,034 groups at
  the end), so the cost grows like rounds^1.5: 5·10^6 rounds took 8 minutes, 3.3·10^7 took 2.5 hours. Reaching
  10^9 rounds needs the front in closed form as well.

## For later

- ~~`good` is preserved by every bounce as long as `n0 + d1 ≡ 1`~~: done, `lean/Charge2.lean` (7 December).
- The front in closed form. `py/skip.py` skips the groups at the right end but still simulates the young groups
  bounce by bounce; a closed form for their cycle (a new first group, the one before it left with 2 and merged)
  would take the run to the 10^8 to 10^12 rounds on which the charged block's fate (and the charges of later A
  phases) is decided.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/lean/check.sh
gcc -O2 -o cdump holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/c/cdump.c && ./cdump 4000000000 1 > m1c.txt
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/model.py check m1c.txt
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/model.py random 3000
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/model.py far 880
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/counter.py      # the symbolic pieces of Counter.lean
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/charge.py exhaust   # neutral lists: no halt, and where a charge can be made
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/charge.py run 50000 # the charge made in round 49,668 (40 s)
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/skip.py test 60000    # round skipping against the exact model (45 s)
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/skip.py run 33200000 # the event of round 19,080,842 (about 2.5 hours)
```

## Long accelerated run (16 November 2026)

**Trusted, bounded: the counter model does not halt in its first 561,525,639 rounds** (up from 33,199,619).
`py/cycle.py` is built on `py/skip.py`. It runs the young groups at the front *symbolically*. A round is executed
on affine forms `a + b·j + c·e`, and a comparison counts only when it is decided over the whole box. When the front
repeats with a linear drift (plus one geometric term, `e_(t+1) = λ e_t + λ t + λ`), K rounds are skipped at once.
The largest safe K is found by a binary search against the next due event of a group behind the front. Rounds the
symbolic run cannot decide go to the exact `skip.py` step, and rounds with any event go to the exact model
(`py/model.py`). A halt can only be reported by the exact model.

- **Tests.** Round starts were compared with `skip.py`:
  - rounds 1 to 300,000: 299,997 agree, 58 rounds went to the exact model;
  - from a saved state at round 41,649,462: 697 landing points over 303,752 rounds, 87 skips;
  - 0 mismatches in both.
- **Run.** From round 41,649,463 it ran 2,400 s on one core and reached **round 561,525,639**. 89,753 skips
  covered 519,148,318 rounds, and only 2 rounds went to the exact model. There was no halt. At the end there are
  24,728 groups and still exactly one charged pair (residue 1). That pair now sits 208th from the right end (it
  was 212th at round 4.2·10^7), because groups at the right end ran out and merged, as forecast. The last three
  groups are 28,438,654,666, 1,034,336,182 and 3,165,622,247.
- **Why the decisive event is still out of reach.** The charged block's fate is decided about 2.7·10^12 rounds out.
  The front that must be held grows like the square root of the round count, and so do its digits. The skips make
  the cost per round small, but memory and the time per skip still grow with the front. The checkpoint is already
  61 MB at 2.5·10^4 groups, so the front would need about 10^6 groups at 10^12 rounds. That needs a closed form for
  the front's cycle, not a faster simulation (see "For later").

```sh
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/cycle.py test 300000              # vs skip.py
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/cycle.py run 1000000000000 3600 START.pkl CKPT.pkl
```

## The right part on its own, and the next deciding event (21 November 2026)

**Result: the next event that can decide halting is an A phase in round 16,952,683,091, about 30 times the round
count reached so far, not the race of the charged block about 2.7·10^12 rounds out. Up to that round the charged
pair cannot halt the model. Its outcome depends on the young groups at the front, which no run has reached yet.**
Halting is still open, and the trusted bound stays at round 561,525,639.

**The right part is autonomous.** In every round a group with q groups to its right is passed exactly 3^q − 1 times
(the last group twice), whatever lies to its left. So the charged block X and everything right of it evolve on their
own. The groups left of X act on it only through merges, and a merge only adds to X. `py/rightpart.py` runs that part
alone. Two neutral sentinel groups, whose lifetimes are a million times X's, stand in for a front that survives;
after every round everything left of them (the new front block) is deleted, so nothing is fed into X. Between
events, whole runs of rounds are done in closed form (each group loses K·3^q). Every round in which some group may
run out is run by the exact model (`py/model.py`), so events, A phases included, are exact. Check:
`python3 py/rightpart.py test 60000` splits off the last 30 groups at round 2,000 and compares the groups right of
X with `py/skip.py` at every round start up to round 60,000 (58,000 rounds, through the A phase of round 49,668):
no mismatch.

**The run from round 561,525,639** (`python3 py/rightpart.py run STATE.pkl`, seconds):

| round | event at the right end | groups X..end |
|---|---|---|
| 906,304,366 / 906,304,367 | D, the last groups merge | 208 → 206 |
| 14,812,159,822 | D D | 206 → 205 |
| 16,952,683,090 | D | 205 |
| **16,952,683,091** | **A, F, D**: the last group runs out with two empty groups behind it, and the counter wraps about 4.6·10^12 times with no new front block | 205 → 201 |

Up to round 16,952,683,091 the front cannot reach X. X's left neighbour has a lifetime of 8·10^10 rounds, and
merges and right-end events only lengthen it. So the X..end part computed here is the real one, and X keeps a
lifetime about 1.6 times its right neighbour's (5.9·10^15 against 3.7·10^15 rounds). The charged pair cannot halt
before the A phase.

**The old charge on its own (zero feed, past the A phase).** Continued with nothing fed into X, the run goes through
20 more A phases (128 events in all, 1.4 s) and all the right-end merges until only 5 groups are left, near round 9.2·10^108. X outlives
its right neighbour throughout, by a factor of 1.59 to 2.16 in lifetime, and then the charge disappears into the
end of the list. The real block always holds at least as much as the zero-feed one, as long as some group survives
to its left through every A phase (in an A phase every death of a front group lengthens the lifetimes of all
groups to its left by 9, so the front is never used up; observed, not proved). So the charge made in round 49,668
is not the danger.

**Where a halt could come from.** New charges are made at A phases: in the wraps the first group runs out and is
merged into the front block, which can break n0 + d1 = 1 (mod 3) (see "Charged pairs"). The A phase of round
16,952,683,091 needs the exact front at that round. `py/cycle.py` does about 1.7·10^5 rounds a second at 25,800
groups and slows down as the front grows, so it would need about 40 hours to get there; a closed form for the
front (`For later`) is still the missing piece.

**Forecast (heuristic).** `python3 py/rightpart.py probe STATE.pkl FRONT.pkl OUT.pkl` puts the front of a
`cycle.py` state (here round 613,061,665, 25,614 front groups) in front of the right part as it is just before the A
phase, and runs that round with the exact model (26 minutes). In the A round the list goes from 25,819 to 25,782 groups (33 of the front, 4 at the right end). Then
n0 + d1 = 2 (mod 3), and at the next round end a new charged pair is born at the front. Its left block is the
newborn front block, with a lifetime of about 6.6·10^22 rounds, ten times its right neighbour's (5.4·10^21).
`py/skip.py` from there: 100,000 rounds without a halt, with two charged pairs, the new one at the front and the old
one at position 201 from the right. So the A phase of round 16,952,683,091 is expected to repeat what happened in
round 49,668: a new charged block that is far longer-lived than its neighbour. That is a forecast on today's front,
not on the front of that round.

## The A phase of round 16,952,683,091, run exactly (23 November 2026)

**Trusted, bounded: the counter model does not halt in its first 16,952,683,091 rounds** (up from 561,525,639),
and it passes the deciding A phase of the previous section without a halt; the A phase makes a new charged pair at the front.

- **Run.** `py/cycle.py` resumed from round 613,061,665 (25,822 groups) and reached round 16,952,683,090 in
  about 33 hours on one core. Two right-end events on the way were exact-model rounds: the last group ran out near
  round 1.481·10^10 and the groups at the right end merged, with no halt. The list grew to 135,700 groups. The A
  round itself could not be done by `cycle.py`: `model.jump` keeps the prefix values `L[i]` of the whole list, which
  is O(m) integers of size 3^m, and the process ran out of the 15 GB of memory there, twice.
- **`py/aphase.py`** does those rounds with `jump_fast`. It gives exactly `model.jump`'s result, and the module
  docstring has the argument. It only computes the low k digits, where 3^k is the first power above the jump length.
  Above k a borrow moves through the zero digits, so only the counts it passes change, and every division is by 3.
  Tests:
  - `aphase.py test 300000`: 300,000 random states, 0 mismatches.
  - 8 jumps on a real 25,782-group state, the actual one and one with the last group emptied as in an A phase, all
    equal to `model.jump`; 0.07 to 0.4 s each instead of 8 to 28 s.
- **The A round** (round 16,952,683,090 to 16,952,683,091, 42 jumps, 17 minutes):
  - Events: E, A, F, D, then a normal round start.
  - 37 groups ran out and the list went from 135,700 to 135,663 groups.
  - The groups at the right end afterwards agree with what `py/rightpart.py` computed for them on 21 November, as
    they must.
- **A new charge, at the front (corrected 23 November).** At the round start right after the A round, the only
  charged pair is still the one from round 49,668 (now 201st from the right end). But that state has n0 ≡ 1 and
  d1 = 2, so n0 + d1 ≡ 0, not 1 (mod 3). The end of the next round makes a pair of residue 2 at the very front:
  at round 16,952,683,092, one more exact round, the charged pairs are (135,664th from the right, residue 2) and
  (201st, residue 1). So the forecast of the previous section was right: this A phase made a new charge. Its left
  block is the newborn front block, lifetime about 2^75 rounds, and its right neighbour's is about 2^71.6. If
  the new charged block ran out before that neighbour, the model would halt. The sizes say the neighbour goes
  first, as with the round-49,668 charge, but that is a heuristic, not a proof. (The first version of this section
  said "no new charge". It had only looked at the state before that round end.)
- **Next deciding event.** `py/rightpart.py run` from the new state lists the right-end events. Before round
  1.636·10^16 there are only merges, and the next A phase is in round 16,359,800,336,602,988, a million times further
  than this run reached. At about 1.5·10^5 rounds a second, `cycle.py` cannot get there. That needs the front in
  closed form ("For later").
- **Files.** `py/aphase.py`. The states are in the project files under `countdown-hunt/1RB1RF_run/` (`ckpt.pkl`,
  1.8 GB, round 16,913,371,741; `postA_round16952683091.pkl`); they are too big for the repository.

Reproduce: `python3 py/aphase.py test`; from a `cycle.py` state at round 16,952,683,090,
`python3 py/aphase.py run preA.pkl postA.pkl` (17 min, about 4 GB).

## The front in closed form, and why the next A phase is out of reach (23 November 2026)

**Result: the front has a closed form, the lifetime model below, and it matches the exact model. But the exact
model reads about one more bit of the young groups' sizes at every cycle break, so no closed form with bounded
precision can follow the exact run to the A phase of round 16,359,800,336,602,988, and an exact run cannot get there
either. The state would hold about 10^16 bits. What can be said about that A phase is that it cannot halt (an
argument, not a run). Whether it makes a third charged pair is decided by the young front, which no computation
here can reach.** The exact run was extended to round 19,437,497,185 with `py/cycle.py`: 2,484,814,094 rounds from round 16,952,683,091 (about 1.2 h of run time), 145,285 groups at the end, charges still [(135664, 2), (201, 1)], no exact-model round, no A phase, no halt. The state there is 2.1 GB and grows linearly with the round (checkpoint cycle_round19437497185.pkl in countdown-hunt/1RB1RF_run/).

**The lifetime model.** Give a group with q groups to its right and size n the lifetime l = n / 3^q (in rounds;
it loses exactly 3^q per round, `skip.py`). Measure the time inside a round, t, from 0 to 1. The borrow passes that
group evenly, so every lifetime falls by 1 per unit of t, and the front block n0 grows by 1 in the same unit. When
group j runs out at time t, it and its right neighbour (digit 1) merge into the left neighbour. The groups left of
j then have two fewer groups to their right:

    l_(j-1) <- 9 l_(j-1) + l_(j+1),     l_i <- 9 l_i for i < j-1 and for the front block,     j, j+1 removed.

At t = 1 the front block becomes the newborn group. One death at time t gives a newborn of 1 + 8t. The two-round
cycle of `cycle.py` is [1, 0, X, Y] -> [1, X+8, Y-1] -> [1, 0, X+7, Y-2]. The model leaves out terms of relative size
3^-q except one, and that one drives everything. In the cycle the aged newborn has an exact small size c, and the next
newborn has 3^q + 8c + 8. A single group j of size s gives newborn 3^(m-2) + 8·3^(j-1)·s + 7·3^(j-1) + 1 (checked on
synthetic rounds with `rightpart.exact_round`). So the aged newborn's lifetime c / 3^q grows 8-fold per cycle from
about 3^-m: c = (c0 + 8/7)·8^k − 8/7. After about 0.53m cycles it reaches 1 and the cycle breaks (a "blow-up"),
unless some other group runs out first. Each blow-up adds a level to the front. This is why the list grows like
sqrt(rounds): a blow-up comes every ~1.25m rounds and adds about one group.

**Implementations and tests.**

- `py/front.py lmtest`, in Python with fixed point 2^-P and the 3^-m seeds, against `skip.py`:
  - from round 20,000: 29,667 round starts (up to the A phase of round 49,668), 0 mismatches, worst relative
    error 3·10^-8;
  - from round 10^6 (P = 1900): 50,000 round starts, 0 mismatches, 2^-188.
- `c/front.c` is the fast version. It uses 256-bit fixed point (2^-128) and keeps the chain exactly as (c0, k) in
  quad precision. Groups that cannot run out before the horizon are merged into frozen runs. The cycle is skipped K
  cycles at a time. The right-end events from `rightpart.py` enter as global ×9 events. `py/front.py test` compares
  it with `skip.py`:
  - from round 21,800: 20,000 consecutive round starts, 0 mismatches (worst 10^-10);
  - from round 20,000: 23,173 round starts;
  - from round 10^6: 75,200 rounds (every 50th);
  - after that the two drift apart.
- On the real list (135,664 groups, from round 16,952,683,092), `front.c` gives the same young front as the exact
  run (`cycle.py`): the same number of groups, lifetimes within 5·10^-15, at +2.0·10^6, +4.0·10^6 and +6.1·10^6
  rounds. At +8.2·10^6 the error is 3·10^-8, at +1.0·10^7 it is 0.16, and after that the two fronts differ.
- Speed: in 300 s `front.c` covers 1.3·10^12 rounds (the list grows to 1.19 million groups, about 1.05·sqrt(rounds)
  as in the real run). To 1.6·10^16 it would need about 8 hours. That run would describe a typical front, not the
  real one.

**Why it drifts: the exact model is sensitive.** `py/front.py chaos R0 N` adds to every young group except the two
that carry the chain a random multiple of 3 below 2^-128 of 3^q, so each lifetime moves by less than 2^-128 rounds.
It then runs the exact model twice.

| start | groups | difference reaches 2^-42 | about O(1) |
|---|---|---|---|
| round 20,000 | ~150 | after 21,000 rounds | |
| round 10^6 | ~1,050 | | after ~100,000 rounds |

That is one to two bits per blow-up, at both sizes. (A single perturbed group, as in the first tries, can stay
quiet for a million rounds. The amplification goes through the front.) Up to round 1.6·10^16 there are about
2·10^8 blow-ups. A faithful run would need about 2·10^8 bits per front value, which is the size of the exact integers
themselves (3^m with m ~ 1.3·10^8 groups). The exact state there has about 10^16 bits, and the 4·10^9 events of
the run would each act on numbers of that size. So neither an exact run nor a bounded-precision closed form reaches
that round. A faster method would have to find structure in the low digits themselves.

**What can still be said about the A phase of round 16,359,800,336,602,988 (argument, not a run).**

- *The right end.* The right part is exact (`rightpart.py`). From round 16,952,683,092, groups disappear at the right
  end in five rounds (each a ×9 for everything left of it): 22,942,956,308,407, 61,099,052,331,890,
  61,236,386,801,232, 1,255,967,991,009,204 and 3,642,120,303,309,682. The A round starts at round
  16,359,800,336,602,987 with last groups (..., 1.985·10^21, 1). So its wraps last about 6.6·10^20 wraps, every
  lifetime falls by that much, and nearly all groups younger than that die in it.
- *The old residue-1 charge.* With nothing fed into its block, the exact right part goes through that A round
  (E, A, F, D, no halt). The block's lifetime goes from 2.8·10^22 to 1.9·10^26, and the charge is still there.
  Feeding only enlarges the block.
- *The new residue-2 charge* (from round 16,952,683,092). Its block has lifetime 1.81·10^22 (2^73.9), and only
  merges and ×9 change that, both upward. That is far more than 1.6·10^16 rounds plus 6.6·10^20 wraps, even if a
  wrap cost 9 rounds' worth. So it cannot run out before or in that A round. In an A phase it can instead be merged
  into n0, when the groups in front of it all run out as first groups; the charge then disappears, which is not a
  halt.
- *The young front* has no charged pair: a first group never runs out in a normal round, since the newborn has
  lifetime ≥ 1. So a halt up to the end of that A round would need one of the two charged blocks to run out, and
  neither can. **Up to round 16,359,800,336,602,988 the model does not halt.** This rests on that argument and on
  "charges are only made at first-group merges", which is checked exhaustively on small states.
- *A third charge?* In the exact A round of 16,952,683,091 only 2 of the 37 deaths were first-group merges into
  n0, at the very start of the wraps, and the second broke n0 + d1 ≡ 1. So the new charge is decided by the first
  few front groups when the wraps start: the phase of the cycle and the chain at round 16,359,800,336,602,987. Small
  test lists with different front shapes in front of the exact right part gave all outcomes: a new charge, no new
  charge, or the residue-2 block merged into n0. Since that front is chaotic, this is a coin toss that no
  computation here can call.

**Files.** `py/front.py` (model, tests, the input writer for `front.c`, `chaos`) and `c/front.c`. In `py/cycle.py`,
the skip length is capped at 2m + 8 cycles when the geometric term grows (λ > 1). At the state after round
16,952,683,091, `ecount(λ, 2^40)` filled the memory. Skips are still verified symbolically, so the capped program
gives the same rounds (`cycle.py test 100000`: 8,237 round starts agree).

```sh
gcc -O2 -o front holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/c/front.c -lquadmath
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/front.py lmtest 20000 30000 600
FRONT_EXE=./front python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/front.py test 21800 20000 1
python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/front.py chaos 20000 25000 128
```

## Charges come only from front merges (Lean, 7 December 2026)

**Result (kernel, `lean/Charge2.lean`): the machine halts from blank tape only if the counter model's run passes a
front merge first, a bounce in which the first group runs out into the front block.** This proves for every size
what "Charged pairs" above checked on small states.

- `goodF n0 G` is the invariant: every pair of neighbouring groups is neutral up to the free tail (`good` of
  `Charge.lean`), every digit is at most 2, and n0 + d1 ≡ 1 (mod 3), which is not asked when every group is empty
  (in the A phases the borrow lives on the empty groups at the end, and there the condition fails harmlessly).
- `frontMerge G`: G starts with `(0,0), (1,n)` (which `norm` merges into n0) or with `(1,0), (1,n)` (whose
  decrement leaves `(0,0), (1,n)` and merges it the same way).
- `goodF_step`: a bounce from a `goodF` state that is not a front merge leads to a `goodF` state. The proof follows
  `norm` (`norm_inv`: merges inside the list keep pairs neutral, and `(0,0), (0,0), (1,n)` never occurs in a good
  list) and then every case of `term`: the end of a round, a decrement with and without the merge behind passed
  groups, the borrow running into empty groups at the end; the turns `mid1`/`mid2` and every halting or stuck case
  are not reached from a good list with digits at most 2.
- `halt_needs_front_merge` and `halts_needs_front_merge`: with `good_not_halt`, `halts_iff_model` and
  `start_goodF` (the state at step 403 is good), a halt from blank tape needs a state on the way with `frontMerge`.

Front merges do occur in the run (rounds 22, 183, 49,668 and the A phase of round 16,952,683,091), so this does not
decide the machine. It turns the picture of "Charged pairs" into a theorem and locates the danger exactly: what can make
a halt is a charge left by a front merge, and the run has two such charges now (residue 1 from round 49,668, 201st
from the right end; residue 2 from round 16,952,683,092, at the front). Lead item 15 of 7 December asked to prove
that "the one charged pair" is harmless. That premise is out of date: the 21 to 23 November sections already show
the round-49,668 charge is harmless on its own (zero-feed run to about round 9·10^108), a second charge was made in
the A phase of round 16,952,683,091, and whether the A phase of round 16,359,800,336,602,988 makes a third one
depends on a front that no computation here can reach. So the entry is a question about the orbit, not a lemma.

    . /etc/profile.d/lean.sh && holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/lean/check.sh

## The old charge is harmless for all time (Lean, 8 December 2026)

**Result (kernel, `lean/OldCharge49669.lean`): the charged pair made in the A phase of round 49,668 never causes a
halt.** The zero-feed run above showed this only as far as about round 9·10^108, and only under an observed premise
(the front is never used up). The proof needs neither.

- **The frame (`lean/Frame.lean`, `frame`).** Split the list as `L ++ (d, x) :: S` with `x > 0`. One bounce either
  leaves `S` alone and does not shorten the block, or the borrow arrives at the block: then the block loses at most
  one, and `S` makes one bounce of its own, `sstep S` (the model's bounce on `S` with front block 0, dropping a new
  empty front group). The third case is that the block is merged into the front block. A halt is a halt of
  `L ++ [(d, x)]` alone, or of `S` on its own. So `S` evolves autonomously, one step per arrival, whatever happens
  to its left.
- **The budget (`lean/OldCharge.lean`, `old_charge_harmless`).** `reach B S` says `S`, followed by `sstep`, becomes a
  free tail (`freeS`: nothing left that a pair could halt on) after at most `B` arrivals. If `reach B S` and the
  block holds more than `B`, then before any halt there is a bounce where the block is still nonempty and the halt
  is caused by `L' ++ [(d', x')]` alone, or `S'` is already a free tail, or the block went into the front block. In
  all three cases the pair is not what halts.
- **The orbit of S (`lean/Budget.lean`, checked by the kernel).** The 213 groups right of the charged block at
  round 49,669 need `B0` ≈ 8.1·10^112 arrivals to become a free tail, and the block holds `X0` ≈ 1.28·10^113,
  1.57 times as much. Following S bounce by bounce is out of the question, so the checker `moves` takes three kinds of
  steps, each proved sound: K whole rounds at once when every digit is 2 (`rounds_ssteps`), a jump of D decrements of
  the ternary counter when no group runs out on the way (`jump_ssteps`), and a single `sstep`. 786 moves (90 round
  skips, 336 jumps, 360 single bounces) end at `[(1, 0)]` with the budget used exactly. The kernel evaluates them in
  8 segments of 100 moves (`Seg49669_*.lean`, about 2 minutes and 4 GB each at most) between checkpoints written by
  `py/budget.py` (`Ckpt49669.lean`).
- **Trusted link.** The state of round 49,669 (`Data49669.lean`: N0 = 2, the block (2, X0), the 213 groups S0) came
  from `py/skip.py`, the round-skipping simulator checked against the exact model. Since 27 December Lean reaches it from blank
  tape (`reaches_49669`, next section). `old_charge_49669` itself holds for any list ending in a block of length at least `X0` followed by `S0`.
  Axioms: propext, Classical.choice, Quot.sound.

What this does not decide: the residue-2 charge made in the A phase of round 16,952,683,091 sits at the front, in the
`L` part, and is untouched by this result. Whether a later A phase (the next is in round 16,359,800,336,602,988)
makes a third charge is also open.

    python3 holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py/budget.py write   # B0 < X0, the data files (2 s)

## A fast run in Lean: no halt in 10^2,000 steps (27 December 2026)

**The program (`lean/Fast.lean`).** The list of groups is kept in two parts. `A` holds the groups at the front, as they are. `cs` holds the groups
behind them that last for many rounds. For these only the length at some round, the number `K` of rounds since then and the value `R` shown by the digits are
kept, because a group with q ≥ 1 groups behind it loses exactly 3^q per round. A move is a jump to the last value of the counter before a group of `A` runs
out (`low`, `jmp`), the bounce in which that group runs out and the next one joins the group before it (`merge`), the end of a round (`rend`, three
bounces), or a group moved from one part to the other. `A` has one or two groups most of the time, so a round costs about 3.5 moves, whatever
the length of the list.

**Proved (`lean/FastOk.lean`, kernel).** `step1_ok`: every move is a run of the machine, for every state. `front_le`: a front block of n words
`1110` takes at least n steps from blank tape. Together (`far_ok`): if the program runs k moves without an answer `none` and ends with a front block of at least B
words, the machine does not halt in its first B steps.

**Results.**

- `no_halt_kernel`: no halt in the first 10^20 steps (kernel).
- `no_halt_long` (`lean/FastLong.lean`, native_decide, about six minutes): **no halt in the first 10^2,000 steps**. These are 55,978,050 moves and about 16,000,000
  rounds, with 4,192 groups at the end. The trusted run of `py/model.py far` had 332,875 rounds, about 10^292 steps, in 15 minutes; this program needs 3 seconds for them.
- `reaches_49669` (`lean/Link49669.lean`, native_decide, one second): the machine reaches the state of round 49,669 in `Data49669.lean` from blank tape. So
  `round49669_harmless` is about the machine's own run, and `halts_iff_49669` holds: the machine halts from blank tape iff the model halts from that state.

The runs of `py/cycle.py` to round 19,437,497,185 go further and stay trusted.

## Pages

- [`pages/holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/explainer.html`](../../pages/holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/explainer.html)
- [`pages/holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/proof-status.html`](../../pages/holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/proof-status.html)
