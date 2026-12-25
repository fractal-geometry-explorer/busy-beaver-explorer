# Fronts as counters and pushdown systems (21 December 2026)

Item 16 of the 21 December brainstorm: model two fronts by their distance as a one-counter automaton and check it
exactly with post*. Built on the stack model of [STACK.md](STACK.md) (`py/stack.py`, `pass_map`). Two models, both
computed exactly over **every** gap or terrain at once, both with an independent re-check of the result:

| model | file | control | stack | result |
|---|---|---|---|---|
| two tokens and their gap | `py/onecounter.py` | (c, left token, right token) | the gap, in copies of X | 26 pair states and 23 single-token states reachable from every gap; **no halt**; the only way out is two fronts cancelling (`3 3` becomes plain X) |
| one front crossing walls | `py/terrain.py` | (c, the window around the front) | the terrain ahead, any word over {X, W} | **closes**: 544 window states at R = 4 (208 at R = 3), no halt, no second front, no event of any kind |

Tokens are as in STACK.md: X = `1 3`, the wall W = `1 4` (the plain separator), fronts `3 1`, `1 1`, `3`, `1` (and
the rarer words a meeting or a wall crossing makes: `0`, `2`, `4`, `3 2`, `1 2`, `3 1 1 4`, ...). The post* engine
is `tools/py/pdsexit/generic.py`, a rule-function version of `pds.py` with a one-counter front end.

## The rules, for every gap

`python3 py/onecounter.py`. Two tokens alone in a long run of X, `c X^A w1 X^g w2 X^B`, one trip = `pass_map`.
For g >= 6 every trip changes g by a constant that depends only on (c, w1, w2) (measured for g = 6 to 29 and two
sizes of A, B; inside a run of X the transducer of `pass_map` is in the same state at every copy, so only the ends
of the gap move). The table, per arrival of a trip at `w1`:

- **A front is a base-4 digit.** Its word cycles `3 1 -> 1 1 -> 3 -> 1 -> 3 1`, one step per arriving trip, and
  it lets the trip through to the next token only at `1 1`: one arrival in four. (A trip does cross the word `1`,
  as STACK.md counts it, but the cells after an odd-length front are read out of step and the trip turns at once.)
  In the real run (trips 20,000 to 40,000) the first front changes on every trip, the second on 0.250 of them,
  the third on 0.054: about 1, 1/4, 1/16. So the fronts are the digits of a base-4 counter, not a binary one.
- **Gaps.** Front then front: -1 per four arrivals. Front then wall: -2 per four arrivals. Wall then front: +1 per
  arrival at the wall. Wall then wall: 0. A wall always lets the trip through.
- **So the X between two consecutive fronts only shrinks.** With walls in between the changes add up to the same
  -1 per four arrivals at the left front (a front-wall gap loses 2, the wall-front gap at the far end gains 1, the
  walls between keep their distances). In the real run the X count between the first two fronts falls by exactly 1
  on 15,588 of 60,000 trips, stays on 44,090, and jumps only at births and merges. Every front therefore catches the
  next one: front k meets front k+1 after about 4^k times their distance in trips, and the two merge. The X come
  from the left end, where the head's run grows.

## Meetings, for every gap

post* from the 11 kinds of pairs that occur in the real run (front-front, front-wall, wall-front, wall-wall), each
with every gap from 0 up, reaches 26 pair states and 23 single tokens (`0`, `2`, `4`, `3 2`, `1 2`, `3 1 1`,
`3 1 1 4`, `1 4 1 1`, ...); a single token can split into a pair again, which is followed too. Nothing halts.
The only configuration that leaves the model is `c=1, 3 3`, which becomes plain X on the next trip (two fronts
cancel). This agrees with the meeting table of the thread "Prove F09's bouncer region by region"
(`decode/fronts/meeting_table.txt` there: gaps 0 to 4, every phase pair, each pair ends as one front or vanishes).

**Isolation.** With any of 12 tokens (`14 31 11 3 1 0 2 4 1411 3114 1114 1414`) placed 3 to 6 copies of X away on
either side, every one of the 479 reachable (state, gap) pairs moves exactly as when alone, or not at all when the
left neighbour keeps the trip away (`onecounter.isolation2`). At distance 2 there are differences. So the pair
model is exact for pairs with nothing else within 3 copies of X.

## One front through any wall terrain

`python3 py/terrain.py [R] [CAP] [--validate]`. Between two fronts the word holds only X and walls. Walls keep
their distances and never stop a trip, so the terrain ahead of a front is unchanged until the front reaches it;
behind the front, a wall's distance to it only grows. The front's future therefore depends on its word, the tokens
near it, and the terrain ahead. As a pushdown system: control = the window from the last token less than CAP
copies of X behind the front to R symbols past it; stack = the rest of the terrain ahead (X and W, nearest on
top; the bottom stands for X forever); one rule = one trip on the window, then refill from the stack. Starts: the
four front phases on every terrain `(X|W)*`.

At R = CAP = 4 post* closes with 544 window states and no event: the front never halts, never splits into two
fronts and never needs more than its window, whatever walls lie ahead (packed walls, `1 4 1 4`, included). The
front words it passes through are `1 1`, `3`, `3 1`, `1`, `4`, `0`, `3 2`, `2`, `1 2`; `0` is one of them, so
a `0` front made by a wall crossing is harmless here. `--validate` runs 300 random terrains (wall gaps 0 to 8,
up to 30 walls, 400 trips each) directly with `pass_map` and compares every trip with the model's window: 24,895
trips agree.

## What this does and does not cover

Covered exactly, for all gaps and terrains: two tokens alone (nothing else within 3 copies of X), and one front
with only walls around it. Both rest on two checked but not proved facts: the large-gap rule is uniform (measured
on g = 6 to 29), and tokens 3 or more copies of X away do not matter (checked as above).

Not covered: the left end (a wall walking to the head, births of fronts there), the right end (the packed
`1 4 1 4 ...` tail and the blank tape), and three or more fronts within reach of each other at once (the first
three fronts do meet at gaps 0 and 1 in the real run). The halting configuration `0, 0, c>=1` can only come from
one of those. A next model: the window around the first front with the whole rest of the word on the stack,
fronts there kept as one symbol of unknown phase (sound, because a front on the stack is only reached through the
window), under a regular constraint on how close fronts on the stack may be. Without such a constraint the stack
would allow a `0` front with no X before it, which halts in random words (thread "Prove F09's bouncer region by
region"); with it, the constraint itself has to be shown to hold, which is where the distance law above (every
gap between fronts shrinks by one per four passes of the left front) would be used.

## Several fronts at once (24 December 2026)

`py/cluster.py`. The next step named above: a window around the leading front that holds its whole cluster
(every front within R symbols of the one before), and the rest of the word on the stack, fronts included. A
trip only reaches what lies after a front when that front lets it through, so each cluster further on runs, at
the trips that reach it, as its own window would; and the head value c does not change any window (checked on
all 544 windows of `terrain.py`). The step is validated: random words with 2 to 4 fronts and random walls (4,379
trips) and the real run away from the left end (2,869 trips) agree with the model window by window.

What the stack may hold decides everything:

- **Later fronts alone and at least 12 symbols apart** (`--spaced 12`): post* closes in about 80 seconds with
  57,168 windows, never more than two fronts in one, and no halt. But the real run breaks the assumption: after
  the leading cluster, consecutive fronts come within 1 symbol of each other (every third trip from 1,000 to
  40,000: 10,728 samples with two or more later fronts, 760 of them with a gap under 5). Fronts 2 and 3 meet while front 1 is still far behind. So this
  decides nothing.
- **Later clusters as any reachable window** (the stack language built from the windows found, iterated): sound
  by the remark above, but the first round did not finish in 13 minutes (over 5 GB). The language lets clusters
  follow one another at distance R + 1 without end, and the window keeps absorbing the next one before the
  fronts inside it have merged.

So these two descriptions of the rest of the word fail: fixed spacing is false for the real run, and "any reachable
window" did not close. An earlier version of this page concluded that a proof needs the timing of the fronts as a
counter. The next section withdraws that: in every test, packing the fronts closely does no harm.

## Every packing of fronts and walls (24 December 2026)

Let L0 be the set of words: head value c = 1 to 5, then any entries 1, 3, 4, with each 4 directly after an entry 1.
It contains fronts `3 1`, `1 1`, `3`, `1` and walls `1 4` in any number, in any order, at any distance, 0 included.
The run from blank tape is in L0 at its first trip (word `4`), so **if no word of L0 halts, the machine never
halts**, and the spacing and timing of the fronts would not matter. Tested, not proved
(`decode/allfronts.cpp`, trip map compared with the raw machine on 19,999 trips):

- all words with up to 12 entries (167,305 of length 12), 60 + 6 * length trips each: no halt;
- 1,233,438 random words of 2 to 15 tokens, 186 million trips: no halt.

For comparison, 9 to 15% of all words over 0 to 4 with up to 6 entries halt, always within 17 trips at length 6.

The run is in L0 at 2,903 of its first 20,000 trips; in between, and after one trip from most words of L0, the word has
other entries (0, 2, 5, ...). So L0 is not itself closed, and a proof needs a closed set around it with no halting word.
Not found so far:

- the exact set of words reachable from L0, as a finite automaton, one trip at a time: no halt in 24 rounds, but the
  automaton grows by a factor of about 1.3 per round (92,608 states at round 24);
- the same turned sideways (`py/sideways.py`): for each kind of cell, the set of streams of crossings it can receive
  over time, remembering only the last K trips. The closure reaches a possible halt for K = 2, 3, 4, 5, in rounds 22, 30, 34,
  35. Such a halt may come from the forgetting alone, so it says nothing about the machine; it only means that this
  much memory is too little. The program flags every one of 40 words known to halt.

A first version of the sideways program closed without a halt and was wrong: it dropped crossing sequences longer than
7 and missed the halt on 17 of 24 words known to halt. It is not included.

**Update (25 December 2026).** Some words of L0 do reach the first stage of a halt, for example `2 3131141111414141141413` in trip 215. No word of L0 is known
to halt, but the tests above no longer make it likely that all are safe. See "What a halt needs" in [STACK.md](STACK.md).

**Settled (25 December 2026): some words of L0 halt**, for example `5[17000] 1[3938] 3[984] 11[245] 3[61] 1[15] 1[6] 14 14 [4] 14`, checked on the machine itself. The spacing of the fronts does matter.
See "A train of fronts that halts" in [STACK.md](STACK.md).
