# 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---

bbchallenge id 130046. A six-state holdout, decided outside: it never halts (section below). Family: **clock and word map (block grows by 2, the word is rewritten by 2^k excursions)** (with the four other clock machines of this batch).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1RC | 0RC |
| C | 1LD | 0LE |
| D | 1RA | 1LC |
| E | 1LC | 0LF |
| F | 0LC | --- |

## Decided upstream (28 December 2026): never halts

busycoq's maintainer proved it directly in the BB6 branch: [`verify/SOC5255Group.v`](https://github.com/ccz181078/busycoq/blob/4414527/verify/SOC5255Group.v) (commit 4414527), theorem `TM54.nonhalt`, on the mirror image.
Compiled here the same day (Coq 8.20.1 at 9400a31, 46 s; no axioms). One file proves four machines, 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---, 1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---, 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---, 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---: a few local rules, checked for each table, reduce all four to one counter, and a bound on the counter's gains, checked on finitely many short words, shows that it runs forever.
The proof was not read line by line here, and `coqchk` was not run.

The rest of this file is this repository's own work, written while the question was open.

## What it does

At every visit of the left end in state C the tape is `C>0 1^L 0 W`: a block of L ones and a word W of short
blocks. One step earlier the head was in state D on the first 1, one cell to the right: write `J(k, W)` for
`D>1 1^(3+2k-1) 0 W`.

**The clock.** `0 0 J(k, W)` reaches `J(k+1, W')` two cells to the left, where `W' = P^(2^k)(W)` for one fixed map
`P` on words. One application of P (a *P-step*) is one trip of the head into the word and back:
`L 0^3 1 B> W` → `L D> 1^3 0 W'`. The tick `k` is: the sweep (`0 0 D> 1^(3+2k) 0` → `1 0^(4+2k) 1 B>`),
one P-step, the ticks `0, ..., k-1` (each eats two of the zeros the sweep left), and the merge (`1 0 D>1` → `D>1 1 1`).
Its step count is `E + 12·2^k − 2`, E the total cost of the 2^k P-steps. Proved in Lean for every k and every word, whenever the 2^k P-steps all come back.

**The word.** A short binary counter (digits `1 1` / `3`) followed by a block that shrinks when the counter
wraps: clocks inside the word (blocks 1^17, 1^29, …), so a single P-step can contain whole inner ticks.

**Phases.** A phase ends when a P-step does not come back (the front of the word has run out): the head goes left
over the unfinished recursion, the block is dissolved into the word, and a new phase starts from a short block.
Phases of the exact accelerated run with blocks of 9 or more:

| starts at step | block | last tick at step | block | ticks |
|---|---|---|---|---|
| 356 | 1^1 | 1,854 | 1^13 | 7 |
| 3,235 | 1^1 | 18,551 | 1^19 | 10 |
| 33,776 | 1^1 | 153,534 | 1^25 | 13 |
| 273,075 | 1^1 | 7,946,869 | 1^37 | 19 |
| 15,618,450 | 1^1 | 1,023,836,366 | 1^51 | 26 |
| 1,126,675,985 | 1^1 | 53,022,962,637 | 1^23 | 12 |
| 104,918,848,362 | 1^1 | 2.289·10^14 | 1^87 | 44 |
| 2.2905·10^14 | 1^1 | 4.6000·10^14 | 1^41 | 21 |
| 6.9096·10^14 | 1^1 | 3.5437·10^21 | 1^135 | 68 |
| 3.5446·10^21 | 1^1 | 2.9619·10^23 | 1^109 | 55 |
| 2.9619·10^23 | 1^1 | 4.5936·10^27 | 1^85 | 43 |
| 4.5942·10^27 | 1^1 | 1.3345·10^31 | 1^121 | 61 |
| 1.3345·10^31 | 1^1 | 1.1776·10^32 | 1^103 | 52 |
| 1.1777·10^32 | 1^1 | 4.2461·10^39 | 1^139 | 70 |
| 4.2461·10^39 | 1^1 | 2.0897·10^43 | 1^187 | 94 |
| 2.0897·10^43 | 1^1 | 1.3710·10^54 | 1^193 | 97 |
| 1.3710·10^54 | 1^1 | 4.1389·10^56 | 1^205 | 103 |
| 4.1390·10^56 | 1^1 | 1.2557·10^64 | 1^241 | 121 |
| 1.2557·10^64 | 1^1 | 3.5839·10^71 | 1^265 | 133 |
| 3.5839·10^71 | 1^1 | 4.0639·10^80 | 1^337 | 169 |
| 4.0639·10^80 | 1^1 | 1.4749·10^94 | 1^379 | 190 |
| 1.4749·10^94 | 1^1 | 6.9955·10^107 | 1^463 | 232 |
| 6.9955·10^107 | 1^1 | 3.1641·10^120 | 1^481 | 241 |
| 3.1641·10^120 | 1^1 | 3.8007·10^135 | 1^589 | 295 |
| 3.8007·10^135 | 1^1 | 1.4524·10^154 | 1^637 | 319 |
| 1.4524·10^154 | 1^1 | 5.7923·10^176 | 1^763 | 382 |

The run was followed past 5.792·10^176 steps (28 phases, stopped during the 29th): no halt. (An earlier version of
`clock.py` read the unvisited cells of the word as 0s inside a nested P-step; its run, published here before with 43
phases to 5.845·10^23 steps, was wrong after step 2.290·10^14. A direct C run from the tape at the last visit where the two
versions agree reaches the next visit 113,495,848,649 steps later, as the corrected run does.)

**Rounds: the view of the outside proof of a sibling (worker 3, round 2).** busycoq PR 48 proves in Coq that
`1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0RE---` never halts. Its view is not the clock but the *round*: the moments
`0 u A>0` when A stands on a new blank cell at the right end, the whole tape read from the head outwards as a word
u over three tokens V = `1100`, K = `00`, Q = `10`. A round is a transducer scan of u: the head makes a fixed
number of excursions ("calls") into the first token, each token turns the n calls it receives into n' calls into
the next one (doubling or halving n, by the token, a mode and the parity of n), a four-state automaton run from
the far end says which modes can occur, and the calls that reach the blank end are counted there in binary
(K = 0, Q = 1): these digits are the clock. The invariant of that proof is a shape `head ++ p ++ s ++ digits ++ top`
with fixed head, s and top, arbitrary digits, and two rational potentials of p that pin the leading bits of the
final call count; it is closed under a round, and no rule of the transducer halts.

`py/rounds.py` computes the round words exactly (it reproduces u_0 ... u_10 of the PR for that machine, all eleven
compared). This machine has rounds of the same form with the same tokens, but a different word map:

| round | step | tokens | word |
|---|---|---|---|
| 0 | 29 | 3 | VKQ |
| 1 | 188 | 6 | VVVQQQ |
| 2 | 1,731 | 12 | VVVVVVQQKQQQ |
| 3 | 18,336 | 20 | VVVVVVVVKVVQKKQQQQQQ |
| 4 | 152,357 | 30 | VVVVVVVVQVVVKKVVVVQKKQQKQQQQQQ |
| 5 | 7,944,074 | 44 | VVVVVVVVVKVVVVVVVVKKKVVVVVQKKKKQKQQQQQQQQQQQ |
| 6 | 5.1872e8 | 62 | VVVVVVVVVQVVVVVVVVQVVVVVVVKKKKVKVVVVVVQKKKKKKKKQQQQQQKQQQQQQQQ |

and 72, 102, 118, 164, 202, 232, 274, 310, 358, 422, 488, 558, 640 tokens at rounds 7 to 19 (steps 5.2971e10,
1.1441e14, 4.6000e14, 1.7710e21, 1.4987e23, 2.2964e27, 6.6751e30, 6.5550e31, 2.1230e39, 1.0449e43, 6.8550e53,
2.0762e56, 6.2785e63). Differences from the sibling that matter for a proof (all read off these 20 rounds):

- the head of the word is not fixed: it is `V^a s V^8 s V^9 s V^15 s ...` with the separator s alternating between
  K and Q from one round to the next and a growing by one every two rounds (the sibling's head `V^10 K VV K V^18 K`
  is constant from round 10 on); the tail of Qs also alternates. An invariant would have period 2 and a growing
  head.
- `py/calls.py` counts, in a directly simulated round, how often the head enters each token. On the leading Vs the
  count goes 2, 7, 17, 37, 77, 157, 317, 637 (n -> 2n + 3, rounds 1 to 5); further in, K halves it (270 -> 135,
  1531 -> 766 -> 383) and Q or K can turn n into about 3n/2 (23 -> 34, 191 -> 286, 383 -> 572, 3079 -> 4610) or
  leave it nearly unchanged. The sibling's rules only double, halve or keep; here a 3/2 appears, so the rule table
  of PR 48 does not carry over and the potentials would not be powers of two alone.

So the method of PR 48 applies in outline (same tokens, same round structure). The Coq file is 2,620 lines; a
port needs (1) the call types and the token rules of this machine proved for all n, (2) the totality of the rule
table under an automaton on the words, (3) a round-closed shape with the potentials that keep the call count
large and fix the top digits. Item (1) is now done, and the transducer is decoded exactly (next section). The
3/2 above was not a rule: it is the sum of two kinds of calls.

**The round map (4 December 2026).** `py/roundmap.py` computes the word of round r+1 from the word of round r,
with the exact step count, without running the machine through the round. A round is a pass of calls from the
right end into the word, token by token. There are two kinds of call:

- a *D-unit*: the head enters the token on the left in state D and comes back in state A. If that token is a V, the
  head bounces off our leftmost cell on the way (D>C, then E>C, then D>A), so our leftmost 1 acts as a reflector;
- a *C-call*: the head enters in state C and comes back in state A or B.

Every token receives, from its right neighbour, first x D-units and then n C-calls. It passes x' D-units and then
n' C-calls to its left neighbour, and it answers all C-calls of the round with the same letter, its *mode*. The rules
(each proved for every x and n in `lean/Counts.lean`):

| token | D-units x → x' | C-calls, left neighbour answers A | C-calls, left neighbour answers B |
|---|---|---|---|
| V = 1100 | 2x + 1 (the +1 is sent by the first C-call) | n → 2n, V → 0110 | n → 1 + 2⌊(n−1)/2⌋, V → 0001 or 0101 |
| K = 00 | ⌊x/2⌋, and K becomes Q if x is odd | n → ⌊n/2⌋, K → 00 or 01 by the parity of n | n → 2n − 2, K → 01 |
| Q = 10 | ⌈x/2⌉, and Q becomes K if x is odd | n → n, Q stays 10 and answers **B** | n → 2n − 1, Q → 01 |

So K and Q are the binary digits 0 and 1, and the D-units are a number added to the digits between two Vs, each V
doubling it. The *modes* come from the far end: the blank tape to the left is K, K, K, ..., which answers A, and a
token answers B exactly when it is a Q (after its D-units) whose left neighbour answers A. Every other token answers
A. The hub at the right end sends n = 2 C-calls into the first token, takes 19 steps of its own, and leaves `1 1 0`
in front of the word. The new word is `1 1 0` followed by the new contents of all tokens, decoded again into V, K
and Q from the head. The C-calls that reach the blank tape are written there in binary, which is how the word grows.

**Where the 3/2 came from.** `py/calls.py` counted all entries of the head into a token. At a K or a Q, the
D-units are halved while the C-calls are doubled, so their sum grows by about 3/2. For example, K13 of round 3 gets
128 D-units and 255 C-calls (383) and passes 64 and 508 (572). No single rule has a factor 3/2.

**Checks.** The round map equals the plain run at every round start in the first 5.2·10^8 steps (rounds 0 to 6,
`roundmap.py direct 7`), and it equals the exact `clock.py` run (`py/rounds.py` with exact step counts, `out/rounds_clock.txt`) at all 28
rounds to 2.9·10^173 steps, word for word and step for step (`roundmap.py check`). On 512 random words it gives
the same next word and step count as running the machine on `0 u A>0` directly. The count formulas of the table
agree with the engine, which runs the transition table on one token at a time and does not use them.

**When the round map stops.** The engine asserts everything it relies on. On 20,000 random words, the round is
well defined exactly when this *n-condition* holds: every V receives at least one C-call, and so does the right
neighbour of every Q whose left neighbour answers A. If that neighbour got no C-call, the Q would stay `10` next
to a cell that does not end in 1, and the new word would not decode. Otherwise the decoding cannot fail, because a Q
that stays `10` makes its right neighbour answer to a B. As long as the n-condition holds, the machine does not halt
inside the round: every token rule is proved, and the halting state F is never reached in them. So **the machine
can halt only after a round in which the C-calls die out before the last V or Q of the word.** In the run they are
nowhere near dying out. After the first 16 tokens, the C-count never drops below 2^15 (rounds 5 to 30). At the far end of
the word it is about 2^710 at round 30, and it falls by at most 316 bits along the word.

**The round theorem for the other starts (27 December 2026).** `lean/RoundStarts.lean` (kernel) carries
`nonhalt_of_rounds` to the three holdouts that are this table started in another state: each never halts if the
round map is defined on every round word from its own first round word, and the map is defined for 50 rounds from
each (`native_decide`):

| holdout | start | first round word | theorem | tokens at round 50 |
|---|---|---|---|---:|
| `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | B | `KQ`, step 8 | `startB_nonhalt_of_rounds` | 39,592 |
| `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | C | `KVQ`, step 22 | `startC_nonhalt_of_rounds` | 42,978 |
| `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | E | `VQQ`, step 34 | `startE_nonhalt_of_rounds` | 49,576 |

`next_sound` is about the table, not the start, so only the first round word (by `rfl` from blank tape) and the
renaming or mirror of `Starts.lean` are new. The four orbits are different (no common round word in the first
3·10^5 steps of the runs from A and B), so the potential argument has to hold for each.

**The deep run.** `python3 py/roundmap.py run 62` follows the run for 61 rounds in about half an hour. Round 61
starts after about 10^22,683 steps, so there is no halt in the first 10^22,682 steps. The word of round 61 has
254,324 tokens. In every round of the run, exactly half of the tokens
are V. This is not a property of the map on all words.

**The sibling holdouts with this table.** The same table started in state B, C or E is the run of
`1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`, `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` (mirrored) and
`1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` (mirrored). Each of them reaches a round word within its first 34 steps,
and from there the same round map runs it. This was checked against the plain run for 8 rounds each
(`roundmap.py direct 8 --start B`, C, E).
The round map follows them with no halt to 10^26,210 steps (started in B, 64 rounds), 10^21,241 steps (C, 62
rounds) and 10^24,484 steps (E, 62 rounds), each run in about 25 minutes.

**The whole round in Lean (4 December 2026).** `lean/Round.lean` puts the token rules together into whole rounds.
For any word u, it defines the round from the word alone:

- the D-units (`xnext`);
- the modes, counted from the far end (`modeW`);
- the C-calls (`nnext`);
- the new contents (`finW`).

`round_step` proves that the machine goes from `0 u A>0` to `0 1 1 0 u'' A>0` whenever these conditions hold:

- every V gets a C-call;
- the first token answers A;
- the D-units and C-calls die out inside the word padded with Ks.

Here u'' is the new contents. The proof composes the `Seg` rules of `Counts.lean` token by token. The hub takes three
pieces of 6, 7 and 6 steps, each checked by `rfl`.

`next` is the round map on words. It returns `none` when a condition fails or the new cells do not decode, and
`next_sound` proves that it follows the machine. With `frames_no_halt` of the shared library this gives:

- **`nonhalt_of_rounds`**: if `next` is defined on every round word, starting from VKQ at step 29, the machine
  never halts from blank tape.
- **`reaches_round61`**: by evaluation (`native_decide`), `next` runs 61 rounds from VKQ and ends in a word of
  254,324 tokens. So the machine reaches the configuration of round 61 without halting. About 10^22,683 steps
  have passed by then, by the step count of `roundmap.py`.

The Lean map gives the same words as `roundmap.py`; rounds 0 to 7 were compared, as well as the lengths at rounds
20, 34, 50 and 61.

**97 rounds in Lean (27 December 2026).** Each call into a token costs at least one step, so the number of calls is a
proved lower bound for the steps of a round (`costW`; `Tokens.lean`, `Counts.lean` and `Round.lean` carry it along).
`lean/RoundFast.lean` is a fast program for the round, proved to follow the machine (`round_sound`, `far_sound`). It
makes three passes over the word: the D-units, the modes from the far end, the C-calls. The two counts reach
12.7 million binary digits, but a token only looks at their low digits: a block of b tokens treats n + 2^e·y (e ≥ b)
as n and just moves y (`run_split`). So blocks of 28 · 2^k tokens are cut in halves down to 28 tokens, where the
low part is a machine word. A round then costs about 0.7 microseconds per token.

`lean/RoundFar.lean` (`native_decide`, `lean/check_big.sh`, about 13 minutes) runs 97 rounds for each start:

| holdout | no halt in the first | tokens before the last round | theorem |
|---|---:|---:|---|
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | 10^3,842,000 steps | 37,500,926 | `still_running` |
| `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | 10^2,906,000 steps | 28,384,496 | `startB_still_running` |
| `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | 10^3,104,600 steps | 30,310,490 | `startC_still_running` |
| `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | 10^3,616,500 steps | 35,319,238 | `startE_still_running` |

The program agrees with `next` on the word lengths at round 50 of the three siblings.

**What keeps the calls alive.** Read the word as a path: each V is a step up and each K or Q a step down. h_i is the
height before token i, with h_0 = 0. Every round word of the run is a balanced path (a Dyck word) of a special
shape:

- it starts with V^a;
- it never comes back below height a − 1 until its last V;
- after the last V it goes straight down to 0.

Now let n_i be the number of C-calls into token i, and let m_i be 2 if token i answers B and 1 otherwise. Define the
potential

  σ_i = m_i · n_i / 2^(h_i).

Here is what each kind of token does to σ. "Q-like" and "K-like" mean the token after its D-units.

| token | left neighbour answers A | left neighbour answers B |
|---|---|---|
| V | n → 2n: σ is unchanged | n → n or n − 1: σ loses at most 2^(−h). The next token is a Q-like token that answers B. |
| K-like | n → ⌊n/2⌋: σ loses at most 2^(−h) | n → 2n − 2: σ becomes 8σ − 8·2^(−h), so it does not fall by more than 2^(−h) while n ≥ 1 |
| Q-like | n → n: σ is unchanged, because the token answers B and its left neighbour A | n → 2n − 1: σ becomes 8σ − 4·2^(−h), so it does not fall while n ≥ 1 |

A V followed by a V never loses, and Q-like tokens never lose. So **σ_i ≥ 2 − Λ_i**, where Λ_i is the sum of 2^(−h_j)
over the tokens j < i that are a K or a Q, or a V followed by a K or a Q. Write Λ(u) for the sum over the whole word.

If Λ(u) < 2, every token of the word gets at least one C-call, including the last one. The D-units satisfy the same
kind of bound: (x_i + 1)/2^(h_i) grows by at most 2^(1−h) at each K or Q. On a balanced word with Λ(u) < 2 this leaves
x_L ≤ 3 D-units for the blank tape, which can turn at most two tail cells into a Q. The C-calls reach those cells,
so the n-condition holds and the new word decodes.

In short: **a balanced word that starts with V and has Λ(u) < 2 always has a next round.** `py/potential.py random 3000`
checks this on 3,000 random words of that kind.

In the run, Λ(u) is just above 1:

- the final descent contributes 1 − 2^(−H);
- the leading V^a and the token after it contribute 3·2^(−a);
- everything else is far higher up the path.

`python3 py/potential.py rounds 48` checks σ_i ≥ 2 − Λ_i at every token of rounds 0 to 47. It also checks Λ < 2,
balance and x_L ≤ 3 in rounds 1 to 47. (Λ(u) − 1)·2^a settles at 3.0235 from about round 20 on, and a grows by 1
every two rounds. So no halt only needs **Λ(u_r) < 2 for every round r**. That is a statement about the shape of the
path alone, with no counts in it.

Λ < 2 is not kept by the map on all words: random words with Λ < 2 often map to words with Λ ≥ 2. A proof has to
describe the words further. The frozen head `V^a s V^8 s V^9 s V^15 ...` and its heights are the place to start.

**How the path moves from one round to the next.** The new contents are pairs of cells: 00, 01 or 10. The hub's
three cells shift the reading by one, so a new V is a 01 pair followed by a 10 pair. Read this way, the map acts
token by token. Here n is the number of C-calls the token received:

| old token (after its D-units) | left neighbour answers A | left neighbour answers B |
|---|---|---|
| V | V | K (n odd) or Q (n even), then V |
| K-like | K (n even) or Q (n odd) | V, a *gain* |
| Q-like | nothing: its 10 completes the V of its right neighbour | V, a *gain* |

Call a token whose left neighbour answers B, other than a V, a gain. Let c_j be the number of gains before token j.
Then every old token j that does not disappear starts in the new word at height exactly **1 + h_j + 3·c_j**. The
potential gains a factor 8 at exactly these places. So the losses of round r, 2^(−h_j)/8^(c_j), are the weights of
the down steps of the next word.

`python3 py/potential.py laws 30` checks the token law and the height law. With them, the inner part of Λ, without
the final descent, changes as follows from one round to the next:

- a down step that stays a down step loses at least half its weight;
- a V followed by a B-answering Q turns its peak into a valley and keeps at most its weight;
- the only case that grows is the triple [V answering a B][Q][K-like], whose weight grows by up to 6/5.

On top of that, the final descent becomes inner, at weight up to about 8^(−c_L), where c_L is the number of gains in
the whole word.

A closed bound needs these two things:

- the triple cannot repeat in consecutive rounds;
- every round has at least two gains.

In the run the inner part times 2^a is exactly 3.02353 from round 10 on: only the frozen head contributes, and
everything else rises out of the way.

**How much room there is.** With the height law, the exact survival condition of round r becomes
Σ 2^(−(h_j + 3c_j)) < 2. The sum runs over the tokens that lose: a K-like token whose left neighbour answers A, and
a V whose left neighbour answers B. Measured in the run (`python3 py/potential.py margin 40`):

- the sum is 2^(1−a) times 1.0078 or 2.0157, alternating, from round 10 on;
- the old final descent contributes below 10^(−90) from round 25 on, because hundreds of gains come before it
  (c = 64 at round 25 and 538 at round 39);
- the descent starts with a long run of Q-like tokens, as it must: n at the end of the word is 2^(3c+1) times
  (1 − a tiny loss), so its binary digits begin with a long run of 1s. Every second token of such a run is a gain.

The lowest down steps of the inner word sit at the same heights above a in every second round:
0, 7, 15, 28 or 29, 29, 30 or 31, …. So the low part of the path is frozen, and everything else rises.

What a proof still needs is control of the middle of the word, where the parities of x and n look like
pseudo-random bits (but see the next paragraph: they are determined by the tree of the word). Adversarial parities can grow the inner weight by 6/5 a round, and they can leave the descent
without gains. So no bound that ignores the parities can close. A finite search over word shapes would have to
include those parities; none has been found.

**The parities are not random: they come from the tree of the word.** In a balanced word, each K or Q closes the V
it matches, so the word is a tree. Both counts carry a register whose low bits decide the parities, and both
registers move across a subtree in a way fixed by that subtree alone.

- **D-units.** Write x + 1 = 2^h + e. Then V: e → 2e, K: e → ⌈e/2⌉ and Q: e → ⌊e/2⌋ + 1. Across a balanced
  subword w, e becomes e + g(w) for every e. Here g(empty) = 0, g(V w K w′) = ⌈g(w)/2⌉ + g(w′) and
  g(V w Q w′) = ⌊g(w)/2⌋ + 1 + g(w′). So a token that closes V w becomes Q-like exactly when it is a Q with g(w) odd,
  or a K with g(w) even. Its D-unit parity depends on nothing outside its subtree. In the run, g stays between 0 and 6.
- **C-calls.** f = 2^E − m·n, with E = h + 1 + 3c, is the deficit of the potential. It moves the same way: doubling
  at a V, ⌈f/2⌉ at a K-like token answering A, 4f + 4 or 4f + 2 at a gain. Across a subtree V w D, f becomes
  2^(E_D − E_V)·f + γ. Here γ depends only on w, the two modes at D, and, for a bare V Q, the parity of f.

`python3 py/potential.py structure 26` checks both laws. The γ values of 441 subtrees agree exactly wherever they
repeat.

So the round map is a bottom-up computation on the tree with small integer attributes, plus modes read along the
runs of closing tokens. It is not a source of fresh randomness. A finite search becomes possible if the attributes
stay bounded on the words that occur. That means a tree automaton over (g, γ mod a power of 2, modes) whose
language is kept by the map and keeps the low part of the path frozen. This is the next thing to try.

**The inner weight never grows.** Let Ψ(u) be the sum of 2^(−h) over the K and Q of the word before its last V.
Under the token and height laws, each K or Q of the old word gives at most one K or Q of the new word, and never a
lower one:

- a K-like token answering A moves to height 1 + h + 3c, at least one step up;
- a Q absorbed by a V answering B is replaced by the new K or Q in front of that V, at height h + 3c or more;
- every other K or Q becomes part of a V or disappears.

So Ψ(u_(r+1)) ≤ Ψ(u_r) + I_r. Here I_r is what the old final descent sends into the new inner word, and the
descent's heights are raised by 3 at every gain inside it.

On a balanced word with a final descent of length H, Λ ≤ 1 + 3Ψ + 2^(−H). So the calls survive as long as
3Ψ + 2^(−H) < 1.

`python3 py/potential.py psi 40` checks both points in the run. Ψ·2^a stays at 1.007843 from round 8 on, and I_r
is below 2^(−40) from round 9 on, below 2^(−1600) by round 36. So a proof now needs only one more fact: the descent
length H and the gains inside the descent keep the inflows I_r summable, for example I_r ≤ 2^(−H_r) with H_r growing.

**What the open point comes down to.** Ψ can stay put for many rounds, so it does not have to shrink.

- A peak V K followed by a V answers B, so its V stays where it is. Its K is replaced by a new K or Q in front of
  it.
- A sawtooth (V K)^k keeps its teeth at fixed heights and loses one tooth per round from its left end. For example,
  `'V'*20 + 'VK'*32 + 'Q'*20` still has 5 teeth after 27 rounds.
- Such structures are harmless: Ψ never grows, so they only keep weight that was already there.

So the only way Λ can reach 2 is through the inflows I_r. Each descent token is raised by 3 at every gain before
it, so I_r ≤ 8^(−c_desc)·(1/2 + 2^(1−H)), where c_desc is the number of gains before the final descent of u_r. c_desc is 64 at
round 25 and 538 at round 39.

**The proof therefore needs exactly one more fact: c_desc grows without bound,** or at least Σ_r 8^(−c_desc(r)) stays
below the slack 1/3 − Ψ.

A gain is the token in front of a Q-like token that answers B. Every maximal run of Q-like tokens has such a token.
And by the subtree law, Q-like or K-like is decided by the subtree each token closes. So the question is how many
runs of Q-like tokens the inner word must contain. This is now a question about the tree of the word alone.

**The Q-weight of a round word (7 December 2026).** Weigh each K and Q by 2^(−h), h its height before it, in the
word padded with Ks to end at height 0. W_Q(u) is the total weight of the Qs, W_K(u) that of the Ks, and P(u) that of
the Ks and Qs that come right after a V (the peaks). So Λ(u) = W_Q + W_K + 2P.

Use the deficit of the potential, δ_i = 1 − m_i·n_i/2^(E_i) with E_i = 1 + h_i + 3c_i. E_i is also the height at
which the image of token i starts in the next word, by the height law. δ never decreases, and the C-calls are still
alive while δ < 1. δ grows only at three kinds of token, and each one leaves a mark in the next word at height E:

- a K-like token answering A with n odd: δ grows by 2^(−E), and the token becomes a Q at height E;
- a V answering B with n even: δ grows by 2^(−E), and the V emits a Q at height E;
- a gain: δ grows by 2^(−E) (K-like) or 2^(−E−1) (Q-like), and the token becomes a V at height E.

The calls that reach the blank tape are written there in binary, as Qs (1) and Ks (0). Their Qs weigh exactly
1 − δ_end. So the Qs of the next word weigh the losses plus the rest, and only the gains are missing:

  **W_Q(next(u)) = 1 − G(u)**, where G(u) is the sum of the increments of δ at the gains of the round, including
  those on the blank tape.

So every round word after round 0 has W_Q ≤ 1. In the run, 1 − W_Q is below 10^(−39) from round 20 on: the Qs of
a round word weigh 1 almost exactly. `python3 py/qweight.py law 30` checks the law exactly on rounds 0 to 29, and
`random 100000` checks it on 100,000 random words.

The law gives a survival test that uses no parities. Every K or Q of u costs δ at most half its weight, because
E ≥ h + 1. The one exception is a V answering B, which can cost the full weight of the peak after it. So

  δ_end ≤ (W_Q(u) + W_K(u) + P(u)) / 2,

and **a round word u has a next round as soon as W_K(u) + P(u) < 1.** This is weaker than Λ < 2, which asks
W_K + 2P < 2 − W_Q. `qweight.py random 100000` checks both the bound and the test. Of the 100,000 words, 62 have no
next round, and each of those has (W_Q + W_K + P)/2 ≥ 1. In the run, W_K + P = 2.0157·2^(−a) from round 10 on.

What this does not give is a closed set. W_K + P can jump from 0.0005 to 1.0005 in one round, for example when a
round word ends in a V, so that the padding K under it is a peak of weight 1/2. Such words survive, but the test does
not show it. The two measurements below say where the sets that the map keeps can and cannot be:

- `qweight.py images 14` takes every round word that is the image of a word of at most 14 tokens (136,100 of them).
  249 of them have no next round. All of these start with at most 4 Vs, and all have W_K + P ≥ 1.75. So being a
  round word is not enough: the set must also limit the low part of the path, as the frozen head does.
- `qweight.py orbits 1000 30`: 997 random round words, 30 rounds each, and none of them dies.
- `qweight.py random` also checks that the number a of leading Vs never decreases from a word to the next.

So the open point can now be stated as: **W_K(u_r) + P(u_r) < 1 for every round r.** In the run, the Ks and the
peaks weigh 2.0157·2^(−a) in every round from 10 to 30.

**Deaths after an arbitrary start word (14 December 2026; the conjecture below was refuted on 25 December, see "A
word that dies after three rounds").** busycoq #156 proves non-halting in reverse: a
halt would give a finite certificate, and the certificate is ruled out by descent. Here the certificate of a halt is
a finite orbit u_0, ..., u_r of the round map whose last word dies (has no next round). So the reverse question is how
far back a death can reach: from an arbitrary start word w, at which round d can next^d(w) die?
`py/descent.py` measured it.

- All 4,480,813 Dyck-prefix words over V, K, Q of 1 to 17 tokens, 7 rounds each (`descent.py exhaustive 17 6`,
  about 7 minutes on 4 cores): 200,671 die at once, 4,048 after one round, 95 after two, and **none after three or
  more**. The 95 late deaths all have a = 2 or 3, for example
  `VVKVVVKQVKVKVVQVKVVKQVVKQKKQ`.
- 16,000 random words of up to 90 tokens, 8 rounds each: deaths only at rounds 0 and 1.
- Hill-climbing on the start word, maximizing the deficit δ_end after d rounds (`descent.py hill d ...`):
  deaths after 2 rounds are found easily, but after 3 rounds the largest δ_end found is 0.742 (560 restarts),
  and after 4 or 5 rounds it is exactly 1/2 (240 restarts each). A word dies when δ_end ≥ 1.

**Conjecture (three-round descent), false.** For every word w that never goes below height 0 (a Dyck prefix, the words tested above), if
next^3(w) is defined then next^4(w) is defined. Every round word from round 1 on is such a word (round 0, `VKQ`, is not).
Equivalently, no word that is the image of an image of an image dies. With `nonhalt_of_rounds` and the computed
rounds 0 to 61 this would prove that the machine never halts, and the same for its three siblings, which reach a
round word within 34 steps. It is a statement with no counts and no orbit in it, the shape a descent proves: a death
needs a local defect, a preimage of a word with that defect has a weaker defect, and after two steps back no defect
is left. The data also suggest a margin, δ_end ≤ 1/2 on every fourfold image. Not yet found: the defect classes
themselves. Dying images have W_Q between 0.62 and 0.99 and W_K + P between 1.16 and 6.5, and twofold images that
die end in `…KQKKQ`, `…VKQQQ` or `…VVKQ`, so the defect sits at the bottom of the word, where the calls written on
the blank tape come back as the final descent.

**Attempt at a proof (14 December, later).** Three things were learned.

- *The conjecture is a closed-set statement.* next(Im³) ⊆ Im⁴ ⊆ Im³, where Im^d is the set of d-fold images of
  Dyck-prefix words. So the conjecture says that Im³ is a closed set on which the map is defined. It names a closed set
  but does not describe it, and a proof has to describe it. That is the open point of CLOSEDSET.md again, with an
  explicit target.
- *Local descriptions do not work.* Take the words all of whose factors of length k (with end markers) occur in
  threefold images (`py/descent_factors.py L k SEED N`). For k = 4, 6 and 8, random words of that language still die
  (16 of 9,736, 34 of 4,811 and 4 of 2,186). The reason is that the parities of the call counts are not local.
- *Margins by depth* (`py/descent_stats.py 13`, all start words of up to 13 tokens). The largest δ_end is 0.984 at
  depth 1 and 0.953 at depth 2. At depth 3 it is 0.625, and at depths 4 and 5 it is 1/2. Splitting δ_end into the part
  before the last V and the final descent: the descent costs at most 1/2, because its tokens sit at height 1 or more.
  The worst depth-3 word, `VVVKQVVQVKVKVQQVVQ`, has an inner part of exactly 1/2, from four losses of 1/8 at height 2.
  So no split bound closes. The count of gains does not separate the depths either: depth-3 words with no gain
  reach 0.625.

**A word that dies after three rounds (25 December 2026).** The conjecture is false. The word

    VQVQVVQVQVKVKVKVKQVVKVQVVQVQV

(29 tokens, never below height 0) has three more round words, of 38, 46 and 58 tokens, and the last one dies. The
token rules of `py/roundmap.py` and its engine, which runs the transition table, agree. `c/late_death.cpp` finds
such words by simulated annealing on the start word: 62 of 553 runs with at most 40 tokens end in one, and 85 of
359 with at most 60. The earlier tests stopped too early: no word of 18, 19 or 20
tokens dies after three rounds either (`all L`, exhaustive), and no run of the search with at most 28 tokens found one.

- *It is not a halt.* The machine itself, started on this word, reaches the three round words and does not halt in
  2·10^10 steps. After the round that dies the tape no longer has the form of a round word. A death is
  necessary for a halt, not enough for one.
- *One round deeper the search stops.* The largest δ_end found is 45/64 = 0.703125 after four rounds. Many
  separate runs, with start words of at most 40 to 100 tokens, end at exactly this value and none goes above it.
  After five rounds the largest value found is 1/2, after six 0.29 (one setting, 104 runs). So the statement that still fits all data is
  the **four-round** one: *if next^4(w) is defined, then next^5(w) is defined.* It would settle the machine in the same
  way, since rounds 0 to 61 are computed. It rests on a search, as the three-round one did, but this time on one that
  was seen to find the deaths one round earlier.

    g++ -O3 -o late_death c/late_death.cpp
    ./late_death follow VQVQVVQVQVKVKVKVKQVVKVQVVQVQV
    ./late_death search 3 60 1 40 20000        # breakdowns after three rounds, within a minute
    ./late_death search 4 60 5 50 200000       # stops at 0.703125

Read "three-round" as "four-round", and Im³ as Im⁴, in what follows and in the attempt above.

**All start words at once (27 December 2026): the four-round statement is still open, and 45/64 is not the limit.**
`c/cascade.cpp` reads a start word token by token and follows all its rounds together. What can still happen depends only
on two counts, one mode bit and a few pending cells per round, so finitely many states cover start words of every length
as long as the counts stay below a limit.

- *It is much stronger than the older searches.* It finds breakdowns after one, two and three rounds in seconds, among them
  `VQVQVVQVQVKVKVKVKVQVQVVKQVVQVQQVQVQVKVKVQV` (42 tokens, three rounds).
- *After four rounds it finds none.* The search is complete (57,235,992 states) for all start words, of any length, with C-counts below
  49 in the first five rounds, D-counts below 1,026 in the fifth and below 258 in the first four. For three rounds, limits of
  13, 65, 258 and 258 are enough to find a breakdown.
- *The value 45/64 above was only where the annealing got stuck.* This word of 109 tokens has δ_end = 0.8229 after four rounds:
  `VVKQVQVVQVQVQVQVVQVKKVQVQVQVQVVVKQVQVVQVQVQVQKKKVKVQVQVQVQVQVVVKQVQVVQQQVKVKVKVKVVKVQKVKVKVKVKVKVQVVQVQVQVQVV`.
  So there is no sign of a fixed margin that a proof could aim at.
- *What the complete search shows instead.* Once the D-count x of the fifth round has reached 8, its C-count n is never below 3
  (a breakdown needs 0), and at n = 3 or 4 the next token is never K-like, the only kind that lowers n there. For three rounds the same
  holds as long as the limit on n is at most 10, and fails at 11. So this may be a true barrier or only one that needs larger counts.
- *A finite proof was tried and not reached.* `cascade digits` keeps large counts only modulo a power of 2, which covers all start words.
  Without a false breakdown and without FULL it would prove the statement. Coarse settings give false breakdowns. Modulo 32 in every round
  gave none in 40 million states, but the search was far from finished.

      g++ -O3 -std=c++20 -o cascade c/cascade.cpp
      ./cascade beam 3 20000 60 1                  # a breakdown after three rounds, in seconds
      ./cascade all 4 49 49 1026 258 7e7           # four rounds: complete, none (35 s, 5 GB)
      ./cascade digits 4 32 4e7                    # the attempt at a finite proof

**Long words use up the margin after four rounds (27 December 2026).** The value 45/64 belongs to short words. Long
words of the form a xⁿ b come much closer to 1. The word

    VVVVQVVQ (VQVQVQVVVVVVVQVKKKKKKKVQVQVQVQVQ)^30 VVKQVVVKV        (977 tokens)

has δ_end = 0.984, 0.987, 0.966, 0.992, **0.963** at rounds 0 to 4, then 0.014 at round 5 and at most 0.007 in the
four rounds after that.

- *Why length matters.* In a stretch without gains the losses of the repeats add up: every copy of x at the same
  height loses the same amount. A pattern can lose as much per copy at round 4 as it ever did before (the best
  ratio found is 0.997), so a word that comes close to 1 at rounds 0 to 3 can also do so at round 4.
- *What this does to the four-round statement.* No word was found that breaks down after four rounds, so it still
  stands. But it has no visible margin, and a proof by a bound like δ_end ≤ 1 − c needs c < 0.037.
- *The five-round statement keeps its margin.* The best pattern found loses at round 5 a quarter of its largest
  earlier loss per copy, at round 6 less than 1/140. The largest δ_end found after five rounds is still 1/2,
  also with long words, and 0.29 after six. So the better target is: *if next^5(w) is defined, then δ_end ≤ 1/2 at
  the round after it.* It settles the four machines in the same way, since rounds 0 to 61 are computed.

All of this is a search (computed), not a proof. The pieces without a gain do not become simpler with the rounds:
in 250 random words followed for 12 rounds, every round has some 140 to 300 different ones, up to about 28 tokens long.
A proof has to bound their losses, not list them.

    ./late_death repeat 4 60 1 40 VQVQVVVVQVKKKKVQVQVQVQVQ    # 0.96 after four rounds, in a minute
    ./late_death repeat 5 60 1 40 VQVQVKVVQVKVQVQK            # 0.5 after five rounds
    ./late_death repeat 3 100 1 30                            # finds breakdowns after three rounds

**Every repeating pattern of up to 20 tokens (27 December 2026).** A long word can only collect losses without limit in a
stretch without gains, because every gain makes the later losses 8 times smaller. So take a balanced pattern x (as
many V as K and Q, never below its start), repeat it, and measure what one copy loses in each round. All patterns
were tried (computed, `patterns L`):

| tokens in x | round 1 | round 2 | round 3 | round 4 | round 5 | round 6 | rounds 7, 8 |
|---|---|---|---|---|---|---|---|
| 14 | 1,508 | 458 | 198 | 62 | 0 | 0 | 0 |
| 16 | 5,434 | 1,313 | 453 | 138 | 22 | 4 | 0 |
| 18 | 19,889 | 3,587 | 1,042 | 279 | 7 | 1 | 0 |
| 20 | 74,863 | 10,711 | 2,484 | 608 | 49 | 0 | 0 |
| largest loss, against the largest earlier one | 2.04 | 1.04 | 1.04 | 1.00 | **0.25** | 0.06 | – |

The table counts the patterns that still lose something in that round, out of 4,862·2^9 = 2,489,344 at 18 tokens and
17,199,104 at 20. The extreme value 0.25 belongs to `VQVQVKVVQVKVQVQK` and a few relatives of 16 tokens; at 18 and 20 tokens it is 0.13. The
annealing over longer patterns found nothing above 0.25 either.

So the target splits in two. *Repeats:* a pattern without a gain loses at round 5 at most 1/4 of what it lost in one
of the rounds before. *The rest:* what gains and the ends of a word add stays below the other 3/4. The first part is
linear in the number of copies, so it could be proved by induction over the word. Neither part is proved.

A small exact fact that helps: a run of K and Q tokens between two Vs has no gain exactly when all of them after the
first are K-like. (If a later one is Q-like and answers B, the token before it gains. If it answers A, the token after it
answers B, and it gains itself.)

    for p in 0 1 2 3; do ./late_death patterns 18 $p 4 & done; wait    # 20 seconds on 4 cores; add the counts, take the largest ratio

**Why the losses stop: every pattern gains or becomes VKVKVK… (27 December 2026).** Follow the same repeated patterns
until a copy gains, or until the word reads (VK)^m. All 20,119,506 patterns of at most 20 tokens do one of the two
within **7 rounds** (computed, `fate L`):

| tokens in x | patterns | gain at round 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | become (VK)^m |
|---|---|---|---|---|---|---|---|---|---|---|
| 14 | 54,912 | 46,354 | 6,418 | 1,498 | 365 | 191 | 84 | 0 | 0 | 2 |
| 16 | 366,080 | 324,494 | 34,243 | 5,570 | 1,093 | 409 | 228 | 13 | 20 | 10 |
| 18 | 2,489,344 | 2,283,246 | 180,249 | 21,134 | 3,308 | 1,003 | 392 | 6 | 4 | 2 |
| 20 | 17,199,104 | 16,161,386 | 942,981 | 80,916 | 10,628 | 2,306 | 816 | 68 | 0 | 3 |

An aimed search over patterns of 22, 26, 32 and 40 tokens (50 seconds each) found no exception and no pattern that takes more than 7 rounds.

The word (VK)^m is harmless. Its V sends an odd number of D-units, so its K is Q-like and answers B; the V then
makes the number of calls n odd, and the K passes n on. So n drops by at most 1 over the whole stretch, whatever m is, there
is no gain, and the next word reads (VK)^m again. (By hand, from the rules in `py/roundmap.py`.)

For words that do not repeat, see the next section.

    for p in 0 1 2 3; do ./late_death fate 18 $p 4 & done; wait        # 5 seconds on 4 cores

**The same for every word: 12 rounds without a gain (27 December 2026).** Computed by a complete search over a finite
automaton, not by sampling (`c/stretches.cpp`):

> Take a stretch of the tape in which no token gains in any of 12 rounds in a row. If the path of the last of these
> round words stays at or above some height m there, and returns to m without end, then only finitely many C-calls are lost in the
> stretch in the last round.

In a finite stretch this means: of the pieces between two returns to height m, at most a fixed number lose anything, however long
the stretch is and however high the path climbs in between. The number is at most the number of states of the automaton; no good value is known.

- *How it is found.* One round, read from the head to the left, is a transducer. It needs x and n only modulo a small power of 2;
  two bits are enough, and bits that are not known are guessed both ways, so the automaton allows more than the machine does.
  A_0 reads the stretches that have no gain but losses without end; A_(j+1) reads the words without a gain whose next word A_j reads. Only cycles with
  a loss and a visit of the lowest height are kept. A_10 still has 59,251 states, A_11 has none. The path is
  followed exactly up to 2 above its lowest height, and above that any path is allowed; with 3 in place of 2 the result is the same.
- *Checks.* Two programs written separately give an empty A_11. `stretches check` finds each round of
  300 random words, with its losses, gains and new tokens, among the runs of the transducer, and its rounds agree with
  `formulas()` of `py/roundmap.py` on 2,978 random words.
- *Why these stretches are the ones that matter.* Follow a cell of the tape from round to round. The height of
  the path there after a round is the exponent E of the round, up to the shift by one token at a peak, so each gain between the head and the cell raises it by 3 and
  makes every later loss there 8 times smaller. Losses can add up only where nothing gains.

It does not decide the machine. Two things are missing. *A number:* in searched words the loss in such a stretch, in units of a call at its lowest height, still
reaches 9 after 7 rounds and 3.75 after 11, so a bound that holds for any start word needs more than this. *The end of the word:* in the
run the path stays high from the leading V^a to the last V (10 or more above 0 in rounds 9 to 39), where losses weigh little, and
then falls to 0 in one long run of Q. A proof along these lines has to show that new Vs written into this last fall do not bring
the path down again.

    g++ -O3 -std=c++17 -o stretches c/stretches.cpp
    ./stretches run 14            # A_11 is empty, 7 seconds
    ./stretches run 14 2 3        # the same with the path followed up to height 3
    ./stretches check 300 1

**The path rises from every start (27 December 2026, computed).** Call the lowest height of the path between the leading
Vs and the last V the *floor* of a word; the last fall, a run of K and Q, does not count. Lowest floor F(r) found after r rounds:

| r | 0 | 2 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 18 | 20 | 24 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| all 13,529 start words of up to 11 tokens (from r = 16 on: 2,045 of up to 9) | 0 | 0 | 1 | 1 | 2 | 3 | 4 | 4 | 5 | 6 | 6 | 6 | 7 | 8 | 8 | 10 | |
| 13,577 random words v xⁿ s, up to a few hundred tokens | 1 | 1 | 1 | 1 | 4 | 4 | 5 | 5 | 6 | 7 | 7 | 7 | 8 | 9 | 9 | 11 | 13 |

Words that grew past 1,500 tokens were not followed further. The low values come from tiny words such as `V` and `VKVKVV`, not from long ones. So the data fit

> *for every start word and every r ≥ 8, if round r exists, its floor is at least r/2 − 1.*

This is a guess, not a theorem. The late losses of a round then all happen high up, where they weigh at most 2^(−r/2); together with a
bound on how many there are, that would settle the four machines. The losses inside a stretch are the subject of the section above.
The two statements may need each other: the last fall writes new Vs where x still has nonzero low bits, and
those bits come from the losses and roundings before it.

    python3 py/floor.py all 11 15          # 40 seconds
    python3 py/floor.py random 80 24 1

**A weight that bounds the losses, and what is left (27 December).** Two pieces were missing: a number for the
losses, and a reason why they shrink. The first is now there; the second is reduced to one statement about words.

*The weight.* Call a K free if it stands directly behind a V that itself stands directly behind a K or Q. Give every
other K or Q the weight 2^−h, h being the height of the path behind it, and let W be the sum over the word in front of
its last V. Then a round loses at most 13/16·W of its calls before the last V. So every V gets its call if W < 16/13.
Measured as a part of the calls that would be there without losses, 2^(1+h+3c) at height h after c gains, a token loses
as follows. By hand:

- A K or Q that is not free loses at most 1/4 of its weight: 2^−(h+2) if it acts as K, half of that if it gains as a Q,
  nothing if it acts as a Q without a gain.
- A free K always acts as a Q (x is odd behind a V), so it loses something only when it gains. Then its left neighbour
  is not a V but a K or Q that is not free, one step lower, and the loss is at most 1/16 of the weight of that token.
- A V loses only if its left neighbour answers B, so only in front of a K that acts as a Q, and only if n is even; the
  loss is half of 2^−h, h being the height in front of the V. If that K is not free, this is at most half of its weight.
  If it is free, the token in front of the V ends at height h. If that token is not free, the loss is half of its weight.
  If it is free, n is already odd behind it, and nothing is lost. The same holds behind a K that is not free but
  follows a V, so no token pays for two such losses.
- Together: 1/4 + 1/16 + 1/2 = 13/16.

On 20,000 random words the largest loss is 0.60 W, and every word without a next one weighs more than 16/13.

*The low end.* Cut each round word at the last place where its path is at height H. `c/lowend.cpp` lists every form that
the part behind the cut can take in later rounds, for every number of gains in front of the cut up to G (more gains add
nothing new in the cases tried), if the units and calls that arrive at the cut are nearly the full ones. The lists
close: 80 forms for H = 6 (x off by up to 1, calls short by up to 2 of 128) and 362 for H = 8 (up to 2, and 4 of 512),
and no form in them
breaks a round. `py/weights.py lowend` compares this with real words: in 28,269 and 23,496 rounds within these bounds
the next low end was in the list each time. (A first version left out the gains in front of the cut and gave other
counts; the run itself showed the mistake.)

*What is left:* the weight in front of a cell has to shrink from round to round. This is not proved.

- It cannot be asked of the whole word in a fixed number of rounds: behind a long climb V^a Q, one V at the bottom of
  the last fall makes the whole fall count, and the weight jumps by a large factor. This is why the word is cut.
- For the part in front of a cell, a search for the worst word (ratio of the weight after k rounds to the weight now
  plus 2^−a, a being the number of leading Vs) found 1.5 after four rounds, 1/2 after five, 3/4 after six and 3/8 after
  eight. These are the largest values found, not bounds.
- A first attempt to prove this with a finite automaton that knows only the lowest bits of the registers failed for 3, 4 and 5
  rounds with 1 to 3 bits. Real words built like the ones it fails on do lose their weight, so it seems that the
  automaton forgets too much.
- Along the run the weight falls by a factor of 2 every two rounds: 0.0039 in round 7, 4.8·10^−7 in round 31.

If the weight in front of the cut did shrink by a fixed factor every few rounds, up to what the low end feeds back,
then the two parts could be joined, and these four machines would never halt. The join itself would still have to be
checked.

    python3 py/weights.py lemma 20000 1
    python3 py/weights.py run 33
    for k in 4 5 6 8; do python3 py/weights.py prefix $k; done
    g++ -O2 -std=c++17 -o lowend c/lowend.cpp
    ./lowend 6 1 2 4 list | python3 py/weights.py lowend 6 1 2 4000 1
    ./lowend 8 2 4 4 list | python3 py/weights.py lowend 8 2 4 4000 1

**One round is enough for "never grows", and nearly for "shrinks" (27 December, later).** Compare the weight W in front
of a cell with the weight W′ in front of the same cell one round later, where a free K now counts half. If the path is
at height h at that cell, then W′ ≤ W + 2·2^−h, for words of every length. `py/onestep.py prove` shows this with a
complete search: an automaton of 870 states that knows only two bits of each register, with the least value of
(W − W′)·2^h for each state, in exact arithmetic. On 10,000 random words (320,414 cells) the bound holds, and −2 is
reached. "The inner weight never grows" above says this for the whole word; here it holds in front of every cell.

A proof of non-halting along these lines needs a factor ρ < 1: W′ ≤ ρ(W + C·2^−a) + Λ·2^−h, with a the number of leading Vs. This is
open. What was tried:

- *Fitted weights.* Let the weight of a token also depend on the two tokens before it and the one behind it (free Ks in an
  alternating stretch get weight 0). A linear program finds such weights with ρ = 0.9 for about 5,400 real words, including long
  ones that were made to break earlier weights. So real words do not rule out a factor below 1 in a single round.
- *Automata that forget.* With only the lowest bits of the registers no weights work for ρ < 1. After a climb of a few levels the
  automaton no longer knows what the last dip left in the registers, and allows words that do not exist.
- *A search with a stack.* A stretch that starts with a V and returns to its height adds to x − 2^h an amount that does not depend
  on what lies below it, and n behaves alike. So such stretches can be tabulated once and nothing has to be forgotten. With small
  registers this search ends in words that are not real; with registers of 8 to 16 values it passed 2 to 10 million
  states without a bad word and did not finish.

These three searches are experiments and not part of this folder; only `py/onestep.py` is a proof.

    python3 py/onestep.py prove
    python3 py/onestep.py check 10000 1

**Not one round, but six (27 December, evening).** The factor ρ < 1 for a single round is the wrong target for weights that look
only at the neighbours of a token. Let the weight of a K or Q depend on its kind (K or Q behind several Vs, K or Q
behind another K or Q, Q behind a single V, first or later tooth of an alternating stretch) and on whether a V follows.
A stretch that starts and ends at the same level can be repeated any number of times, so with ρ < 1 its weight per copy must shrink by ρ.
Ten such stretches of at most 42 letters cannot all do so with ρ = 0.95, whatever the weights are.
`py/sixrounds.py oneround` checks this in exact arithmetic with a multiplier for each stretch. A simple case:
with the weights used so far, a copy of VVKQVKVK weighs 1.5 now and 2 after one round.

Over several rounds the picture is much better. Take a stretch that starts and ends at the same level and never goes below it, and follow the weight on its
cells, in units of 2^−(old level). A stretch of weight 127 had weight 134 after one round and 0.3 after two. A search by random
changes for stretches of up to 160 letters (300 for six rounds) found these largest weights:

| rounds | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|
| largest weight found | 27.4 | 18.5 | 4.7 | 1.96 | 1.08 |

After three rounds the largest weight still grows with the length (8.75 for 40 letters). After six it does not seem to:
1.63 for 40 letters, 1.96 for 160, 1.82 for 300. All 167,000 repeated stretches tried (all up to 10 letters, random ones of 14 and
24 letters) lost their whole weight within six rounds.

*Conjecture: after six rounds the weight on the cells of such a stretch is at most C·2^−(old level), with C about 2, whatever its length.*

The conjecture does not say that the registers stay small: a stretch of the new word can run through several old levels, and g does
grow along the run. The next section proves it with 12 rounds and a larger constant, which is as good for the plan.

How the weights were found and ruled out: the search with a stack was made about 30 times smaller (one to two million states) by dropping
register values where the bound has room to spare, and by using that a large x-register comes with a large drop in weight. It then ended in words
that are real, up to a loss of 19 where 16 was allowed, and refitting the weights to them ended in the ten stretches above.

    python3 py/sixrounds.py oneround
    python3 py/sixrounds.py follow VVKQVKVK
    python3 py/sixrounds.py search 6 40 60 1

**Proved: after 12 rounds the weight is bounded, whatever the length (27 December, night).** Computed by a complete search over a finite automaton
(`c/weight12.cpp`), with the short induction and the sum below by hand:

> *Pieces without a gain.* Take a piece of a round word on which no token gained in the last 12 rounds. Its weight is at most
> 64·2^−m, where m is the lowest height of the path on the piece. The piece may have any length.
>
> *All words.* Take a word, 12 rounds later, and a cell. Let m be the lowest height the old word has in front of this cell,
> behind its leading Vs. The new weight in front of the cell, behind these Vs, is at most 85·2^−m.

- *The search.* It uses the automata of `c/stretches.cpp`, for 12 rounds in a row, and asks for the heaviest run instead of asking whether losses go on.
  Heights 0 to 3 above m are followed exactly. A part of the piece above height 3 is a shorter piece without a gain, so by induction it weighs at most
  64·2^−4 in the scale of m. With this charge the heaviest run weighs 50.25, and a part that does not come down again
  adds 4. That is 54.25 ≤ 64, so the induction closes, and 54.25 holds for all pieces. The last automaton has 2,226,417 states; the run takes under 10 minutes and 7 GB at most.
  With fewer rounds it does not work: up to 11 rounds some cycle still carries weight.
- *The height law* (`weight12 law`, all states): the path behind a new token is never below the lower end of its old token, plus 3 for each gain
  in front of it. This holds in each round, so also over 12.
- *The sum.* Cut the old word at the tokens where one of the 12 rounds has a gain. The piece behind the k-th cut lies at least 3k higher than the old
  word did, so it weighs at most 54.25·2^−(m+3k). The old token at a cut writes at most 4 cells, and each round can have 3 cells
  waiting, so it completes at most 40 cells of the new word. These hold at most 20 closing tokens, no lower than the old path plus the gains in front.
  The sum over all k is at most (54.25 + 20)·8/7·2^−m < 85·2^−m.
- *Checks.* States are joined by hash values and then compared edge by edge. A second program, written separately in Python, gives the same heaviest run,
  36, in the smaller case `run 12 0 4`, and also finds weight on a cycle for every smaller number of rounds. In 40,000 random words the heaviest piece
  weighs 3.8 and the height law holds.

*What this gives.* The next round is defined if the weight in front of the last V is below 16/13, and 85·2^−7 is. So the part of a word that was already
there 12 rounds ago can no longer do harm once its path stays at height 7 or more. No factor ρ < 1 is needed any more.

*What is missing for non-halting.* First, that the path does stay up: `py/floor.py` finds that it rises by one every two rounds, but this is not proved.
Second, the end of the word. The last V of a round word sits on cells that belonged to the last fall, or lay beyond the end, in the word before.
Twelve rounds earlier this place is far beyond the end (more than 7,000 heights below it at round 36 of the run), where the old height says nothing.
These parts have to be treated by themselves, as words that grow out of a fall. The next section does this.

    g++ -O3 -std=c++17 -o weight12 c/weight12.cpp
    ./weight12 run 12 3 64
    ./weight12 law
    ./weight12 check 20000 1

**Eight gains in every round are enough (27 December, night).** The two points that were missing above come down to one number per
round. A *gain* is a K or Q whose left neighbour answers B. The *floor* of a round word is the lowest height of its path behind the leading Vs and in front of
its last V. The *last fall* is what follows the last V.

> If the floor of a round word is at least 12, and every round from there on has at least 8 gains, the machine never halts.

The floor reaches 12 at round 13 (`1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`: 23, `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`: 25,
`1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---`: 24). From there on there are at least 17 gains in every round computed (754 at round 38), and the numbers grow
by about 15% per round. That there are always at least 8 is **not proved**; it is the one open point of this route.

*Proof of the statement.* By induction over the rounds: the floor stays at 12 or more, and the weight W in front of the last V stays below 16/13, so that the next round is defined.

1. *The last fall.* At height 0 the register x is at most the weight of the whole word, below 16/13 + 2, so x ≤ 3. Behind it only Ks follow, and x is 0 after two of them. So the last
   V of the next word is completed at height −3 at the latest, and nothing gains behind that place.
2. *Gains in the last fall.* Two neighbours never both gain. So behind a place of height h in the last fall at most ⌈(h+3)/2⌉ gains follow, and with 8 gains in
   the round at least 8 − ⌈(h+3)/2⌉ lie in front of it. So h + 3·(gains in front) ≥ 12 at every place of the fall down to height −3.
3. *The floor.* By the height law a new token ends no lower than its old token, plus 3 for each gain in front. In front of the old last V this is at least the old
   floor, and in the last fall at least 12 by point 2. So the new floor is at least 12.
4. *The weight.* Compare a word with the one 12 rounds before, and cut it at the places of the last Vs of the words in between.
   - In front of the first of these places: at most 85·2^−12 by the section above, and 20·2^−12 for what the last leading V completes.
   - Between the last Vs of word s and word s + 1 (s = 0, ..., 11) word s is a last fall. Cut it at the gains. Behind c gains of round s the path is at height max(12, 3c − 3) or more,
     and later gains lift it further. A piece without a gain weighs at most 20.75 times its scale if it was part of a last fall 1 to 11 rounds ago (`weight12 fall 11 3 64`), and 54.25 for 12 rounds.
     A cut adds 20. The sum of 2^−max(12, 3c−3) over c is below 6.15·2^−12. So such a part weighs at most (20.75 + 20)·8/7·6.15·2^−12, or (54.25 + 20)·8/7·6.15·2^−12 for s = 0.
   - Together at most (105 + 11·287 + 522)·2^−12 < 0.93 < 16/13.

The first 12 rounds after the start of the induction are computed directly (the machine is known to survive 61 rounds, its three sisters 39 at least, `gains.py run 39 B`, `C`, `E`).

*Checks.* `py/gains.py check` tests points 1 to 3 on random words: 326,000 rounds, 207,000 of them with 8 gains or more, no exception. Point 4 has room of a quarter.

*Why the open point is plausible.* No start word is known that has fewer than 8 gains after 12 rounds. A search by random changes over 35,000 words found 9 as the least
number in round 12, from the start word VVQQ, and 15 in round 14; longer words do worse than short ones. So the open point may even hold for every word: *after 12 rounds, every round has at least 8 gains.*
A complete search for this in the style of `c/stretches.cpp` was tried (not part of this folder) and is out of reach as it stands: the automata grow about tenfold per round,
because the rounds before the last one may gain as often as they like.

What the run itself shows: near its end the last fall has gains at the same heights every two rounds. From round 24 on, with a the number of leading Vs, even rounds have them at a+79, a+77, ..., a+7, a
and once at height −1, odd rounds at a+89 or a+84, ..., a+28 and at −1. The front of the word, which comes back every two rounds, fixes the leading digits of the registers in the
last fall, and with them these gains. This gives some 11 gains per round as long as the path behind the front stays above a + 89, but that needs more gains as a grows, so it is not a proof yet.

    ./weight12 fall 11 3 64
    python3 py/gains.py run 38
    python3 py/gains.py check 50 1
    python3 py/gains.py search 12 24 100 2

**Three ways to prove the eight gains that do not work (27 December, late night).** The open point stays open. What was tried:

- *Where the gains come from.* On the run, nearly all gains lie in the part of the word added in the last few rounds: in round 38, 625 of 754 behind the last V of the word
  before, 118 in the next two parts, 11 in all older ones (`gains.py ages 38`). Older parts can still gain, but do so rarely. So a proof has to work with the young end of the word. The front does not decide the number: start words with 8 to 80 leading Vs
  have about the same least numbers of gains in rounds 8 to 11, and no fewer in rounds 12 to 15 with a longer front.
- *A complete search with smaller automata.* The automata for "round N has no gain" were made as small as possible (deterministic, all states with the same future joined), and
  restricted to words that are the next word of another one, or of another next word. Registers were cut off at 4, so more was allowed than the machine does. They have 1026 states after four more rounds
  (4859 with the second restriction), and the one after that could not be built within 3.6 GB. With at most one gain it already fails at the second round.
  Allowing up to 7 gains over some 12 rounds is far out of reach this way. (This program is not part of this folder.)
- *The path does not fall.* If the path, some fixed number of rounds later, could only fall by a bounded amount on the cells of an old word, the old part would stay as high as
  the front and only the young end would be left. This is false. For V^a VQV K^(a+1) one long run of a single closer is used up only slowly, from its front end: 12 rounds later the path still falls
  by a − 26, and 14 rounds later by a − 49, for a = 80, 160 and 320 (`gains.py drop`). So no fixed number of rounds is enough for words of every length. Such words do no harm by themselves,
  as the height at their end still rises, to 42 after 12 rounds; but an argument about all words has to follow long runs without a gain.

What is left is an argument that uses more than one local part of the word: the registers at the start of the last fall come from the whole word in front of it, and they
decide how many gains the fall has in a single round.

    python3 py/gains.py ages 38
    python3 py/gains.py drop 80 14

**What stands below a fixed height: a finite list, whatever happens above (27 December 2026, computed).** Read a round word as a path. Keep
the tokens below a height H, and write one X for every stretch of the path at height H or more. In the run this *form* is `XQQQQQQQ`
for H = 7 in rounds 5 to 28: the last fall ends in seven Qs. When a round has few gains, new Vs can appear below H. This
section shows that this alone does no harm.

A stretch X acts on the tokens behind it only through the two counts. Write x + 1 = 2^h + e and m·n = 2^E·(1 − d), with h, m and E as above. X
raises e by some amount and d by some amount. Call these its *disturbance*, in units of 2^−H for e and of 2^−(H+1+3c) for d, c being the number of gains in
front of X. X may also have any number of gains.

> Suppose a round word starts with at least 8 Vs, its path stays at height 7 or more until the last fall, and from then on every stretch at height
> 7 or more has a disturbance of at most 8 units, in both counts, in every round. Then every later round is defined, and the machine never halts.

`c/lowforms.cpp` proves this by listing every form that can follow. Every stretch may choose its disturbance and its gains anew in each round, so it covers more
than the machine does. Below height 7 the token rules are followed exactly. The list closes with 7,600 forms, and none of
them can break down. It takes half a minute. Smaller cases:

| height H | allowed disturbance | forms |
|---|---|---|
| 4 | 1 | 34 |
| 5 | 2 | 85 |
| 6 | 4 | 387 |
| 7 | 8 | 7,600 |

So a disturbance of 1/16 of the full count does no harm. The statement asks for nothing about the number of gains.

- *Checks.* In 5,000 rounds of random words that keep to the bounds (3,001 rounds with H = 6, 2,000 with H = 7) the next form was in the list each time. An earlier version
  of the program failed this test in one round, and the mistake was corrected.
- *On the run.* The largest disturbance is 2 units in e and below 1 in d from round 8 to round 28, for this machine. For the three sisters it is at most 2 in all rounds computed up to 22.
- *What is missing* is a proof that the disturbance stays below 8 units. The proved bound of the section "Proved: after 12 rounds the weight is bounded" is too weak:
  it gives 54 units for a piece without a gain. A search for bad words, which pushes the disturbance in e as high as it can, reached 5 units two rounds after the
  start and only 2 units after five rounds, because new Vs that appear low down soon rise out of the way. (That search is not part of this folder.)
- *A trap for the next attempt.* Bounding the disturbance piece by piece does not work. If each piece that leaves the low part may meet the worst counts in every round, it
  still adds about 2 units ten rounds later. The bound has to follow neighbouring pieces together.
- *More digits are too expensive.* The 54 units come from automata that know two binary digits of each count (`c/stretches.cpp`). With three digits the automata grow
  5 to 7 times per round (1,061,581 states after four rounds, 5,335,033 after five), and two digits need twelve rounds. So this way does not lead from 54 to 8.
- *Another trap.* If the letters K and Q just below height H are forgotten, the list no longer closes. It does close if the letter directly behind a V is kept.

      g++ -O3 -std=c++17 -pthread -o lowforms c/lowforms.cpp
      ./lowforms list 7 8 5
      python3 py/lowforms.py check ./lowforms 7 8 2000 2
      python3 py/lowforms.py run 28 7

What a proof needs is still the tree-automaton description proposed above: Im³ described by the subtree registers
g and γ mod 2^k with bounded attributes, together with a bound of the form inner + descent < 1 on that description.

**The tree-automaton route (14 December, later still).** It fails in its finite-state form, for two reasons.

- *Weights cannot do it.* On threefold images the inner weight Ψ reaches 3.5 and Ψ + P reaches 6.5
  (`py/descent_weights.py 13`), yet every one of these words survives. Losses fall only on tokens with the wrong
  parity, so a bound has to know the parities.
- *The parities need unbounded registers.* A closing token's parity is the parity of g(w) for the subtree it closes,
  and g(V w K) = ⌈g(w)/2⌉, g(V w Q) = ⌊g(w)/2⌋ + 1, with g adding over siblings. Getting g mod 2 at nesting depth d
  needs g mod 2^d below it. A bounded automaton would need g to stay small, and it does not, even on the machine's
  own orbit. `py/descent_gmax.py` gives the largest g over rounds 5 to 45: 1, 2, 4, 6, 4, 7, 6, 9, 10, 11, 11. It
  grows roughly like the logarithm of the word length (26,198 tokens at round 45). Threefold images of short start
  words already reach g = 7.

So a proof of the three-round conjecture cannot be a finite tree automaton on (g, γ mod 2^k, modes). It would need an
argument that controls the low bits of g arithmetically, the same kind of statement as the open point of the parked
round-map work. The route is closed here.

**Halting.** The only halting transition is F on 1. F is entered only from E on 1 (0LF), and E only from C on 1 (0LE): the machine halts exactly when C reads a 1 with two 1s to its left, `1 1 C>1`. A normal tick cannot halt (it is proved to reach its end), so a halt can only come
at a phase end. In the round view, a halt needs a round whose C-calls die out before the last V or Q of the word
(above). This happens only if Λ(u_r) ≥ 2 for some round word, or if the word stops being balanced. Open: whether that ever happens.

## Status

Never halts (outside proof, section above). From this repository's own work it is open.

- Lean, kernel (`lean/Clock.lean`): `tick` (the clock for every k and every word, for each tick whose 2^k P-steps all come back, with the exact step count),
  `tick_left_end`; from `lean/Rules.lean` (`rule_sweep`, `rule_merge`, written by
  `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/gen_clock.py` with `bbtools.symtm.prove`).
- Lean, kernel (`lean/Sweeps.lean`): the sweep rules of the self-loops.
- Lean, kernel (`lean/HaltPred.lean`, written by `python3 ../1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/py/halt_pred.py 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- 1 2 3`):
  every configuration that halts after exactly 1, 2 or 3 more steps; `halt_iff_2`: the machine halts two steps later exactly from `1 1 C>1`.
- Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in
  10,000,000 by `native_decide`.
- Trusted computation: `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py` (the tick done at once, P computed by running the machine
  and memoized) gives the same time, block and word as `tools/c/tmrun.c` at every visit of the left end in the
  first 2·10^10 steps (`tmcheck`), and follows the run through 28 phases past 5.792·10^176 steps without a halt.
- Lean, kernel (`lean/Tokens.lean`, written by `py/gen_tokens.py`): the 13 one-call rules of the round transducer
  (`tok_*`), for every tape left of the token and right of it; each is cut into pieces checked by `rfl` and joined
  with `steps_seq`. `lean/Counts.lean`: from them, the count rules for every number of calls (`V_D`, `K_D_even`,
  `K_D_odd`, `Q_D_even`, `Q_D_odd`, `V_C_A`, `V_C_B_odd`, `V_C_B_even`, `K_C_A_even`, `K_C_A_odd`, `K_C_B`, `Q_C_A`,
  `Q_C_B`) in the `Seg` form of busycoq PR 48.
- Trusted computation: `py/roundmap.py`, the exact round map (above): equal to the plain run (rounds 0 to 6), to the
  clock simulator (rounds 0 to 27) and to the machine on 512 random words; no halt to 10^22,682 steps.
- Lean, kernel (`lean/Round.lean`): `round_step` (the machine follows the round map on every word that meets its
  conditions), `next_sound`, `blank_to_round0`, `nonhalt_of_rounds` (the round map defined on every round word
  implies no halt from blank tape). Lean, `native_decide`: `reaches_round61` (the machine reaches round 61, a word of
  254,324 tokens, without halting). `lean/RoundFar.lean`: no halt in the first 10^3,842,000 steps, and long bounds
  for the three siblings (97 rounds each).
- Trusted computation: `py/potential.py`, the potential σ ≥ 2 − Λ at every token of rounds 0 to 47, Λ < 2 on each
  round word, and the round defined on 3,000 random balanced words with Λ < 2.
- Trusted computation: `py/descent.py`, deaths of the round map only at rounds 0, 1 and 2 after any start word of at most
  17 tokens (exhaustive, 7 rounds each). `c/late_death.cpp`: a word of 29 tokens dies at round 3, so the three-round
  conjecture is false; no death found after four or more rounds.
- Trusted computation: `py/qweight.py`, the Q-weight law W_Q(next(u)) = 1 − G(u) (exact, rounds 0 to 29 and 100,000
  random words), the bound δ_end ≤ (W_Q + W_K + P)/2, and so the survival test W_K + P < 1 on round words.
- ngramcps (widths 2–6), `bbtools.ctl` and `bbtools.invariants` (earlier batch runs): nothing.

## Scripts

- `py/rounds.py M LOG10STEPS [SECONDS]`: the round words `0 u A>0` over V, K, Q (exact, accelerated by `clock.py`).
- `py/calls.py M MAXSTEPS`: entries of the head into each token during a round (direct simulation).
- `py/roundmap.py run N [--start S]`: the exact round map for N rounds (`--start B`, `C` or `E`: the sibling holdouts
  with this table); `roundmap.py direct N` and `roundmap.py check REF` compare it with the plain run and with a list
  of exact round words (`rounds.py` with exact step counts).
- `py/gen_tokens.py > lean/Tokens.lean`: the one-call rules in Lean.
- `py/closedset.py counter N` / `staircase N` / `frozen N` / `perturb N` / `random N` / `sawtooth R`: the closed-set search ([CLOSEDSET.md](CLOSEDSET.md)).
- `py/settle.py margin N [--start S]` / `factors N`: how much of the margin the settled part of the word gives ([CLOSEDSET.md](CLOSEDSET.md), section 9).
- `py/qweight.py law N` / `random N` / `images L` / `orbits N R`: the Q-weight law, the survival test W_K + P < 1, and which round words die.
- `py/descent_weights.py L` / `py/descent_gmax.py L`: Ψ, P and δ_end by depth; the largest subtree register g on images and on the run.
- `py/descent_stats.py L` / `py/descent_factors.py L k SEED N`: δ_end by depth and by number of gains; the factor-language test.
- `c/cascade.cpp`: `all` / `beam` / `digits`: breakdowns after D rounds over all start words at once.
- `c/late_death.cpp`: `follow WORD`, `all L`, `search D SECONDS SEED MAXLEN ITER`: aimed search for words that die late;
  `repeat D SECONDS SEED MAXREP [X]`: the same for long words a xⁿ b;
  `patterns L [PART PARTS]`: the loss per copy, by round, of every repeating pattern of L tokens;
  `fate L [PART PARTS]`: after how many rounds each of them gains or becomes (VK)^m.
- `py/floor.py all L ROUNDS` / `random SECONDS ROUNDS SEED`: the lowest height of the path in front of its last fall, by round.
- `py/weights.py lemma N SEED` / `run N` / `prefix K [WORD..]` / `lowend H X N WORDS SEED < LIST`: the weight that bounds the losses of a round, along the run and in front of a cell; real words against the list of low ends.
- `py/onestep.py prove` / `check WORDS SEED`: in one round the weight in front of a cell grows by at most 2·2^−h (complete search, exact).
- `py/sixrounds.py follow S [ROUNDS]` / `search ROUNDS LETTERS SECONDS SEED` / `oneround`: the weight on the cells of a stretch over several rounds; why weights by neighbours cannot shrink in every round.
- `c/lowend.cpp`: `H X N G [list]`: every form of the last part of a round word, from height H down, if the part in front loses little.
- `c/weight12.cpp`: `run 12 3 64`, a piece without a gain in 12 rounds weighs at most 64·2^−(lowest height); `fall 11 3 64`, the same for pieces of a last fall; `law`, the height law; `check WORDS SEED`.
- `c/lowforms.cpp`: `list H N GAINS`, every form of the part of a round word below height H, if the stretches above disturb it by at most N units; `py/lowforms.py check` / `run`: the list against real rounds, the disturbance along the run.
- `py/gains.py run ROUNDS [START]` / `check SECONDS SEED` / `search ROUND LETTERS SECONDS SEED`: gains, floor and last fall by round; the argument "eight gains are enough" on random words; start words with few gains.
- `c/stretches.cpp`: `run J [BITS HIGH]`, no stretch without a gain in 12 rounds keeps losing; `check WORDS SEED`.
- `py/descent.py exhaustive L D` / `random N LMAX R SEED` / `hill D RESTARTS SEED`: at which round after an arbitrary start word a death can happen (0, 1 or 2 so far).
- `py/potential.py rounds N` / `random N` / `laws N` / `margin N` / `structure N` / `psi N`: the potential σ and the sum Λ on the round words, the claim
  "Λ < 2 gives a next round" on random words, the token and height laws of the map, the survival margin, the subtree laws of the two registers, and the monotonicity of the inner weight Ψ.
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- tmcheck 2e10` — compare with `tmrun` at every visit (a few minutes).
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- run 1000` — the phases up to 10^1000 steps.
- `python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/gen_clock.py 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` — writes `lean/Rules.lean` and `lean/Clock.lean`.

## Next steps

The round is proved in Lean for every word (`round_step`), so non-halting is now `∀ k, iterF next k VKQ ≠ none`
(`nonhalt_of_rounds`). By the potential above, it is enough that every round word is balanced, starts with V and
has Λ(u) < 2. Left:

0. (14 December, corrected 25 and 27 December) Prove the five-round descent above (three rounds are not enough, four leave no margin): find the defect a dying word must have, and show that it
   cannot survive that many preimages. That alone closes this machine and its three siblings.
1. A set of words that the round map keeps, inside {balanced, starts with V, Λ < 2}. The run suggests a frozen head
   `V^a s V^8 s V^9 s V^15 ...` (s alternating K and Q, a growing by one every two rounds), with the rest of the
   path far above height a and a straight final descent. Random words of the plain shape are not kept, so the set
   has to say more about the middle. The token and height laws above reduce this to two points: the triple
   [V answering a B][Q][K-like], which can grow its weight by 6/5, and a lower bound of two gains per round, which
   keeps the old final descent light once it becomes part of the inner word.
   [CLOSEDSET.md](CLOSEDSET.md) (5 December) reports the search. No closed set was found. Staircases
   (single separators between V-runs of length 2 or more) are frozen: two rounds later they come back with one V
   more in front, by a token-by-token argument. In the run, the first a + 56 tokens are frozen with period 2, and
   the rest never comes below height a + 35. A set described by path shape alone cannot be closed, though: a
   sawtooth (V K)^k holds its weight in place for k rounds, and the inflow bound needs gains in the body. What is
   left is a condition on the body's pseudo-random parities that keeps its weight shrinking like 2^(−a).
   With the Q-weight law (7 December), the condition to keep is W_K + P < 1 rather than Λ < 2.
   (26 December) Measured: the settled part of the word repeats every 4 rounds, but it gives too few gains to keep the final
   descent long. The margin comes from the layers written in the last few rounds, so a frozen head cannot carry a proof (CLOSEDSET.md, section 9).
2. The potential lemma in Lean: Λ(u) < 2 (or W_Q ≤ 1 and W_K + P < 1) and balance give `okW`, the conditions of
   `next` and decoding.
   Decoding follows because a final `10` is always preceded by a final ending in `01`.
3. The same for the three siblings with this table, which follow the same map from their first round word.

## Pages

- [`pages/holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/explainer.html`](../../pages/holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/explainer.html)
- [`pages/holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/proof-status.html`](../../pages/holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/lean/check.sh
holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/lean/check_big.sh    # 97 rounds for each of the four machines, 13 min, 4 GB
./tmrun 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- 20000000000 at C L 1500
python3 holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/clock.py 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- tmcheck 2e10
python3 holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/py/roundmap.py direct 7
python3 holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/py/roundmap.py run 62
cd holdouts/1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/py && python3 potential.py rounds 48 && python3 potential.py random 3000 && python3 potential.py laws 30 && python3 potential.py structure 26 && python3 potential.py psi 40 && python3 qweight.py law 30 && python3 qweight.py random 100000 && python3 qweight.py images 14
```

## The phase map: one map for the four machines with this table (25 December 2026)

Lean (kernel) proves, with no hypothesis, that this machine halts from blank tape exactly when the orbit of the phase map from state A reaches `halt`: `halts_iff` in `lean/PhaseMap.lean`.
One step of the map does all the ticks the zeros and the trips allow, then runs cell by cell to the next tick start (`tools/lean/TM/ClockPhase.lean`).
The same map, from other start states, decides the other machines with this table: `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`, `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`, `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---`.

The round map (`lean/Round.lean`) describes the same run in larger steps; it needs each round to be defined, while this statement has no hypothesis.

Check: the map's tick starts, computed by `R02-clock-word/py/cwmodel.py`, all occur in order in the plain run: 9 map steps in the first 6·10^6 steps (`R02-clock-word/py/orbitcheck.py`).
Whether the orbit reaches `halt` is open.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---`](../1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---/README.md): rename A→D, B→E, C→B, D→C, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror
- [`1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`](../1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---/README.md): rename A→C, B→D, C→A, D→B, E→E, F→F and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`](../1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---/README.md): rename A→D, B→A, C→B, D→C, E→E, F→F; it is this table started in state B

<!-- end of related machines -->
