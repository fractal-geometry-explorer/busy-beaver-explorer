# Searching for a closed set of round words (5 December 2026)

The README reduces non-halting to one statement: a set of words that the round map `next` keeps, on which
Λ(u) < 2 (or, more directly, on which `next` is defined). Lean already has `nonhalt_of_rounds`, so such a set,
with a proof that it is closed, would decide this machine. This note records the search. **No closed set was
found.** What the search did find is which parts of a round word are rigid, which parts are not, and why a set
described by path shape alone cannot work. The script is `py/closedset.py`.

## 1. Λ < 2 is far from closed, even near Λ = 1

`python3 py/closedset.py counter 12`: the word V^n K Q K^(n−2) has Λ = 1 + 2^(−n), as close to 1 as we like,
and one round later Λ is about 1.38. The descent K Q K…K has no gain before it. Its K-like tokens become K or Q
one level up, and a gain at the bottom of the descent turns them all into inner tokens of the new word.
Λ falls back towards 1 in the next rounds and none of these words dies. Still, a closed set needs more than a
bound on Λ, however tight.

## 2. Rigid part: staircases are frozen

Call a word a *staircase* if it is V^a s₁ V^k₁ s₂ V^k₂ … s_m V^k_m, with each separator sᵢ a single K or Q, all
kᵢ ≥ 2 and a ≥ 2, followed by anything. Then

  **next(next(u)) begins with V^(a+1) s₁ V^k₁ … s_m V^k_m:**

the same separators and the same runs, one V more in front. `python3 py/closedset.py staircase 3000` checks this
on 3,000 random staircases, with separators in any phase and random descents: no exceptions.

Why it holds, token by token, from the rules in the README:

- A separator closes the V right before it, so the subword it closes is empty and g = 0. By the subtree law, a
  K is then Q-like and a Q is K-like, whatever the rest of the word is.
- The V before a separator receives an even number of C-calls, because its own right neighbour is a V answering A,
  and that doubles n.
- A Q (K-like, answering A) loses. It becomes K, one level higher (1 + h + 3c).
- A K (Q-like) answers B. It is absorbed, and the V before it answers B. With n even, that V becomes Q V, so the
  new Q sits at the old height (h + 3c).

So each separator alternates Q, K, Q, … and climbs exactly one level every two rounds. That is the rate at
which a grows. Relative to a, a staircase never moves, and its Λ-weight is a fixed multiple of 2^(−a).

## 3. The run: a frozen prefix, then a floor

`python3 py/closedset.py frozen 42`. From round 10 on, every round word u_r has these properties:

- **The prefix is frozen.** The first a + 55 or a + 56 tokens, up to height a + 36, come back unchanged two
  rounds later, with one V more in front. This prefix is V^a s V^8 s V^9 s V^15 … with s alternating Q and K.
  It is not a pure staircase: some V-runs have length 1. It is still exactly 2-periodic through round 41.
- **The rest has a floor.** After the prefix, the inner path never comes below height a + 35. Rounds 10 to 41
  all give 35 or 36.
- **All low losses are in the head.** The only losing tokens with weight above 2^(−a−20) are three head
  separators, at relative exponents 0, 7, 15 (rounds with s = Q) or −1, 6, 14 (rounds with s = K). That is the
  constant (Λ − 1)·2^a = 3.0235.
- **The rest is tiny.** The inner weight beyond position a + 40, times 2^a, stays at 2^−30 or 2^−31.
- **Clusters.** Runs of two or more adjacent K/Q (the only places where gains can occur) are born just above the
  floor, at relative height 35, once every four rounds. They then rise: 35, 66, 88, 116, and out of sight.

## 4. Robustness

- **Body flips.** `perturb 30`: 30 copies of round 16, each with 1 to 200 random K↔Q flips beyond the head.
  Every copy gives the same max (Λ − 1)·2^a = 3.0235 over the next 14 rounds.
- **Random words.** `random 3000`: of 3,000 random balanced words (Λ not restricted), 8 die within 20 rounds.
  The rest survive.
- **Sawtooths.** `sawtooth 26`: a sawtooth (V K)^k is the one shape found that holds its weight in place for
  many rounds (section 5). Placed right under a staircase head, with k = 10 or 30, it is dissolved within about
  ten rounds, and (Λ − 1)·2^a settles at 3.02–3.03, as in the run.

## 5. Why a set described by shape alone cannot be closed

The README shows that the inner weight Ψ never grows, except by the inflow I from the old final descent. So
Λ < 2 can only fail through inflow. Two facts make any bound that ignores the counts' parities fail:

- **Weight can sit still.** In a sawtooth (V K)^k, each K is Q-like and is replaced in front of its V, at the
  same height, as long as the V receives an odd n. The V-runs have length 1, so nothing forces n to be even, and
  the teeth stay put for up to k rounds (the README's `'V'*20 + 'VK'*32 + 'Q'*20` example).

  So "every inner token climbs at least one level in two rounds" is false in general. The two-round lineage
  check finds violations in 5,928 of 60,255 small Dyck words, and also in the run, at relative heights 39 and up.
  Weight that sits still while a grows becomes relatively heavier: it doubles against 2^(−a) every two rounds.
- **The inflow needs gains.** The inflow is about 2^(−t)·8^(−c_desc). Here t ≈ log₂(2/S) is the run of leading
  1s in the C-count at the end of the round, and S is the survival sum. If the losses outside the head do not
  shrink like 2^(−a), then t stops growing. The inflow is then summable only if c_desc, the number of gains
  before the descent, grows. Gains come from clusters in the body.

  The body's parities are the low bits of the C-counts of earlier rounds. These are bits of numbers with
  thousands of digits (the γ register of the README reaches 538 bits by round 28), so no bounded register
  describes them.

So a closed set has to say, for the body above the floor, something that keeps its weight shrinking like
2^(−a): no long sawtooths low down, and enough gains. In the run, that holds with a huge margin: the floor sits 35
levels above the head, and c_desc is in the hundreds by round 30. But it is a statement about pseudo-random bits.
It is not a statement about the shape of the path.

## 6. The siblings

The three sibling holdouts follow the same map from other first words, and they settle into the same kind of
regime, each with its own frozen head:

| start | (Λ − 1)·2^a, rounds 24 to 35 | frozen prefix after V^a |
|---|---|---|
| A (this machine) | 3.0235 (period 2) | 55–56 tokens |
| B: `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | 3.33 / 3.54 / 3.33 / 3.52 (period 4) | 11–12 tokens |
| C: `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | 4.70 / 4.89 / 4.70 / 4.88 (period 4) | 16–17 tokens |
| E: `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | 6.02 / 6.03 / 6.02 / 5.03 (period 4) | 1–2 tokens |

Their frozen prefixes differ, so one closed set will not decide all four. A method that works for one (a frozen
head, plus a body condition) should carry over to the others.

## 7. What a proof still needs

1. **The frozen head, for every a.** The prefix is finite apart from V^a, and the round processes tokens from
   the head outwards. So its image depends only on the prefix and on the mode at its last token. This is a
   finite check, like the staircase lemma, and it could be written in Lean next to `Round.lean`.
2. **A body condition that the map keeps.** It has to force the body's weight to shrink like 2^(−a), and keep
   the floor at least about 30 levels above the head. Path shape is not enough (section 5). The condition has
   to limit sawtooths near the floor, or give a lower bound on the clusters (gains) the body keeps producing.
   This is the open problem. It looks like a statement about pseudo-random bits, of the kind Collatz-like
   machines need, more than a regular language.
3. Given 1 and 2, the inflow bound and Λ < 2 follow from the README's potential argument (Ψ never grows except
   by inflow).

## 8. The Q-weight law (7 December 2026)

`py/qweight.py` adds an exact law: the Qs of a round word, weighed by 2^(−height), weigh exactly 1 − G, where G is the
sum of the deficit increments at the gains of the round before (README, "The Q-weight of a round word"). With it,
a round word has a next round as soon as W_K + P < 1 (Ks plus peaks), which is weaker than Λ < 2. Two
consequences for the search:

- Every round word has W_Q ≤ 1, so a closed set only has to control the Ks and the peaks.
- Being a round word is not enough. Of the 136,100 round words that are images of words of at most 14 tokens,
  249 have no next round. All of them start with at most 4 Vs, and all have W_K + P ≥ 1.75 (`qweight.py images 14`).
  The set still has to hold the low part of the path down, as the frozen head does.

W_K + P is not monotone: it can jump from 0.0005 to 1.0005 in one round, when the new word ends in a V. So the test
alone does not give a closed set either.

## 9. Where the margin comes from (26 December 2026)

`py/settle.py` asks whether the part of the body that has come to rest could carry a proof. All of this is measured on
the exact round map, rounds 16 to 26, for this machine and its three siblings.

- **The body comes to rest with period 4.** Compare the body (the word after its leading Vs) with the body four rounds later.
  They agree on a prefix that holds between 26% and 66% of the body, far more than the 55 tokens that repeat with period 2.
  There are no gains inside the settled part.
- **The final descent grows by the factor 3·(gains)/H per round.** The new descent has a length of about 3 times the number
  of gains. In these rounds the factor lies between 0.91 and 1.68.
- **The settled part is not enough.** Next to the settled part, the old descent makes gains at a rate of only 0.24 to 0.68 on
  the same scale, always below 1. With these gains alone the descent would shrink, and in the end the old descent
  would land low in the word, which is how a word dies. The rest of the gains come from the unsettled part, written in the last few rounds.
- **The settled part is not a simple pattern.** `settle.py factors 38`: the number of different factors keeps growing with
  the word (5,163 of length 16 by round 38, 585 of them new in that round), and the longest run of Vs grows from 11 to 19 or 20. A
  substitution rule with finitely many blocks would give a number of factors that levels off.

So a proof has to bound from below the gains in the newest few layers of the word, where the bits are those of the last C-counts.
A frozen head, even a long one, cannot do it. This closes the route "frozen head plus a small condition on the body" of section 7. It does not
touch the four-round statement of the README, which stays open.
