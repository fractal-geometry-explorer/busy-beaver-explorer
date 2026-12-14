# busycoq #156's reversal on the seven visit-carry machines (14 December 2026)

Follow-up 2 of [`outside-proofs-dec12b.md`](outside-proofs-dec12b.md) (item 27 of the 14 December list). #156 does
not prove that calls return. It shows that a halt would give a finite certificate, then rules the certificate out by
descent on its size. The question here: does that help on the seven machines whose tails use the letters
{`11`, `1010`, `1011`} / {`00`, `01`} ([`visit-carry-generalization-dec12.md`](visit-carry-generalization-dec12.md))?

## Where the seven machines stand

The seven machines live on two tables, and on both the "do the calls return" part is already proved for every word:

| table | machines | what is proved for every word | what is open |
|---|---|---|---|
| T20 | `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`, `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`, `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`, `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | `round_step`: a whole round, with every call counted, whenever the round map's conditions hold; `nonhalt_of_rounds` | that the round map stays defined on the orbit |
| T45 | `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`, `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---`, `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | the clock tick, the stack of a failed tick, and `halts_iff` for the phase map (no hypothesis) | which word fronts P leaves at a failed tick |

So on these machines the recursion that #156's trick works around is not where they are stuck. What is left is a
question about an orbit. A halt's certificate is then the finite orbit itself, and a descent on it has to say how far
back from a dying word the orbit can reach. For T20 that question turned out to have a sharp answer. The T45
machines are the subject of item 26 (port of PR 48's clock proof), so they were not tried here.

## T20: deaths happen only in the first two rounds

A word u of the T20 round map *dies* when `next(u)` is undefined. Halting of the four T20 machines needs a round word
that dies. `py/descent.py` (in the folder of `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`) starts from arbitrary words w
and records the first round d at which next^d(w) dies.

| test | words | deaths at round 0 / 1 / 2 / ≥ 3 |
|---|---|---|
| exhaustive, all Dyck-prefix words of 1 to 15 tokens, 7 rounds | 636,977 | 29,854 / 696 / 22 / **0** |
| exhaustive, 1 to 17 tokens, 7 rounds (`descent.py exhaustive 17 6`, 7 min on 4 cores) | 4,480,813 | 200,671 / 4,048 / 95 / **0** |
| random words of up to 90 tokens, 8 rounds (`descent.py random 4000 LMAX 8 SEED`, 4 seeds) | 16,000 | deaths only at rounds 0 and 1 |
| hill-climbing on w, maximizing the deficit δ_end after d rounds (`descent.py hill d ...`) | | d = 2: deaths found; d = 3: largest δ_end 0.742; d = 4, 5: largest exactly 1/2 |

A word dies when δ_end ≥ 1. The 95 deaths at round 2 all have 2 or 3 leading Vs, for example
`VVKVVVKQVKVKVVQVKVVKQVVKQKKQ`.

**Conjecture (three-round descent).** For every word w that never goes below height 0 (a Dyck prefix, the words tested above), if
next^3(w) is defined then next^4(w) is defined. Every round word from round 1 on is such a word (round 0, `VKQ`, is not).

With `nonhalt_of_rounds` (Lean) and the computed rounds 0 to 61, this would prove that all four T20 machines never
halt (the siblings reach a round word within 34 steps and then follow the same map). It is exactly the kind of
statement #156's method proves: no counts, no orbit, only "a dying word has a defect, a preimage of a word with that
defect has a weaker one, and three steps back there is none". It is also much smaller than the closed set that
the earlier search ([`CLOSEDSET.md`](../1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/CLOSEDSET.md)) looked for and did not find.
The data also suggest a margin: δ_end ≤ 1/2 on every fourfold image.

**What is not done.** The defect classes themselves. What is known about them so far:

- dying images have W_Q between 0.62 and 0.99 and W_K + P between 1.16 and 6.5 (W_Q ≤ 1 is the Q-weight law);
- twofold images that die end in `…KQKKQ`, `…VKQQQ` or `…VVKQ`.

So the defect sits at the bottom of the word, where the calls written on the blank tape come back as the final
descent. The README's earlier "dangerous bottom case" (no gain before the trailing Q block) is the natural first
candidate.

## Attempt at a proof (same day)

**Attempt at a proof (14 December, later).** Three things were learned.

- *The conjecture is a closed-set statement.* next(Im³) ⊆ Im⁴ ⊆ Im³, where Im^d is the set of d-fold images of
  Dyck-prefix words. So the conjecture says that Im³ is a closed set on which the map is defined. It names a closed set
  but does not describe it, and a proof has to describe it. That is the open point of [`CLOSEDSET.md`](../1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/CLOSEDSET.md) again, with an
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

What a proof needs is still the tree-automaton description proposed above: Im³ described by the subtree registers
g and γ mod 2^k with bounded attributes, together with a bound of the form inner + descent < 1 on that description.

## Tree-automaton route (same day)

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

## Next

1. (Closed: see the two sections above.) Classify the bottoms of dying words, of their preimages, and of their preimages' preimages, exhaustively up to
   17 tokens, and look for three nested finite classes D_0 ⊇ next⁻¹-closure ... with D_3 empty. A proof by a finite
   check on the bottom k tokens plus the existing token laws would then go to Lean next to `Round.lean`.
2. If the classes need counts, state them with the deficit δ and the subtree registers g and γ of the README.
3. T45 (item 26): the same reverse question, "how far back can a halting word front reach", may be worth one
   exhaustive test with `py/cwmodel.py` before porting PR 48.
