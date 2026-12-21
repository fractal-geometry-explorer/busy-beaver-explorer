# XOR bouncers: search for a closed description of the right-end tails (22 Nov 2026)

Machines: 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB--- and its five siblings (see that holdout's README,
"The right-end layer"). Model: py/endlayer.py (G, split, explore), merged in PR #434.

## What was tried (machine 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---, free parity bit every round trip)

- Token n-grams over classes (odd 1, 3, 5+; even 2, 4, 6+; gap 000 / 00 / none / other; end), grown from a
  100,000-tail BFS, refined by sampling tails from the n-gram language, applying G and adding new n-grams:
  n = 2, 3, 4, 5 reach a halting tail. n = 6 looked closed at 4,000 samples per round, but with longer tails
  and larger groups it also reaches one: 1 3_0 2 3 183 1 1_0 1$.
- The same, with every maximal run of regular odd groups compressed to (first E classes, last E classes,
  length mod 2): (n, E) = (3, 2), (4, 2), (3, 3) all reach halting tails, e.g. 1 3_2 1_0 1$ and
  3_2 3 1 3 3 6 1 1 3_2 79 3 3 1 1 5 60 1 1_0 1$.
- Two-automaton CTL by SAT (tools/py/satctl.py): UNSAT at (nL, nR) = (4,16) dd, (6,20) dd, (8,14) dd,
  (4,24) dn. (10,40) dn and (6,60) dn were still running after 75 minutes.

## What was learned

- A touching single 1 (`1_0`) is short-lived: it is destroyed as soon as the rightward sweep reaches it
  (`1_0 1$` -> `1$`). It survives only while the sweep turns back before it.
- Halting tails found: `2j 1_0` (even in a first slot); `3_2 1_0` with 3_2 in a second slot; and
  `2j b 1_0` with b odd (the turn at the even rewrites b into the even b-1, then that halts).
  `2j 1 1 1_0` does not halt.
- So the danger is a turn-back defect at the front of a frozen stretch whose far end is `... 1 1_0`.
  Stretches of odd groups between them can be arbitrarily long, so any fixed window misses it. A closed
  description has to carry a mode (frozen / doubled / slot parity) along a stretch: a DFA, not an n-gram.
- In the real runs the tails are short (about 400 different ones in 10^10 steps) and go back to `2$` often.
  The free-parity system reaches much longer tails (23 tokens in a 100,000-tail BFS, about 50 in biased
  random walks). It is still not clear whether the free-parity system can halt at all.

## Suggested next steps

1. Write G as a symbolic token transducer: right sweep with states E/A per token class, turns, the 3_2
   offset pass, then the left sweep. Check it against Model.G. Then search for a DFA over token classes,
   for example by L*-style learning with Model.G as the oracle on representatives.
2. Or fix the left automaton to a hand-made letter parser (s = 0111, c = 1111, left-end prefix 11) and let
   SAT search only for the right NFA.

## Symbolic G: the recursive form (found 22 Nov 2026, evening)

Write y for the rest of the tail after a front pattern p. Checked on 400 random BFS tails y for each p
(machine 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---). Every front pattern falls into one of three kinds:

- **freeze**: G(p y) = h · y[j:]. The sweep turns back, and y is unchanged except its first j tokens.
- **continue**: G(p y) = h · G(y).
- **double**: G(p y) = h · G(G(y))[1:]. The part right of p gets two round trips. Exact example, 3000/3000:
  G(3_2 y) = 1 (a+1) · rest, where a · rest = G(G(y)).

Table (k = 0 freeze, 1 continue, 2 double; j = tokens of the image eaten by the head h):

| p in a first slot | k, j | p in a second slot (after an odd group) | k, j |
|---|---|---|---|
| odd m_0 | 0, 1 | m (gap 000), any m | 1, 0 |
| odd m_2 | 2, 1 | m_0, any m | 2, 1 |
| odd m_5 | 1, 0 | m_5, any m | 0, 1 |
| even m | 0, 1 | m_2, any m | depends on y (216/400 fit 0, 1) |
| even m_2 | 0, 1 | | |
| even m_5 | 0, 0 | | |
| even m_0 | depends on y (54/400 fit 0, 2) | | |

So G is not a finite-state transducer. Each short gap doubles the speed of everything to its right, and
nested gaps compound, so G of a tail with k short gaps involves up to about 2^k round trips of its last
stretch. A regular invariant therefore has to be stable under G^(2^k) for every k on the stretches
between defects. Since the stretches can be any odd groups, the natural abstraction is: defects, plus a
wildcard stretch, plus slot parity.

Halting with 1_0 next (p, then 1_0, then the end piece): a first-slot p halts iff p is an even m with gap 000.
A second-slot p halts iff its gap is 00 or 5 zeros, for every m from 1 to 8.

## Later checks (22 Nov 2026, night)

- Free-parity BFS with a C-backed G (scratch fastmodel.py): 1,500,000 tails, to depth 46, longest tail 36 tokens,
  no halt and no model exception, for machine 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---. So the end layer
  looks safe for every bulk, but the reachable set keeps growing.
- Abstract BFS over whole tails, with runs of odd groups collapsed to (first class, last class, length mod 2),
  reaches a halt: e+ S 1_0 1$ -> ... -> 1 3_0 2 1 1_0 1$. The cause: an even counter 2j pays out j-1 single
  groups, so whether the next defect lands in a first or a second slot depends on j mod 2 (and pairs (a, b)
  produce (a-1)/2 ones, so on a mod 4). The reachable tails keep correlations mod 2 between counters and the
  stretches after them. Classes must be taken mod 4, and an invariant must carry parity sums along stretches.
- L* (doom-to-depth-3 as the membership oracle) does not converge: the class "5+" is not uniform (thousands of
  disagreements between representatives 5/9 and 6/10), and the table blows up.
- k-tails state merging on 300,000 BFS tails (classes mod 4, read from the end): 68k to 122k states, not
  closed (about 70% of sampled images fall outside). It memorizes and does not generalize.
- The front laws for an even group touching the next one (2j_0) depend on the next 2 or 3 tokens. Laws that
  continue in the second slot have the form G(p y) = h . G(1 y)[j:] (scratch miner2.py output, mined2.txt).

Status: no closed description found. The obstacle is structural (speed doubling behind short gaps, plus mod-2
correlations between counters and stretches), not a matter of a larger search.

## Parity-sum invariant: first try (22-23 Nov 2026)

- GF(2) linear relations among (token class mod 4, parity of distance from the end, parity of index) counts,
  over 200,000 reachable tails: 12 relations, all trivial. They say some classes never occur in some
  positions, plus identities on the length.
- Positional table over 300,000 reachable tails (class: counts at end-distance even/index even, even/odd,
  odd/even, odd/odd): 1_0: 1, 2, 58, 63; 2_0: 0, 0, 6, 9; 3_0: 16989, 16989, 51245, 51388. Tails always end in
  1$ or 2$. So a touching 1 almost always sits an odd number of tokens before the end, but not always (3 of
  124), so this is no invariant by itself.
- The halt comes from the alignment between a counter's payout (j-1 single groups), the stretch after it, and
  the 1_0. A plain parity count over the whole tail does not capture that.

## Token-level DFA by SAT + simulator counterexamples (23 Nov 2026)

Scratch: dfasat3.py (Heule-Verwer style DFA identification with CaDiCaL; constraints = start 2$ and 3,000 BFS
tails accepted, halting tails rejected, and "t accepted => split(G(t), y) accepted" for sampled t; each round
samples accepted tails from random generators, runs G, adds every failure). Classes: m exact up to 4, else
parity and m mod 4; gaps 000, 00, 5, none, other, end.
- A 3-state and then a 4-state DFA reading from the end accepted all BFS tails and passed small tests, but a
  100,000-tail test found escapes and accepted halting tails (64 1_0 1_2 2$, 4 1_0 2_5 3$).
- After 8 hours: reading from the end, 5 states, still 2 to 50 counterexamples per round. Reading from the front,
  4 states, passes 8,000-tail tests repeatedly but fails the 40,000-tail ones.
- So far there is no sign that a small token-level DFA exists. The counterexamples keep coming from rare large
  numbers and unusual gaps.
- Final state at 10:50 UTC, 23 Nov: both runs stopped without a candidate. Reading from the end: 5 states,
  13,461 implications, still 12 counterexamples in its last round. Reading from the front: 4 states, 11,606
  implications; its last solve did not finish before the time limit.

## Letter form: the bulk round trip is an exact prefix XOR (23 Nov 2026)

Scratch: sweep.py, sweep2.py, trans2.py, slip.py, aclose.py, wclose.py.
- At the far right turn the tape is `11 w E`: w a word over letters s = 0111 and c = 1111, E a short end piece
  (and sometimes slips [11], [011], [111], [1] inside w).
- Leftward sweep: a run of a ones followed by 0 (a = 4k+3, i.e. the letters s c^k) becomes the group of size
  (a-1)/2 = 2k+1, in place. So groups correspond to the s letters.
- Rightward sweep: a deterministic 2-state transducer on groups. The state at each group start alternates A, E:
  A on group 2k+1 writes c^k s, E on group 2k+1 writes s^k c (checked on ~10,000 groups, no exception; even groups
  only occur at slips).
- Together, with z_j = 1 if letter j is s: **z'_j = 1 + z_0 + z_1 + ... + z_j (mod 2)** for every j, i.e. the new
  s-indicator is the complemented prefix XOR of the old one. Checked on 1,000 random words of 10 to 120 letters:
  exact on every letter except the last 2 to 14 (the end layer), and a rare slip at the left end.
- So the bulk is a bijective linear map on words; the end layer sees the bulk only through the running parity
  (the free parity bit of split(U, y)).
- A phase slip in the bulk acts locally (it stays near its letter position, usually as [11]); the rightward sweep
  often turns at a slip (B-turns with a group-form rest to the right).
- Closure test with the bulk free and the last L tokens exact (wclose.py; L = 8, 8 random fills per pattern):
  328 patterns, no halt, but 28 escapes where a slip leaves the window into the bulk.
- Bulk-free closure, refined (wclose4.py): the bulk before the first slip is at least 40 letters, words between
  slips are free (1 to 40 letters), slips are kept by type only, the last LW tokens before the head and the cells
  from the head on are exact, both carries are covered by the random fills. Results (no halt in any):
  LW = 4: closed at 542 patterns (40 fills each); LW = 6: closed at 1,112; LW = 8: closed at 1,909.
  LW = 3 reaches halting patterns (w|ss[11] with rest 010011). The halts seen earlier with LW = 4 to 6 came from
  fills where the bulk was only 1 to 30 letters, i.e. tapes short enough for the left end to meet the end layer.
- Coverage: of the 378 LW = 4 patterns seen in 200,000 free-parity BFS tails, 229 are not in the closed set, but
  those BFS configurations have an artificial slip where the 16 prefix pairs meet the tail. The real run is the
  test that matters (realkeys.py, running).
- A light-sampling closure is not evidence on its own: an earlier LW = 6 closure at 747 patterns (10 fills each)
  missed 530 of 686 reachable patterns.
- Real-run check (realkeys.py, first 4,000 round trips after step 200,000, LW = 4): 68 patterns. 8 of them
  (21 of 4,000 turns) are missing from the 926-pattern closure with 200 fills per pattern, e.g.
  w[011]|scs[1101111] C and w|sccs B 0001000101. So the sampled closures are not complete. Either sampling misses
  rare successors, or those early turns have a bulk shorter than the 40 letters the fills assume. A sampled
  closure is evidence, not a proof.
- Also tried: a FAR-style check (left DFA given, right NFA built as a least fixpoint, far.py) with cell windows
  up to 12 and with letter-phase plus slip-history DFAs (window 8, history 3). All fail at F reading 1.

Next step for a proof: make the bulk symbolic instead of sampled. Prove the 2-state group transducer (A/E) and
the run-to-group leftward law as macro lemmas, then compute each pattern's successors exactly by treating the free
words through those lemmas, both carries, instead of by random fills. That turns the pattern closure into a
finite, exhaustive check.

Correction (24 Nov 2026): the prefix-XOR bulk law above is not new. It is already decoded and proved in Lean in this
holdout's README section "The round trip as an XOR rule" (lean/Sweep.lean, lean/Bulk.lean). The new parts of this
round are only the sampled pattern closures and the FAR attempts, neither of which is a proof. Thread parked here.
