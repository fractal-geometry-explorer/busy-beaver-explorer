# 1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE: findings (Nov 26)

Working notes, written while trying to prove the machine never halts. The programs here are hand-written and their checks are trusted computation (C/C++/Python), not proofs in Lean. `cstar12.txt` is the 239-carry set C*; `creal8.txt` is the 31 carries seen at the 8-token boundary of the real run.

## Proved (informal, short induction)
**Lemma I1.** Strip leading blanks from the tape left of the head. That word never contains "00".
- Right moves append the written symbol. The only "write 0, move right" is F0 -> 0RA, and F is
  only entered by A1 -> 1RF or E0 -> 1RF, which both write 1. So a 0 is only appended after a 1.
- Left moves only shorten the word.

**Consequence.** Halting (D reads 0) needs C0 -> 1LD with a 0 to the left, which by I1 can only
happen at the far left end. Equivalently the machine halts iff E ever reads a 1 whose left
neighbour is the leftmost 1 of the tape (pattern 0^inf 1 [E on 1]).

## Not a recursive-sweep machine
The screen in ../../recent-proofs/recursive-sweeps-nov23-25.md matched the wall `6 4 7`,
but the tape is not in segment form. le2.c prints the tape (run-length, '.'=0, '|'=00, '#'=000,
'?'=0000+) every time E stands on the leftmost 1. Irregular tokens (1.1#1, 1.1.2.1.1?1, 5.5.5.5.7)
keep appearing, so the PR 115 segment/BigF route does not transfer.

## Automated searches that failed
- FAR/CTL (earlier): dfa_unsat up to 11 states, nfa_unsat 6.
- Pushdown (post*) abstraction, DFA on the left side: de Bruijn windows k<=12, k-testable
  observed factors, trie of left-end words + body; all reach halting.
- Mirror (exact left stack, k-testable DFA on the right part), factor-closure growth from the
  real configuration at step 3,000,000: k=12 and k=16 both reach a halt and keep growing
  (k=16: 14k -> 57k states over 40 rounds without closing).

## Empirical
No halt in 1e9 steps. Random re-randomisation of the left part with no-"00" words never
halts unless the far-left word starts "110".

## Update (Nov 26, later): structure of the run

- **Lean.** The no-00 lemma is proved in Lean (`lean/LeftEnd.lean`, PR #597 in busy-beaver-explorer).
- **Leftward sweeps over runs of 1s.** A straight leftward sweep passes a run of 1s only if the run's length is a multiple of 3. It enters each run in E after D, and it must meet each separating 0 in state C. B or E on a 0 turns right.
- **Macro picture.** The head zigzags right and then left. Macro turning points cluster at slowly drifting walls (positions about 0, 49, 240, 430, 500, 670, 1250, 1550 at step 2e6). Seen at a left turn, the tape is a chaotic zone at the left followed by periodic zones. Split at "00", the tokens are a=1.1, b=1.1.7, c=1.1.7.7 and d=1.1.5 (e.g. at step 1.5e8: ... (aab)^19 ... (a^6 b)^28 ... (baaa)^96 (abb)^48 (aaaac)^211, then the wall).
- **New token kinds keep appearing.** By step 4e8 the tape holds (ac)^16, (aac)^8 and a run 1.1.7^24.5, so the token set keeps growing.
- **Halting.** A halt needs D to read the blank left of "1 1" at the far left: E reaches the second cell while the first is 1.
- **Locality at the left end.** What the left end looks like after a left-end visit is determined by the state, the 30 cells to the left and 40 cells to the right when the head comes within 30 cells. Checked on about 1600 cases with no conflicts.
- **The leftward pass as a transducer.** Over tokens (1^a 0) it is nearly a sequential transducer with carry (state, about 12 output cells). The exception is a C carry, which turns back right through its own output (nested sweeps), so the carry is not finite with a fixed window.
- **More regular abstractions that failed** (exact left part, abstract right part):
  - run-window DFAs (last k runs, k = 4 and 6, run lengths capped at 12) reach a halt after 4 and 12 growth rounds;
  - the token-star language (tokens split at 00+) reaches a halt after 3 rounds, and the separators grow without bound.

## Update (Nov 26, evening): the leftward pass forgets; the left end is still coupled to what comes in

The key scripts are in this folder.

- **Leftward pass as a transducer.** Carry = (TM state, the 12 cells right of the head) at the first arrival at the start of each run of 1s (right after a 0), stepping over one token 1^a 0. The step is `f` in fL.py.
- **Forgetting lemma (exhaustive).** Start from any state in {B,C,D,E} and any 12 cells. After whole tokens covering 10 or more cells, with the head never leaving the 12-cell window, the carry is one of 239 (C*, cstar12.txt). C* is closed under f for every a up to 39. Checked for every token sequence up to 40 cells.
- **Arrival lemma (exhaustive, arrset.cpp).** Let b be the cell after a 0 that ends a run (cell b-1 = 0). Suppose the head was last at b+12 and then reaches b for the first time. Then (state, cells b..b+11) is in A_12, and A_12 equals C* (239). The check enumerates every no-00 word on [b, b+12) and every left move out of b+12, using I1 to drop C reading 0 next to a 0. The result does not depend on the history.
- **Real run.** In 1e9 steps the first 8 tokens at the moments the head leaves (goes 12 cells past their end) take only 43 values, saturated early. The first 12 tokens take 231 values, still slowly growing. At the 8-token boundary only 31 different carries arrive.
- **Region closure (region2.cpp; regionp.cpp with a carry file).** Take the region of the first m tokens and let any of the 239 carries arrive at any time:
  - m = 4 and m = 8 reach halts;
  - m = 12 has no halt in 2.1M regions but does not close, and its 8-token prefixes grow past 570.
  - Even with only the 31 real carries arriving in any order, m = 8 halts.
  - So the left end is coupled to the tokens right of it; arrivals cannot be treated as free input at a fixed token boundary.

## Update 3 (26 Nov 2026): the left end cannot be decoupled

- Region closure at m=8 using only the 31 arrival carries actually seen in the real run (creal8.txt) still fails: 200000 regions with no closure and 114046 spurious halts. So the problem is not that C* is too loose.
- In the real run, the 43 left regions meet only 312 of the 43x31 possible (region, carry) pairs.
- The arrival carry is not a function of (previous region, previous carry, current region): 117 of 312 such keys see more than one carry.
- Conclusion: what arrives at the left end depends on the counter-like zones further right ((aaaac)^209, (baaa)^96, (abb)^42, ...). Any proof has to model those zones as counters (exponent-level configurations), not the left end as a finite-state system.

## Update 4 (26 Nov 2026): the blocks further right are not a fixed set of counters

Whole tape at the first left-end visit after 1e8 * 1.25^i steps (i = 0..11), split at 00 into tokens and compressed into runs of a repeated word (6 or more copies), "~n" meaning n tokens that are not in a run:

- One block grows like a counter: (aaaac)^n at the right, n = 157, 197, 214, 237, 255, 271, 284, 404, 458, 504, 537, 563 (seen in its rotations caaaa, aacaa).
- The other blocks are not a fixed list. Between the 12 snapshots their words change (ab, aba, baa, aab, aaab, bba, abb, bab, aaaabaa, baaaaaa, aabaaaa, abaa), they appear and vanish, and 100 to 200 irregular tokens sit at the left end each time.
- The fixed-shape accelerators find almost nothing: tools/py/bbtools/rleaccel_rec.py with blocks of 2 proves 6 rules and reaches only 10^7.5 steps in 60 s.
- So an exponent-level model would need an open-ended family of zone patterns, and the halting question sits in the irregular left part those zones feed. I have no route to a proof from here.

## Update 5 (30 Nov 2026): the left end is fragile, the rest of the tape is not

Scripts in [`../tokens/`](../tokens/README.md) (`leftend.c`, `runcfg.c`, `perturb.py`); trusted C, not proofs.

- **No halt in 1.09·10^10 steps** (`leftsnap.c`, run to the last checkpoint 10,857,839,467).
- **The left end takes few shapes.** In 10^10 steps there are 51,169 left extensions. Right after each one, the first 16 cells from the leftmost 1 (L1) take only 67 values, and the first 6 cells take 9. In about half of them cell L1+1 holds a 1.
- **The halting route is never even started.** A halt needs C or D to step left onto L1+2 reading 1 while L1+1 holds 1 (then E reads 1 at L1+1). Over 10^10 steps, C reaches L1+2 6,053 times, always reading 0. D reaches it 5,426 times, always reading 1, and every time L1+1 is 0, so E arrives there on a 0. Since L1+1 is 1 about half the time at other moments, this is a correlation built into the dynamics, not luck.
- **Perturbation test** (`perturb.py`: rebuild a real checkpoint tape with some tokens rearranged and run it from the same head and state):

  | checkpoint | what is rearranged | halted |
  |---|---|---|
  | 6,872,067 and 932,034,153 | first 10 tokens shuffled | 22/50 and 22/50, mostly within a few sweeps |
  | same | first 50 tokens shuffled | 31/50, 30/50 |
  | same | first 50 tokens redrawn at random from the first 200 | 32/50, 26/50 |
  | same | 100 tokens shuffled, starting at token 10, 20, 50, 100, 150 or 300 | 0 of 420 runs in 10^8 steps |
  | 6,872,067 | 100 tokens from token 300 shuffled | 0/24 in 10^9 steps |

  The danger lies entirely in the first ten or so tokens. Any rearrangement of the same tokens further right was absorbed without a halt in every run. So what the rest of the tape sends to the left end looks benign for any order of the usual tokens. A proof might come from an invariant that describes the first few tokens exactly and the rest only as "tokens from the usual set, separated by 00". The token-star abstraction above failed because the separators grew, so this would need a tighter right-hand language, for example one that excludes `000` within the left part of the tape.

## Update 6 (30 Nov 2026): only the first token matters, and the left end is a small machine

Scripts in [`../tokens/`](../tokens/README.md) (`randright.py`, `firsttok.c`, `lext.c`, `enum.py`); trusted C, not proofs.

- **Keep one token, randomize the rest.** At the checkpoints 6,872,067 and 932,034,153, keep the real first K tokens and replace everything right of them by random tokens. These are either drawn from that tape's own tokens, or uniform over {a, b, c} or {a, b}. With K = 1, 2, 3 or 10, none of 480 runs halted in 10^8 steps. With K = 0, 48 of 80 halted, and 8 of 40 halted with uniform {a, b, c}. So the first token alone carries the danger.
- **The left end as a machine** (`firsttok.c`, full table in `../tokens/firsttok_1e10.txt`). At each of the 51,169 left extensions in 10^10 steps, (state, first token) takes 153 values. They follow a few rule families, where X is the rest of the first token, copied unchanged: `B 1.1.X → E 2.1.1.X → E 1`; `E 3.X → E 1.1.X`; `B 7.X → E 9.X → E 1.7.X`; `B 5.X → E 7.X → E 1.5.X`; `E 1` followed by a token 1.1.Y gives `E 3.Y`. Most steps are local (3 or 5 steps). The branching happens at a few hubs (`E 1`, `E 1.1`, `E 1.5`, `E 1.1.5`, `E 1.7.5`, …), where the head makes an excursion of hundreds to thousands of cells. The result there is set by the next few tokens in all but 205 of 23,835 cases (next 3 tokens, up to 2·10^9 steps). The distance from the head to the leftmost 1 is fixed per value (1 for `E 3`, `E 7`, `E 9`, `E 2.1.1.X`; 2 for `E 1.X`, `B 5`, `B 7`; 3 for `B 1.1.X`).
- **Adversarial inputs.** Each hub is followed by every word of 6 tokens over {a, b, c, d, e} (15,625 words), then a fixed random tail of 400 tokens over {a, b, c}. The hubs tested were `E 3`, `E 1`, `E 1.1`, `E 1.5` and `E 1.7`, each with its real lead. None of the 78,125 runs halted in 10^6 steps. The same holds for every word of 5 tokens over {a, …, g} (16,807 words) after `E 1`, `E 1.1`, `E 3` and `B 1.1`: 0 halts in 67,228 runs. With the wrong lead, `E 1.1` and `E 1.5` halt almost always. The safety comes from the exact shape of the leftmost cells, not from the input.
- **Route to a proof.** Take as invariant: one of the finitely many left-end shapes, followed by any 00-separated stream of tokens from a set that is closed under the sweeps. Then show that every excursion from a hub returns to a shape in the set. What is still missing is a token language closed under the sweeps: the earlier token-star attempt failed because separators of 3 or more 0s appear.

## Update 7 (30 Nov 2026): looking for a closed description

Scripts in [`../tokens/`](../tokens/README.md) (`sample.c`, `weird.py`, `rb3.py`, `lext16.c`, `consec.c`, `ctl/`); trusted computation, not proofs.

- **Two encodings.** In 3,008 samples up to 3·10^7 steps, the tape left of the head is 00-free (as proved), and the tape right of the head is a stream of tokens separated by 00. Of the gaps, 99.9% are exactly 00; the rest are 000 after `1.1` or 0000 after `1.1.2.1.1`, deep in the tape. A rightward pass turns tokens into the 00-free form, and a leftward pass turns them back.
- **The hubs are robust.** These hubs were tested with their real lead: E 3, E 1, E 1.1, B 1.1, E 1.5, E 1.7 and E 1.1.5. None halted in 10^6 steps in any of these cases:
  - 8,000 random streams of 8 (token, gap) pairs, drawn from the 31 pairs seen deep in the tape (gaps of 000 and 0000 included);
  - any one odd token (7, 3, 5, 5.3, 7.7, 2, 2.1, 4, 3.7, 1, 1.3, 1.4, 1.6, 2.4, 6) right after the hub;
  - random bit strings with no 000.
  The one exception is E 1 followed by random bits: there, 1.5 to 4.6% of runs halt, always with a run of 4 or more 1s or a 000 right after `1 00`.
- **Lookahead.** At a left extension, the next (state, first token) is a function of the current one and the next 8 tokens. In 51,169 left extensions to 10^10 steps there are 0 exceptions (13 with 5 tokens, 891 with 3). Excursions still rewrite the first ~100 tokens (`consec.c`), and they last from hundreds of steps to millions, so the stream is not a passive input.
- **Regular invariants (SAT, `ctl/satsweep.py` under `longrun`).** A closed tape language that excludes halting, of the kind `TM.CTL` checks, does not exist with:
  - DFAs of 13+13, 14+14, 10+20, 20+10 or 15+15 states (`tools/py/satctl.py`);
  - NFAs of 7+7 states;
  - a fixed left automaton that keeps the first m cells from the leftmost 1 exactly and then a window of the last k cells (`ctl/satfixL.py`), with m, k = 4, 2 (49 states) and a right DFA of up to 20 states, m, k = 6, 3 (209 states) up to 14, or m, k = 8, 3 (547 states) up to 10.
  16+16 DFAs, 8+8 NFAs and 547+12 did not finish in about 90 minutes each. A generic prefix-and-window closure (`ctl/pwctl.py`) passes 2·10^6 abstract configurations and allows spurious halts.
- **Where this leaves a proof.** Small regular invariants are ruled out. A proof probably needs a token-level macro model of the excursions: where they turn and what they rewrite. The invariant would then be stated over tokens, saying which tokens can sit in the first 8 positions at each hub, rather than as small automata over cells.
