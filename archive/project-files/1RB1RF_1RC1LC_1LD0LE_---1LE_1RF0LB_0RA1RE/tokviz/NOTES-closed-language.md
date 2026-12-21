# 1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE: toward a closed description (30 Nov 2026, thread "Explain 1RB1RF…")

Scripts in this folder (scratch, not yet in the repo): sample.c, weird.py, rb.py/rb3.py (in scratchpad, see below), ctl/pwctl.py, lext16 (lext.c with 15 next tokens), consec.c.

1. Two encodings. At every sampled step to 3·10^7 (3,008 samples), the tape left of the head is 00-free (as proved), and the tape right of the head is a 00-separated token stream: 99.9% of the gaps are exactly 00, the rest are 000 (after 1.1) or 0000 (after 1.1.2.1.1), deep in the tape. A rightward pass turns tokens into the 00-free form, and a leftward pass turns them back.
2. The left end's far shape (first 12 cells from the leftmost 1) takes 14 values at sampled times.
3. Robustness at the hubs (E 3, E 1, E 1.1, B 1.1, E 1.5, E 1.7, E 1.1.5), each with its real lead: no halt in 10^6 steps for
   - random streams of 8 tokens drawn uniformly from the 31 (token, gap) pairs seen deep in the tape, gaps 000 and 0000 included (8,000 runs);
   - any single odd token (7, 3, 5, 5.3, 7.7, 2, 2.1, 4, 3.7, 1, 1.3, 1.4, 1.6, 2.4, 6) right after the hub (120 runs);
   - random bit strings after "00", except at the hub E 1: there 1.5 to 4.6% halt, all with a run of 4 or more 1s or a 000 right after "1 00".
4. Determinism. The next (state, first token) at a left extension is a function of the current one and the next 8 tokens: 0 exceptions in 51,169 extensions to 10^10 steps (13 exceptions with 5 tokens, 891 with 3).
5. But excursions rewrite the first ~100 tokens in nontrivial ways (consec.c diff of consecutive left extensions at 10^8), and excursions range from hundreds of steps to millions (reaching far right). So the stream is not passive.
6. A generic closed-set search with prefix+window automata on both sides (ctl/pwctl.py, mL=kL=6, mR=4, kR=6) blows past 2·10^6 abstract configurations and admits spurious halts (D on 0 with an exact short left part). It agrees with the earlier FAR/CTL failures: plain windows are too loose.

Open: a token-level macro model of the excursions (where they turn, what they rewrite) is the next step; the invariant should be stated at token level (which tokens can sit in the first 8 positions at each hub).

## Token-level excursion model (30 Nov, later)

- Rightward pass (rpass.c, 6,331 excursions to 10^8): it reaches token starts mostly in state B. B crosses a, b, c and stays B. Odd tokens (1.5, 1.1.5, 1.1.7.5, 1.1.7.5.7, …) give A for one token, and A on a/b/c goes back to B. 1.3, 1.1.5.5 and 1.1.2.1.1 give C. C then writes 0 and goes left (C1 → 0LE), sending a wave back. That wave is the usual turn of an excursion, and when it is absorbed early, nested sweeps follow. B and A transitions are fixed by the token. C transitions are not fixed even with 2 tokens of lookahead, because they depend on what is to the left.
- Rewriting (allext.txt, 6,000 consecutive left extensions to 8.6·10^7): an excursion rewrites a prefix of the stream. The reach is usually 1 token (3,835 of 5,999), with a long tail up to the whole tape. Changes are not confined to the two ends. Over 1,444 excursions of reach ≥ 8, there were 8,203 change blocks in the middle, 1,480 near the turn and 1,402 at the left end.
- Particles: the odd tokens are sparse (14 among 607 tokens at 8.6·10^6, 26/2,933 at 2.4·10^8, 136/19,838 at 1.1·10^10). Between short excursions they keep their places, and a particle near the left end cycles 1.1.5.5 → 1.3 → 1.1(3) 1 → 1.1.2.1.1(4) → 1.1.5.7.7. But the background tokens are not inert either. Local token rewrites (one token of context on each side) give 3,874 distinct reactions in 12,620. New token types still appear (1.1.7.7.7.5.7 first at 7·10^9). So no small reaction catalogue is in sight.
