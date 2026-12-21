# G13 hole-wandering solid block triple: stack decode (thread "Decode the hole-wandering block triple", 9 Dec 2026)

Machines: 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA, 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE,
1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB.

## Result (in the repo patch g13-stack-decode)
- Stop point = E on a 0 with a 1 to its right (1RA0RE: not right after 0 0). Tape = L E> 0 blocks (single holes).
- L = stack of `1 0` pairs, with `0` marks (00) and `1` seams (11) between runs. Moves: pop (L ends 0 1^k 0 1),
  split (L ends 0 1^(k+1) 0 1 1), open_sub (L ends 0: sub-round sweep exactly like a round), round end (L empty).
- tools/py/bbtools/stopmacro.py: template macro simulator (symbolic templates cached, each a Lean theorem).
  tools/py/g13/macro.py check/run/lean.
- Templates to 1e10: 51 / 86 / 46. Lean ALL CHECKED. Check vs plain run to 3e8 for all three.
- 1e10 stats: blocks after the first >= 3 always; L 6-factor language 12 words (13 for 1RA0RE: + 001011).
  Outputs in run_*.txt, check_*.txt here.

## Halting
- A (0RA0LA): [1,4,2,1,1,1,3] halts at step 241 via L ending 1111 at a stop point -> blocks [1,6,0,9,3].
  halts2.py: in all 17,710 single-hole tapes <= 20 cells, round starts halting: A 2 ([1,4,2,1,1,1,3],
  [1,1,1,1,2,1,1,1,3]), B none, C many (a 1-block reached by an odd crossing).
- A/B halt needs a zero block on the right; C needs a 1-block after the first.

## Closure attempt (negative)
scratch/absbfs.py: abstract states (mode E/C, L window 10 cells or exact, R = first 2 blocks exact <8 or parity class,
rest 'R' = blocks >= 3). Learns the L 6-factor language adaptively. Started from abstractions of real stop points.
Fails: learns 110100 from a sub-round opening on a first block 3 ('L 1 0 E> 0 111 0 ...'), then 101100, 011001,
110010, 001011 and finally the window 111 (-> halting shapes). Real run: openings on first block < 12 only 12 times
in 1e9 steps (opens.py). An invariant must tie stack contents to block sizes.
Usage (old scratch API): python3 absbfs.py A 10 8 2 none 1e6   (from a dir with sx.py, amacro.py, rnd.py, ev.py)
