# Group G03 (exp/sqrt, Collatz-like): first pass over 48 machines

All 48 machines have hand-written READMEs, status.json, explainer sections and Lean rule files (every
`lean/check.sh` passes, `test_holdouts.py` passes). None is decided yet. Patches: `repo/handback/G03-1` … `G03-6`.
CTL certificates with windows 3–8 closed for none of them.

## Reduced in Lean (kernel) to an explicit map: "halts iff the orbit hits X"
| machine | map | orbit checked |
|---|---|---|
| 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE | N -> 3N+24+6j-20·2^j (doubling stages), halts iff some m=0 | 10^6 rounds |
| 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA | (a,c) piecewise-linear, factor 3, halts if c=a+10,a+12,a-1,a-3 | 10^6 steps |
| 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD | subtract-and-triple on (u,v), halts iff u=v or u=v+1 | 10^6 rounds |
| 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA | Antihydra-like 3n/2 with counter m, halts if m runs out | 10^5 rounds |
| 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE | Euclid-like subtraction with tripling on (i,j) | 10^6 rounds |
| 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE | (p,r) doubling/reset, halts iff r=p+1 | 3·10^6 steps |
| 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE | n -> 3n - 2c_i + i + 3, c_i = 10·2^i-i-7 | 1.25·10^6 steps |
| 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC | Antihydra-like 4/3 map on (m,k), halts iff k hits 0 at m≡2 | 10^6 rounds |
| 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD | three-counter map X/Y/Z, halts iff a Y run starts with c-b=3 | 2,000 rounds |
These are cryptids: halting is a Collatz-type question with no known invariant; heuristically they never halt.

## Partly decoded (round rule found or proved, full map not yet)
Collatz-like epochs/stacks, 3/2 and 4/3 cascades, base-4/base-6/base-7 counters with timers, block-list rewriting.
Each README has a "For later" note saying where the work stopped.

## Next (second pass)
Counter-type machines, where a closed set of symbolic configurations could prove non-halting.

## Second pass (counter-type machines), hand-backs G03-7..10 (apply after G03-1..6)
Still none decided. Main finding: for every counter-type machine tried (base-4 timers x2 + twin pair, base-5, base-7,
binary, separator lattice), counter-shaped tapes with small blocks DO halt (several witnessed in Lean by
native_decide), so no invariant on tape shape alone can prove non-halting: it needs arithmetic on the block
lengths along the actual run. New kernel results: twin equivalence (1RB1LF_0RC1RC_... halts iff 1RB1LE_1RC1LF_...
halts from state B), digit/carry rules and halting preconditions for the base-5/base-7/binary counters,
seqtm bounce rules for the separator machine. New exact accelerators reach 10^40 to 10^2000 steps without halting.
