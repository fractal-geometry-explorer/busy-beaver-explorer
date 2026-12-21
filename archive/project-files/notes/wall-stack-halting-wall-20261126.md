# 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC: halting walls (26 November 2026)

Item 13 of next-30-20261124.md asked for a closed set of walls. Result: no such set exists in the simple form.

- From `1 K(24) K(7) K(1) A> 0 b^N 1` the machine halts for every odd N >= 252 (Lean, `lean/Halting.lean`,
  `halting_wall`); plain simulation: every odd N from 15 to 139.
- Among 300,819 simulated walls on which the counter-stack model fails (two open odd counters on top, odd signal),
  the step halts exactly in the 129 cases where the two new counts would both be -2. Other failures run on.
- `1 K(18) K(5) A> 0 b^2 1` halts after 3,263 steps (Lean).
- No halting wall is known to be reachable from blank tape. Reaching one needs a count to fail first (the 2-adic
  condition of the README) and then two exact values.
- So the machine is a cryptid with a known halting mechanism. Do not spend more time on closed-set or regular
  invariants for it: any description that forgets the counts contains a halt.

Scratch tools (not in the repository) are in /mnt/project-files/wall-stack-1RB1LF/:
`pstar.py` (pushdown post* with one side exact, the other a run-length summary restricted to observed transitions,
with witness paths), `rlepd.cpp` (the same in C++), `freeN.py` + `ret.c` (search of step starts with every small N),
`rawc.c` (which configurations halt). The post* tools are generic and could be tried on other holdouts.
