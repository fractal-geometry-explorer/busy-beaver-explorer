# Clock-and-word phase maps (brainstorm-20-dec09 item 7, 9 December 2026)

Patch: merge-train/incoming/clockword-phase-map.patch. Everything durable is in the repo (R02-clock-word/README.md,
section "The phase map in Lean, and odds for four machines"). This folder keeps scratch scripts (py/) and raw run
output (runs/): deep_*.txt (cwmodel deep), check_*.txt (cwmodel check vs clock.py), fronts_*.txt (cwfronts),
odds_*.txt (cwodds).

For 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE (also worked on by word199-ext): lean/PhaseMap.lean gives
halts_iff for the orbit of the generic map in tools/lean/TM/ClockPhase.lean; failed-tick stacks are R in binary
(theorem part). At failed ticks the stack bits never matter; from K = 68 on the word front is always the same.
