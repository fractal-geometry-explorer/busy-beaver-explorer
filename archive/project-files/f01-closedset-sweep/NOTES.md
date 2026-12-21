# F01 closed-set sweep (16 Nov 2026)

Engine: holdouts/1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD/py/closure/{paccel,pclosure}.py, copied here unchanged
except a faulthandler hook. Settings: BBNODE='.*' (every event is a node), BBMOD=1, BIG=20.

Pass 1 (run1.sh, configs.txt): all 56 F01 machines at the side and event state of f01-screen/screen.md,
103 runs, 240 s search budget each. summary1.txt.
Pass 2 (run2.sh, configs2.txt/configs3.txt): the 43 machines that did not blow up in pass 1, all 6 event states
at both ends, 516 configurations, 90 s each, BBMOVES=150000. summary2.txt (about 490 finished).

Result: no configuration closed. Breakdown of pass 2: ~284 stalled inside one round (the head works between
two inner blocks for >150k moves without reaching the event state at the tape end, so no cycle rule is found);
~105 kept producing new shapes until the budget ran out (pass 1: ~40 runs passed 6,000 shapes, typically
small counts below BIG written out in full, i.e. lists of blocks); ~18 engine errors (KeyError/IndexError,
not investigated). The only halting pieces are on 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA, whose
halting values are already known (Collatz-like map on its page).

Conclusion: confirms the 13 Nov thread: the cell-level class search with free counts does not close on the
rest of F01. A new idea is needed: (a) cycle rules found inside a round (not only at tape-end events), which
would unstick the stalled runs, or (b) abstraction of block lists (count < BIG also free), for the list machines.
