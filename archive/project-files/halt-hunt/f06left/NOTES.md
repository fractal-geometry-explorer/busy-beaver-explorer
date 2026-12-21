# f06left: long accelerated runs, 16 November 2026 (all trusted, bounded; no halt found)

Method, used on all three: the generic window engine `Spec` of
holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/digits.py and its macro layer macro4.py, applied to the
MIRRORED machine. With the mirror, each counter's sample point (left end in the original) becomes the right end
that the engine expects. Every round is a symbolic run (symtm) on a window: the carry chain plus the stop digit,
the whole tape at overflows. Unknown single blocks become new wall names (AutoSpec). New files in each holdout:
py/digits.py (model plus `check`), py/accel.py (macros, `test`, `run`), and c/sampb.c or c/sampg.c (direct samplers).

- 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE, start A: no halt to 5.71e90 steps (2.28e45 rounds, 79 digits).
  Start B (the twin 1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD): no halt to 3.10e89. Checks: 19,219 / 19,307
  rounds against the direct run to 4e8, with 0 mismatches. States: *_A_state_5.71e90.pkl, *_B_state_3.10e89.pkl.
  The right-end phase and the post-overflow zero-run rounds are ordinary window shapes; no special handling was needed.
  It slows past about 1e88, where deep macros are no longer reused.
- 1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD: no halt to 1.58e90 steps. The run passed the END absorption near
  1e18, and the new block before END is 426 -> 205. Check: 22,676 rounds to 3e8. State: *_state_1.58e90.pkl.
- 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD: no halt to 2.16e37 steps (4.02e18 bounces, no extrapolation). Check:
  29,691 bounces against gapdump to 1e9. It is slow, because macro keys rarely recur (1.7e6 macros derived).
  State: *_state_2.16e37.pkl.
