# runjump: runs of words with numbers of any size, and jumps over whole rounds

An exact simulator for machines whose tape stays a short list of repeated words while the numbers grow. It needs only the
transition table: it finds the words itself (up to 16 cells). It proves each jump as it goes, and it jumps over rounds that
contain jumps, up to four levels.

```sh
g++ -O2 -std=c++17 -o runjump tools/runjump/runjump.cpp -lgmpxx -lgmp
./runjump 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB 60     # numbers of about 500 digits after a minute
./runjump MACHINE 60 1 5000                                # print the first 5,000 tapes as runs
tools/runjump/check.sh                                     # comparisons with a plain run, half a minute
```

It prints how many digits the largest number has, not the number of steps. The head has visited every cell of the tape, so
the run is longer than the tape: a run of n ones means more than n steps.

**When it helps.** On `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` it gains about 7 digits a second, where fixed blocks and
[tape memo](../tapememo/README.md) stop near 10^12. On 25 December 2026 it ran 8 seconds on 156 of the 159 machines of
`tools/tapememo/low_gain.txt`. None halted, and no other machine got past the deepest run already on record.

**Checks.** `check.sh`: on two machines 60,000 tapes in a row, and on one of them 1,181 tapes right after jumps, are the
same as in a plain run. In a longer comparison 1,994 tapes after jumps matched, up to 6 billion steps. The 5-state champion halts with its known tape. The program is tested, not proved.

## closure.cpp: a search for a proof, without success so far

`closure.cpp` tries to close a set of tape patterns made of word runs, where long counts are remembered only modulo a small
number. If it closed without a halt, the machine would never halt. On `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` it did not:

| T, T1, K, C (KR, CR if different) | result |
|---|---|
| 4, 17, 6, 2 | no halt met; 25 million window pairs after 190 s and growing, stopped by memory |
| 4, 12, 5, 3 | no halt met; 14 million window pairs after 190 s and growing, stopped by memory |
| 3, 7, 5, 2 (3, 1); 3, 7, 5, 2 (4, 1); 3, 7, 6, 3 (3, 1); 4, 12, 5, 3 (3, 1); 3, 7, 5, 3 (2, 1) | lets in a tape that halts |

The real run uses about 48,000 window pairs in its first 5 million macro steps (T = 3, T1 = 7, K = 5).
