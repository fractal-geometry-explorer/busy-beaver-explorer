# PR 93 pair: the open machine runs past its partner's halt (4 December 2026)

- The open machine `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` is the same table as the PR 82 open machine
  `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` under A→B, B→C, C→D, D→E, E→A, F→F. Flipped, it is
  `o_tm = 1LB1RD_1LC0RA_0LD1LB_1LE0LF_0RA1RE_---0LA` started in B; the PR 82 open machine is o_tm started in A.
  Likewise, the two halting partners are `src_tm` started in B (PR 82) and in C (PR 93).
- Its tape is the partner's tape with one inserted cell: in source orientation, O's cells left of the split equal H's cells one
  place further right (`shift.c`: 0 mismatches at 30 sample points around H step 10^6). All 18 tape rules of PR 93 check for
  O with CfgR_O = l {E}> 10100 r, CfgL_O = l <{B} 11 r and CfgJ_O = l <{C} 1100 r (o_tm naming; `ins.py`, `ins2.py`). The
  PR 82 thread checked the remaining rules and the raw scans. PR 93's DEF lemmas are proved from these rules alone.
- `OD3.v` (made by `mk.py` from busycoq PR 93's file): definitions only, with raw steps on o_tm and virtual modes VA, VB and VC,
  as in the PR 82 thread's OD2.v. Its first states (fast steps 50, 200 and 400) occur exactly in direct simulation
  (`Q93chk3.v`, `chkeng.py`).
- Side-by-side run (`Q93O3.v` for the open machine, `Q93H3.v` for the partner on PR 93's own engine), log2 of the tape length:

| fast steps (cumulative) | partner | open machine |
|---|---|---|
| 65,536 | 256 | 255 |
| 131,072 | 362 | 362 |
| 262,144 | 488 | 488 |
| 524,288 | 616 | 616 |
| 1,048,576 | 990 | 990 |
| 2,097,152 | 1,300 | 1,276 |
| 4,194,304 | halted (RAW F L, 2^1400 cells, at 2,452,241) | running (ML), 2^1839 ≈ 10^553 cells |

- So the open machine does not halt where its partner does, and it continues at least to 4.19 million fast steps, on a tape
  of about 10^553 cells. It stays open. Caveat: OD3's macro rules are checked by random tests, not proved for o_tm.
