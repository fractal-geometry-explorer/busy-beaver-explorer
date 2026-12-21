# Group A notes (countdown hunt, 21 Nov 2026)

Machines: 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD (m1), its twin 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC (m2),
1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB (m3), 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD (m4),
1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA--- (m5), 1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE--- (m6).

## Running log
- 08:30 read brief. Existing bounds: regaccel.json (m1/m2 26353 digits, m3 5138, m4 27641, m5 320 [README: 10^7387 by
  accel2.py], m6 191 [README: 3.74e216 by accel.py+oracle.c]).
- Decoding the region-memo accelerator's top-level tape (head at the right end, blank to the right): the word appears
  as runs of w=111110 separated by 7-ones (ordinary separators) and 8-ones (end / compound). Per decade of steps the
  block list (first = timer ... last) is logged by `ratrack2.py` (in holdouts/<m>/py/ later).
- m1: the LAST block (the far-end countdown, 1,002 at 1e19) runs out near 10^78, no halt; the next one (4,934) by
  10^300; the current last block 553,512 at 10^500 loses 16 per decade -> it runs out near 10^35,100: that is the
  next top-level reset ("deciding event").
- Twin m1/m2: product (lockstep) machine 1RB1LE_1RC1RF_1LA---_---0RA_1RD0LB_0LA1RG_---1RE, states AA BB CC CE DD EF FC.
  Its halting transitions are exactly the breaks: C1 (CC reads 1, the two diverge), D0 (CE reads 0: m2 halts),
  G0 (FC reads 0: m1 halts). Running it (same tape as m1) gives a bound for both machines at once.
- 09:50 product run (regaccel K=6 on the product table): D26307 at 2164 s, then apparently stalled: the
  ~1e10 block (3rd in the list, w47M at D26307) ran out near 10^26330 (a middle-block death). The earlier 1-hour
  regaccel run of m1 (26353 digits, lead 155479) stopped at exactly this place. It is not a stall of the machine
  model: after the death the front of the list regrows from small timers (we62 -> we4600 digits in ~10 min) and
  each new far-end arrival only adds ~10^(front size) steps, so the step count stays 1.5547978...e26352 while the
  run goes on.
- During that phase the LAST block 147,852 -> 2,284 -> ran out at ~585 s of the resumed run (step count still
  1.5547978e26352): the top-level reset happened, NO halt; the far end went from `... w9.5e7 7 we9 7 w<last> 8 0`
  to `... w9.5e7 7 we9 8 1`; the ~1e9-1e10 block is now the last block.
- 11:00 product run finished (cap): **no halt and no break in the first 2.2470778089e73459 steps** (73,460 digits;
  exact step count saved). Since the product has no halt, m1 and m2 have the same tape, head and paired states for
  all these steps, and neither halts. Pass: the 3rd-block death (~10^26330), the last-block death (top-level reset,
  far end `... we9 7 w<last> 8 0` -> `... we9 8 1`, at step count 1.5547978e26352), then the front regrew and the
  run accelerated again (13 decades/s). End list (cells of w): timer 4^10-ish, e36729, e4689, e13175, [8] e175,
  405,990,472,314, e102, [8] e147, e86, 90,403,965, [8] 1,275,792,951 (last, far end `8 1`). The last block loses
  ~16 per decade -> next top-level reset near 10^(8*10^7). The e4689 block behind the front is the next middle death
  (time unknown; the previous one, a 1e10 block, took ~24,000 decades).
- 12:07 m3 (---1RB) run stopped at the coordinator's wrap-up. Exact checkpoint: **4.05609256814e9138 steps, no halt**
  (log reached ~5e11138). Last-block resets passed near 10^500 and at 3.8589218e5137 (where the 18 Nov run stopped,
  same step count), no halt. Last block now 1,900,754,236, ~16/decade -> next reset ~10^(1.2e8) (forecast).
- m4: no new long run. A 100 s logged exact run (to 10^1083) shows last-block resets near 10^5, 10^18, 10^173, no
  halt. Forecast: 482,551 block dies ~10^8700, last block ~10^15800 (probably inside the 20 Nov run to 10^27641).
- m5, m6: unchanged. m5: accel2.py profile shows bulk() O(digits) per bulk is the cost (91 of 166 s); regaccel does
  poorly on it (K=3/6, fwd/mirror: <= 205 digits in 40 s). m6: accel.py from the 3.7e216 state makes ~1 event/s
  (to 4.3e217 in 40 s); regaccel K=4/8 fwd/mirror <= 95 digits in 30 s. Not pushed further.
Files: holdouts/{m1,m2,m3,m4}/py/ratrack.py (run/test/twin), README sections dated 21 Nov, one status claim each.
