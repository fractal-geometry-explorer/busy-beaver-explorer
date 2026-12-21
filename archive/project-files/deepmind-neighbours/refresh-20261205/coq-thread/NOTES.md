# Coq thread for 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA: epoch map past 52 digits (5 Dec 2026)

## Why the old jump simulator stalled after 52 digits
epochs/acc.py only jumps counters whose top is TDig D2 or TLone (busycoq's `dtop`). After the 52-digit epoch the
replayed crossing counter has top TDig D1 (top block `1^3 0 1^3`), so acc.py stepped it one increment at a time
(it looked like a slow bouncer crossing a 4*10^31-cell gap).

## Fix
acc5.py / acc6.py (this folder): also jump counters with top TDig D1 (same count_maxQ formula; busycoq's lemma is
stated for dtop only, so this is a conjecture for D1, checked by plain simulation: jc5.py replays the first 12 jumps,
including the first D1 jump at n=7 (688,616 steps), all match).
acc6.py prints `MAX` lines whenever a counter of >= 7 digits reaches its maximum D2^(n-1) D1.

## Main epochs (counter at max, top D1 or D2)
| n | top | wall |
|---|---|---|
| 7 | D1 then D2 | 7,328 / 40,097 |
| 22 | D2 | 18,396,801,867,716 |
| 52 | D2 | ~9.68e29 |
| 115 | D1 then D2 | ~1.79e69 / ~5.24e69 |

So n -> 2n+8 holds for 7->22->52 but the next epoch is 115 = 2*52+11, not 112.
busycoq's machine (same tool, same run): 7, 16, 34, 70, 142 and full replays of every lower level in between.
Logs: holdacc_d1_600m.txt (first 600M macro steps), a6 log (1.7e9) when finished.

## Later the same day
- Epochs to 1.7e9 macro steps (sim.cpp = epochsim.cpp): 7, 22, 52, 115, 238 (2n+8 except 52 -> 115).
- Restart peaks: 1* 7* 22* 6 13 6 52* 6 14 6 30 6 14 6 115* 6 14 6 29 6 14 6 59 6 14 6 30 6 14 6 238* 6 14 6 31 6 14 6 30 6 14 6 94 ...
- Markers right of the restarts pile up (2^29+676, 2^29+10612, 2^29+169588, ... ratio ~16): a hierarchy of growing depth.
- Coq: HoldCount.v (count_maxQ with D1 tops, closed). Patch: merge-train/incoming/translated-counter-d1-tops.patch.
