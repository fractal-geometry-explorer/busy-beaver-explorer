# RoundGood for the F05 start twins (leads-50-20261206 item 2), 6 December 2026

Result: RoundGood is not a local lemma, and it is false for one pair.

- At left-end events the start-A first block b1 is fixed except when block 2 runs out (before block 3).
- Whether a block-2 run-out parts a pair depends on b1 and r = b2 mod 18 at the start of that round (residues.txt,
  resid.py; one tail, three rounds). b1=4: r in {6,8,12,14,18} part; b1=6: {8,12,14} (or {8,14} for 1RA---,
  0LE1LF..1LB---); b1=8: {12} for 1LB---, 1LC---; b1>=10: none seen.
- 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC--- / 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA--- PART at left-end event 983
  (1-indexed; 0-indexed 982 in cmp.py output), start-A step ~2.28e335: [4, 8, 223624, ...] -> [223588, 2351026, ...]
  vs start-C [20, 8, ...] -> [16, 223572, 2350954, ...]. hyb982.py reproduces it with hybrid.Hybrid from
  1LC_event982.json.
- 1RA--- pair: b1 6 -> 4 at event 1386 (~1e474); block 2 runs out in the round from event 2912 (~1e983) with r = 4:
  first blocks become 73256598 / 73256614, lists still agree. Logs fA/gA/hA/fC/gC.log (labels: f* = 0-idx - 1,
  g*/h* = 0-idx - 2, see fwd2.py).
- cmp.py outputs (*.txt named by start-A machine): 0RA, 0RB, 1LB, 1RA, 0LE1LF..1LB agree to 1e600. The 0LD---
  (hybrid2) pair did not finish 1e40 in 50 min.
- Patch: merge-train/incoming/f05-start-twin-parts.patch.

## 7 December: first-block law (b1law.py, b1law.txt, b1law2.txt)
At a block-2 run-out with r = b2 at round start: r=2 +2; r=4,10,16 reset to b3-22/-52/-82; r=6,18 -2; r=8,14 -4;
r=12 -4 or -2 by table. Independent of b1 (even, >=8) and tail. Uniform-residue chance of ever parting: 0.51 from 6,
0.27 from 10, 3e-7 from 100. rgrand.py: 300 random lists, RoundGood (all word places) fails only for b1 <= 6.
pA.log/pC.log: 1LC pair 400 events past the parting, no re-coupling (start-C has an extra counter level).
Patch: merge-train/incoming/f05-first-block-law.patch.
