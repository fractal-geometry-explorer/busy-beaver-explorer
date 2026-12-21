# F05 / R01 assessment (21 November 2026)

Scripts here run from `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py` (they import f05_run, frames, hybrid).

1. Same-run step: already done on 18 Nov (twins + start twins: 31 machines in 14 classes, 40 machines = 23 questions).
   `cmpall.py` on the block lists of 37 machines to 1e30 steps (`sig1.py`; the three hybrid2 machines timed out)
   found no pair beyond those classes. Start-E runs share only their first five left-end events.
2. Halting location: F is entered only from D1 and D only from C0 (frame A), so a halt is `1 1 C>0`; every F-event
   seen is `1 0 0 0 D>1 1`, F reading the last 0 of a spread block in its first phase.
3. Top level: block i loses 18*5^(i-2) per left-end event, so drift b(i+1)-5b(i) is fixed between merges; a halt needs
   a drift within a few hundred of 0 when block i runs out. Drifts made at merges (`drifts.py`, lead to 1e100):
   599 drifts, all even, every residue mod 9 and 25, 122/125 mod 125; min relative margin |d|/b(i) = 0.015 (`rho.py`).
   No congruence or ratio invariant. Every drift after event 30 is above 8.3e6. Conclusion: Collatz-type; odds low.
