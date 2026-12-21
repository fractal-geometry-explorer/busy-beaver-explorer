# Brainstorm item 11 (14 Dec 2026): margin potential for the F05-core receding pair

Machines: `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---`, `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---`.
Patch queued: merge-train/incoming/f05-front-item11.patch (script py/front.py in the 0LB folder, data/front.json in both).

- The "receding" smallest drift (1,221,612 / 10,405,806) is the block-1 drift, frozen since event 55 / 85.
- Shallow-prefix accelerator (jump clean rounds in closed form, exact map otherwise, drop the tail, trust -3 per change):
  validated vs the exact map to event 2,500; truncation depths 30/60/100/150 agree.
- Front followed to left-end event 10^49.6 (0LB) and 10^55.9 (1LB), 49 changes each, 23/28 block-1 deaths, no halt.
  |min drift| / event count stays between 10^1.6 and 10^7.6. Smallest new drift after event 1e4: 5,245,838 / 221,595,690.
- No monotone potential: min drift falls at some merges; merge sums cancel to 6e-6 / 2.6e-3 relative.
- Scratch scripts here: dump.py, align2.py, lib.py, jump.py, jtest.py, drive.py, newdrifts.py.
- Possible follow-up: the same accelerator applies to all 37 list machines of F05 (front.py takes any family machine).
