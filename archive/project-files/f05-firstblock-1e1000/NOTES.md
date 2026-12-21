# F05 start-A runs to 10^1000 (leads-50-20261206 item 40), 6 December 2026

Jobs: `<machine>-firstblock-1e1000` (longrun, all DONE; ~6.6 core-hours each). Driver: firstblock.py (exact
hybrid.py block-list map, resumable at left-end events, memo bounded to stay ~100 MB). analyze.py -> summary.json.
Events below are 0-indexed (EQUIVALENCES.md counts from 1).

| start A | events | first block from event 3 on | block-2 run-outs with b1 <= 8 after event 15 |
|---|---|---|---|
| ..._0RA--- | 2556 | 6 from event 13 to the end | none |
| ..._0RB--- | 2622 | 9078, 9074 from 386 | none |
| ..._1LB--- | 2502 | 6, 758 from 32 | 31 (b1 6, b2 4, merge) |
| ..._1LC--- | 2871 | 4, 223588 from 983 | 982 (b1 4, b2 8: the twins part, ~1e335) |
| ..._1RA--- | 2972 | 6, 4 from 1385, 73256598 from 2912 | 1384 (b1 6, b2 18), 2911 (b1 4, b2 4) |
| ..._0LE1LF..._1LB--- | 2781 | 310, 306 from 40, 304 from 162 | none |

No halt, every F-event reads 0 in the two proved contexts. Item 2's "first block >= 6" is false for 1LC--- (4 from
event 6) and for 1RA--- after 1e475. Patch: merge-train/incoming/f05-firstblock-1e1000.patch.
