# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE--- after about 10^128 events (lead 44 thread, 2026-11-22)

- The head turns back at a cell 17 cells right of the last full-event cell. Visit = head there, state C, on a 0.
- Left of it: `0^inf 1 0 [L2] 1010 [L1] 1010 [L0] 101010101010101`. Base-3 words (100/110/010), parted by 1010
  (each word one cell off from the next). L0 has 10 digits, L1 has 4, and L2 is the rest of the old N.
- Right of it: `0 b 1 W1 c U1 ad W2 c U2 ad ...` with W1 empty.
- Law over each pair of visits (from b = 0): L0 + 16 and each left wrap sends 2; (b, U1) + 2, W2 + 6, and each right
  wrap sends 3.
- Checks: 226,899 consecutive pairs and 0 mismatches. A jump simulator gets about 10^127 more visits with 3,178
  self-checks and 0 mismatches. Then a carry leaves the right chain and the turning cell moves 31 more cells.
  There the first word is (b, W1), with W1 + 2 and U1 + 3 per pair, and the left side has more words. Not decoded.
- Script: holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/latestage.py
