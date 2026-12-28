#!/usr/bin/env python3
# Writes Chain.lean: the parts put together.  chain.py LAST [SCALE]: with LAST = 16 the halt, otherwise the first LAST parts.
import math, sys
last = int(sys.argv[1]); sc = int(sys.argv[2]) if len(sys.argv) > 2 else 2320
e = lambda k: round(sc * math.sqrt(4 * k))
print("import Returns")
for k in range(1, last + 1): print(f"import P{k}")
print("""
/-! # 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB halts: the parts of the run put together (written by chain.py) -/

namespace H29825
open TM ReturnWalk
""")
print(f"theorem a1 : After seedF (10 ^ {e(1)}) S1 := by simpa only [Nat.zero_add] using (After.zero seedF).part p1")
for k in range(2, min(last, 15) + 1):
    print(f"theorem a{k} : After seedF (10 ^ {e(k)}) S{k} := a{k-1}.upto (by decide) p{k}")
if last == 16: print("\n/-- The machine halts from blank tape. -/\ntheorem halts : HaltsFromBlank := halts_of_last_part a15 p16")
print("\nend H29825")
