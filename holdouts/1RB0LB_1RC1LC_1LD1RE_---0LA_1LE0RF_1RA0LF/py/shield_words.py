#!/usr/bin/env python3
"""Write the turns and the blocks listed in lean/Shield.lean of a machine as DIR/turns.txt and DIR/blocks.txt for c/shield_count.cpp.

    python3 shield_words.py MACHINE DIR
"""
import re
import sys
from pathlib import Path

machine, out = sys.argv[1], Path(sys.argv[2])
text = (Path(__file__).resolve().parents[2] / machine / "lean" / "Shield.lean").read_text()


def words(name):
    return re.search(rf"def {name} :[^\n]*?\"([^\"]*)\"", text).group(1).split(" ")


fillers, stretches, nears, blocks = (words(n) for n in ("fillers", "stretches", "nears", "blocks"))
behind, numbers = ([int(x) for x in words(n)] for n in ("behind", "turnNumbers"))
with open(out / "turns.txt", "w") as f:
    for i in range(0, len(numbers), 4):
        a, b, c, d = numbers[i:i + 4]
        print("ABCDEF"[a] + str(b), nears[d] or "-", fillers[c] + stretches[behind[c]], file=f)
(out / "blocks.txt").write_text("\n".join(blocks) + "\n")
print(len(numbers) // 4, "turns")
