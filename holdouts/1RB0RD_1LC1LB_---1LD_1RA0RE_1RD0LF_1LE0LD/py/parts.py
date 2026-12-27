"""Writes the places found by c/parts.cpp as Lean files.   usage: parts.py DIR   (from the machine's folder; writes lean/Place<i>.lean)"""
import glob
import re
import sys

K = 16


def pack(blocks):
    return sum(int(w, 16) << (K * i) for i, w in enumerate(blocks))


def main():
    for name in glob.glob(sys.argv[1] + "/*.txt"):
        i = int(re.search(r"(\d+)\.txt$", name).group(1))
        head, blocks = open(name).read().split("\n", 1)
        visits, steps, code, a, b = map(int, head.split())
        blocks = blocks.split()
        with open(f"lean/Place{i}.lean", "w") as f:
            f.write(f"""import Long

/-! A place on the run from blank tape: `visits{i}` table visits after the one before.  Found by `c/parts.cpp`, written by `py/parts.py`,
checked by `Part{i}.lean`. -/

namespace H180739

open TM

def visits{i} : Nat := {visits}

def place{i} : BlockTable.X :=
  ⟨BlockTable.unpack {K} {a} {pack(blocks[:a]):#x},
   BlockTable.unpack {K} {b} {pack(blocks[a:]):#x}, {code}, {steps}⟩

end H180739
""")


main()
