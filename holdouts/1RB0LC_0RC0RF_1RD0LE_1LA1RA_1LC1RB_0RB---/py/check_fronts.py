"""Compare c/fronts.cpp with runs cell by cell (c/cells.cpp) around a gate that vanishes.

usage: python3 check_fronts.py CASES [SEED]          (needs g++; 40 cases take about a minute)

Every case is a random front with seven random gates, the second of 1 to 4 words, in which a gate vanishes within 4 rounds.
After each of these rounds, and one more, the front and all gates but the last have to agree with the cells.
"""
import pathlib
import random
import re
import subprocess
import sys
import tempfile

from short_gate import tape

C = pathlib.Path(__file__).resolve().parent.parent / "c"


def main():
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    with tempfile.TemporaryDirectory() as folder:
        for name in ("fronts", "cells"):
            subprocess.run(["g++", "-O3", "-o", f"{folder}/{name}", str(C / f"{name}.cpp")], check=True)

        def run(name, rounds, case):
            return subprocess.run([f"{folder}/{name}", str(rounds)] + case, capture_output=True, text=True).stdout.splitlines()
        left, before, after = int(sys.argv[1]), 0, 0
        while left:
            words = [random.randint(12, 40), random.randint(1, 4)] + [random.randint(20, 60) for _ in range(5)]
            case = [str(random.randint(18, 34))] + [str(x) for n in words for x in (n, random.randint(0, 1), 0)]
            outs = [run("fronts", r, case) for r in range(1, 5)]
            hit = [any(line.startswith("vanish") for line in out) and out[-1].startswith("end") for out in outs]
            if not any(hit):
                continue
            left -= 1
            cells = run("cells", min(4, hit.index(True) + 2), case)
            for out, seen, vanished in zip(outs, cells, hit):
                if not out[-1].startswith("end"):
                    break
                front = re.search(r"front (\d+)", out[-1])[1]
                gates = [tuple(map(int, g)) for g in re.findall(r"\((\d+),(\d),(\d)\)", out[-1])]
                K, W = seen.split()
                assert K == front and W.startswith(tape(gates[:-1])), (case, out, seen)
                before, after = before + (not vanished), after + vanished
    print(f"all agree: {before} rounds before a gate vanishes, {after} with it or behind it")


if __name__ == "__main__":
    main()
