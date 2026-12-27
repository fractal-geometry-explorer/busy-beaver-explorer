"""The left end evolves on its own: births of breaks seen with different data on the right (README, "The left end").

usage: python3 py/left_end.py        (about 1 minute; needs g++)
Runs c/breaks.cpp in mode 4: the real tape for 30,000,000 round trips, and a shortened tape for 5,000,000 with random
words written in at the right.  Prints how far the bits beside the left-end counter agree, and from which birth on the
first r letters repeat, with which period (seen over at least three periods and the last
quarter of all births; an observation, not a proof).
"""
import os
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def births(exe, *args):
    out = subprocess.run([exe, "2002", *args], capture_output=True, text=True).stdout
    return [line.split()[2] for line in out.split("\n") if line.startswith("B ")]


def common(a, b):
    n = 0
    for x, y in zip(a, b):
        if x != y:
            break
        n += 1
    return n


def period(seq, longest=3000):
    """smallest p such that the end of seq has period p, seen over three periods and a quarter of seq; and its start"""
    for p in range(1, longest):
        i = len(seq) - 1
        while i >= p and seq[i] == seq[i - p]:
            i -= 1
        if len(seq) - 1 - i > max(2 * p, len(seq) // 4):
            return p, max(i + 1 - p, 0)
    return None


def main():
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, "breaks")
        subprocess.run(["g++", "-O2", "-o", exe, os.path.join(HERE, "..", "c", "breaks.cpp")], check=True)
        real = births(exe, "30000000", "4")
        runs = [births(exe, "2000000", "4", "4000", *a.split()) for a in ("1 50 50", "2 80 20", "3 30 60")]
        long = births(exe, "5000000", "4", "4000", "1", "50", "50")
    print("real run against the shortened tape:", len(real), "births, first",
          min(common(a, b) for a, b in zip(real, long)), "letters or more agree")
    n = min(map(len, runs))
    print("three different random data:", n, "births, first",
          min(common(runs[0][i], r[i]) for r in runs[1:] for i in range(n)), "letters or more agree")
    print("births on the long run:", len(long))
    for r in (20, 40, 54, 60, 80, 130, 200, 250, 270, 300, 400, 500, 600, 700):
        print("first", r, "letters: (period, from birth) =", period([x[:r] for x in long]))


if __name__ == "__main__":
    main()
