"""Carry rates between the base-3 words of a visit profile.

Reads the output of holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/py/visits.py (one line per word: start, a:b,
crossings, ratio). Words 1^2 0^b are the base-3 digits; every maximal run of other words between two of them is a
section. Prints, for each section, its words and the ratio of crossings (first base-3 word after it) / (last one
before it). In 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB and 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB--- these ratios are
3 (no section: a plain base-3 digit) or 3/2^k, so carries cross a section at a non-integer rate.

usage: python3 sections.py VISITS.txt [MIN_CROSSINGS]
"""
import sys
from fractions import Fraction


def main(path, least=50):
    rows = [l.split() for l in open(path) if l.strip() and l.split()[0].isdigit()]
    prev, sec = None, []
    for pos, word, c in ((int(r[0]), r[1], int(r[2])) for r in rows):
        if word.startswith("2:"):
            if prev is not None and prev[1] >= least:
                ratio = Fraction(c, prev[1]).limit_denominator(100)
                print(f"{prev[0]:>5} {' '.join(sec) or '-':<40} {c:>9}/{prev[1]:<9} ~ {ratio}")
            prev, sec = (pos, c), []
        else:
            sec.append(word)


if __name__ == "__main__":
    main(sys.argv[1], *(int(x) for x in sys.argv[2:3]))
