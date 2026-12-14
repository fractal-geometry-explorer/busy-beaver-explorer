"""Do the round-map orbits of 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA--- and 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA--- meet?

Both machines follow the same round map F (busycoq PR 40, SOC25_Iter.v; the same SOC25Model of busycoq's
Eqv_WordPairs.v, modules TM93 and TM97), from different starts: (8, 145) and (1, 3). If the two orbits ever
reached a common state (L, X), the two machines would halt together, and a short Coq proof in the style of
Eqv_SOC23PairsShort.v (from_seed) would follow. This script looks for such a state.

usage:  gcc -O2 -o fq ../c/fq.c
        ./fq 8 145 N 0 2 > a.txt;  ./fq 1 3 N 0 2 > b.txt
        python3 seedmerge.py a.txt b.txt

A shared state needs the same L (L grows strictly along an orbit, so each orbit has at most one state per L)
and then the same X. The script reports the number of L values the orbits share and how many of those also
agree on the number of 1 bits of X and on its 64 lowest bits (a necessary condition for X to be equal).
"""
import sys


def rows(path):
    for line in open(path):
        p = line.split()
        if len(p) == 4 and p[0].isdigit():
            yield int(p[0]), int(p[1]), int(p[2]), int(p[3])


a = {L: (t, ones, low) for L, t, ones, low in rows(sys.argv[1])}
shared = agree = n = 0
for L, t, ones, low in rows(sys.argv[2]):
    n += 1
    if L in a:
        shared += 1
        if a[L][1:] == (ones, low):
            agree += 1
            print("candidate shared state: L =", L, "rounds", a[L][0], "and", t)
print(f"rounds: {len(a)} and {n}; shared L values: {shared}; also equal in 1-bit count and low 64 bits: {agree}")
