#!/usr/bin/env python3
"""The table that c/jumpsim3.cpp runs makes the same run as the machine: compares head position and whole tape at the first N
arrivals in state D (called C there).  usage: same_run.py [N]"""
import itertools, sys
def table(text):
    T = {}
    for q, row in enumerate(text.split('_')):
        for b in (0, 1):
            x = row[3*b:3*b+3]; T[q, b] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)
    return T
def arrivals(text, start, state):
    T = table(text); ones = set(); h = 0; q = start
    while True:
        if q == state: yield h, frozenset(ones)
        w, d, n = T[q, int(h in ones)]
        (ones.add if w else ones.discard)(h); h += d; q = n
N = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
a = arrivals('1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC', 0, 3)
b = arrivals('1RB0LA_1RC---_0LD1RD_1RG0RE_0RF1RC_1LF0LA_1RE1RH_---0LF_1RE---', 8, 2)
print(sum(x == y for x, y in itertools.islice(zip(a, b), N)), 'of', N, 'arrivals equal')
