#!/usr/bin/env python3
"""The epoch table of family X (both twins at once): for each epoch e (rounds 4e .. 4e+3), the step of round 4e in
each machine, the tape length, the largest number of visits a cell receives during the previous epoch (log2), and how
many cells at the front of the tape (after the 00110 words) are the same as at the start of the previous epoch.

usage: epochs.py LAST_EPOCH
"""
import sys
from vx import VX, M1, M2

def strip(w):
    m = 0
    while w.startswith('00110'): w = w[5:]; m += 1
    return m, w

def sci(n):
    s = str(n); return s if len(s) < 12 else '%s.%se%d' % (s[0], s[1:3], len(s) - 1)

if __name__ == '__main__':
    E = int(sys.argv[1])
    x, y = VX(M1), VX(M2); x.start(); y.start(); x.prof = {}
    prev = None
    print('epoch round step(%s) step(%s) cells prefix_words max_log2_visits frozen_front' % (M1, M2))
    while x.round_no < 4 * E:
        x.round(); y.round()
        x.prof = {k + 1: v for k, v in x.prof.items()}     # the round put a cell in front: keep cells' own keys
        assert x.word() == y.word(), 'twins differ at round %d' % x.round_no
        if x.round_no % 4: continue
        m, rest = strip(x.word())
        mx = max(v.bit_length() for v in x.prof.values()) - 1 if x.prof else 0
        fr = '-'
        if prev is not None:
            fr = 0
            while fr < min(len(prev), len(rest)) and prev[fr] == rest[fr]: fr += 1
        print(x.round_no // 4, x.round_no, sci(x.steps + 48), sci(y.steps + 52), len(x.t), m, mx, fr, flush=True)
        prev = rest; x.prof = {}
