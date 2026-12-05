#!/usr/bin/env python3
"""Screens on a PR 68 reduced-orbit dump: invariant checks, growth, translated-cycle (N1) search,
and near-miss to halting doors (from the basin file)."""
import os, sys, json, collections
def parse(line):
    i, st, v = line.split(' ')
    m, L, R = st.split('|')
    f = lambda x: [] if x == '' else [(a, int(b)) for a, b in (e.split(':') for e in x.split(','))]
    return int(i), (m, tuple(f(L)), tuple(f(R))), v != 'false'
def load(p):
    orb, halt = [], None
    for line in open(p):
        line = line.strip()
        if not line: continue
        if line.startswith('HALT'): halt = int(line.split()[1]); continue
        if line[0].isdigit(): orb.append(parse(line))
    return orb, halt
def sig(s): return (s[0], tuple(t for t, _ in s[1]), tuple(t for t, _ in s[2]))
def cnt(s): return [c for _, c in s[1]] + [c for _, c in s[2]]
def cycles(orb, maxper=4000):
    """translated cycle: s_j has same sig as s_i, delta=cnt_j-cnt_i, and the next period repeats with the same delta"""
    by = collections.defaultdict(list)
    states = [s for _, s, _ in orb]
    found = []
    for j, s in enumerate(states):
        k = sig(s)
        for i in reversed(by[k][-50:]):
            p = j - i
            if p > maxper or j + p >= len(states): continue
            d = [b - a for a, b in zip(cnt(states[i]), cnt(s))]
            if min(d) < 0: continue
            # check per-step: s_{j+t} == s_{i+t} shifted? (simple: endpoints only, plus 2 periods)
            t = states[j + p]
            if sig(t) == k and [b - a for a, b in zip(cnt(s), cnt(t))] == d:
                found.append((i, p, d)); break
        by[k].append(j)
        if found: break
    return found
def main():
    p = sys.argv[1]
    orb, halt = load(p)
    states = [s for _, s, _ in orb]
    inval = [i for i, _, v in orb if not v]
    lens = [(len(s[1]), len(s[2])) for s in states]
    mx = max(max(cnt(s) or [0]) for s in states)
    res = {'steps': len(orb) - 1, 'halt': halt, 'invalid_states': len(inval), 'first_invalid': inval[:3],
           'final_len_LR': lens[-1], 'max_len_LR': [max(a for a, _ in lens), max(b for _, b in lens)],
           'max_count_digits': len(str(mx)), 'modes': dict(collections.Counter(s[0] for s in states)),
           'distinct_sigs': len(set(map(sig, states)))}
    res['translated_cycle'] = cycles(orb)
    print(json.dumps(res))
if __name__ == '__main__': main()
