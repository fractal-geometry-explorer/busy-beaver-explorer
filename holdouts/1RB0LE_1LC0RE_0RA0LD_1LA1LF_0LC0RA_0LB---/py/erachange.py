"""What a change of era hands on, for the E1 = 0RA machines of the two-word sweeper family
(1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB--- and 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---).

At the last event of an era (see wordchain.py) the chain is Z, W1, U1, W2, U2, ..., Um.  The event adds 1 to Z, and
the chain law runs as nested units: a word that wraps sends three increments, one at a time, to the next word.  The
*phase* a_i in {1, 2, 3} of word i is the number of increments of its current batch it has taken when the carry
leaves the last word (phases()).  Then the head comes back leftwards over the whole chain (the *wave*) to the event
cell.  This script records, at every change of era of a jump run:

- the state of the wave as it crosses the start of each old word leftwards (first crossing after the head has been
  past the right end), and the state at the event cell, which decides the kind of change (C: d = 0, A: d > 0; R3 of
  handoff.py);
- the old words, their phases, the new words at the next full event in a layout, and the cell positions of both.

Findings (trusted, see RESULTS.md of the stackfam/odometers folder and the README of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---):

1. The wave is a finite right-to-left transducer.  Its state on leaving word i depends only on the type of word i
   (Z, W or U), the state in which it entered word i, whether word i is empty, and the phase of word i+1 (the word it
   has just crossed).  23 rules (`table`), the same for both machines up to B ~ E (their F0 differs: 0LB / 0LE).
   Start: state C leaving the last word.  End: A at the event cell means d > 0, C means d = 0.
2. The rewrite: a word entered in mode 1 (a W in state C or a U in state E) has its start moved +2 cells if a = 1 and
   -2 cells if a >= 2 and is read as a - 1; a word entered in mode 2 (a W in A or a U in D) stays in place and is read
   as 3 - a; then the chain law's carries (a word that overflows its new width keeps the rest and sends 3 per wrap
   on).  When d is odd the new reading starts an odd number of cells away, and a W is read as a U one cell to its left
   (a U as a W one cell to its right).
3. Every entry into F (the state whose 1 halts) in the changes of era is the end of a leftward sweep E C D A E C D A
   ... over cells (1010)^k, stopped where D reads a 1: F then stands on the cell left of it, and in every case seen
   that cell is 0, with 1 0 0 0 1 0 on its right.

usage (from the repository root, py/ of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB--- on the path):
  python3 .../py/erachange.py collect MACHINE ERAS OUT.json     record ERAS changes of era
  python3 .../py/erachange.py table FILE.json [OTHER.json]      fit the wave table; predict OTHER's kinds with it
  python3 .../py/erachange.py rewrite FILE.json                 check finding 2 on the recorded changes
  python3 .../py/erachange.py fentries MACHINE ERAS             windows around every entry into F (finding 3)
"""
import json
import os
import sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wordchain import Sim, add_n, jump, parse_words, ptab, tape_left, tape_right, val  # noqa: E402


class _Exit(Exception):
    pass


def phases(words):
    """Phases at the moment the carry leaves the last word (nested units from Z + 1), and the values then."""
    v = [val(w) for w in words]
    k = [len(w) for w in words]
    m = len(words)
    ph = [0] * m

    def feed(i):
        if i == m:
            raise _Exit
        v[i] += 1
        if v[i] >= (1 << k[i]):
            v[i] -= 1 << k[i]
            for j in range(3):
                if i + 1 < m:
                    ph[i + 1] = j + 1
                feed(i + 1)
    try:
        ph[0] = 1
        feed(0)
    except _Exit:
        return ph, v
    return None, v


def bounds(words):
    """Cell offsets (head cell = 0) of the first cell of each word in tape_right(words), and the end."""
    pos = [1]
    p = 1 + 4 * len(words[0]) + 2
    rest = words[1:]
    for i in range(0, len(rest), 2):
        if i:
            p += 4
        pos.append(p)
        p += 4 * len(rest[i]) + 2
        pos.append(p)
        p += 4 * len(rest[i + 1])
    return pos, p


def collect(M, eras):
    tr = ptab(M)
    s = Sim(tr)
    recs = []
    e, _ = s.run_to_event(10 ** 9)
    while len(recs) < eras:
        if e in ('HALT', None):
            print('stopped:', e)
            break
        n, nw, tok = e
        w = parse_words(tok)
        if w is None:
            e, _ = s.run_to_event(10 ** 9)
            continue
        j, w2 = jump(w)
        if j == 0:
            w2 = w
        n2, nw2 = add_n(n, nw, j)
        s.load(tape_left(n2, nw2), tape_right(w2))
        p0 = s.p
        b, end = bounds(w2)
        t, p, st, far, cross = s.t, s.p, s.st, False, {}
        while True:
            x = tr.get((st, t[p]))
            if x is None:
                print('HALT in a change of era')
                return recs
            t[p] = x[0]
            q = p + x[1]
            st = x[2]
            if q - p0 >= end - 2:
                far = True
            if far and x[1] < 0:
                for i, bb in enumerate(b):
                    if q - p0 == bb - 1 and i not in cross:
                        cross[i] = 'ABCDEF'[st]
            p = q
            s.lo, s.hi = min(s.lo, p), max(s.hi, p)
            if far and p <= p0:
                break
        s.p, s.st = p, st
        ph, vx = phases(w2)
        e, _ = s.run_to_event(10 ** 9)
        while e not in ('HALT', None) and parse_words(e[2]) is None:
            e, _ = s.run_to_event(10 ** 9)
        if e in ('HALT', None):
            print('stopped after a change of era:', e)
            break
        w3 = parse_words(e[2])
        b1, _ = bounds(w3)
        sh = s.p - p0
        recs.append(dict(ph=ph, w=[len(x) for x in w2], cross=[cross.get(i, '?') for i in range(len(b))],
                         fin='ABCDEF'[st], old=[val(x) for x in w2], vx=vx, new=[val(x) for x in w3],
                         neww=[len(x) for x in w3], ob=b, nb=[q + sh for q in b1], d=nw2 - e[1], shift=sh))
    return recs


def typ(i):
    return 'Z' if i == 0 else ('W' if i % 2 else 'U')


def fit(R):
    tab = defaultdict(lambda: defaultdict(int))
    for r in R:
        w, cr, ph = r['w'], r['cross'], r['ph']
        for i in range(len(w) - 1):
            tab[(typ(i), cr[i + 1], w[i] == 0, ph[i + 1])][cr[i]] += 1
    return tab


def predict(tab, r):
    """The state at the event cell, by the table run from the right end (None if a key is missing)."""
    w, ph, st = r['w'], r['ph'], 'C'
    for i in range(len(w) - 2, -1, -1):
        k = (typ(i), st, w[i] == 0, ph[i + 1])
        if k not in tab or len(tab[k]) != 1:
            return None
        st = next(iter(tab[k]))
    return st


def table(f, other=None):
    R = json.load(open(f))[10:]
    tab = fit(R)
    print('%s: %d changes of era (the first 10 left out), %d keys, %d ambiguous'
          % (f, len(R), len(tab), sum(len(v) > 1 for v in tab.values())))
    g = defaultdict(dict)
    for (t, q, e, p), v in tab.items():
        g[(t, q, e)][p] = ('/'.join(sorted(v)), sum(v.values()))
    for k in sorted(g, key=str):
        outs = set(x[0] for x in g[k].values())
        name = '%s entered in %s%s' % (k[0], k[1], ', empty' if k[2] else '')
        if len(outs) == 1:
            print('  %-24s -> %s   (%d)' % (name, outs.pop(), sum(x[1] for x in g[k].values())))
        else:
            print('  %-24s -> by the phase of the word on its right: %s'
                  % (name, ', '.join('%d: %s' % (p, x[0]) for p, x in sorted(g[k].items()))))
    R2 = json.load(open(other))[10:] if other else R
    res = [predict(tab, r) for r in R2]
    print('kind of change predicted by the table for %s: right %d, wrong %d, key not in the table %d'
          % (other or f, sum(1 for a, r in zip(res, R2) if a == r['fin']),
             sum(1 for a, r in zip(res, R2) if a and a != r['fin']), res.count(None)))


def rewrite(f):
    R = json.load(open(f))[10:]
    c = Counter()
    for r in R:
        ob, nb, w, ph = r['ob'], r['nb'], r['w'], r['ph']
        m = len(w)
        mapped = {}
        for i in range(1, m):
            q = r['cross'][i + 1] if i + 1 < m else 'C'
            t = typ(i)
            if (t, q) in (('W', 'C'), ('U', 'E')):
                s0, pv = ob[i] + (2 if ph[i] == 1 else -2), ph[i] - 1
            elif (t, q) in (('W', 'A'), ('U', 'D')):
                s0, pv = ob[i], 3 - ph[i]
            else:
                c['entered in another state'] += 1
                continue
            if r['d'] % 2:
                s0 += -1 if t == 'W' else 1
            if s0 in nb:
                mapped[i] = (nb.index(s0), pv)
            else:
                c['start not found'] += 1
        carry, prev = 0, None
        for i in sorted(mapped):
            k, pv = mapped[i]
            if prev is None or i != prev + 1 or k != mapped[prev][0] + 1:
                carry = 0
            v, nwid = pv + carry, r['neww'][k]
            wraps = v >> nwid if nwid > 0 else v
            v = v - (wraps << nwid) if nwid > 0 else 0
            carry = 3 * wraps
            interior = w[i] > 0 and w[i - 1] > 0 and (i + 1 >= m or w[i + 1] > 0)
            tag = 'last word' if k == len(nb) - 1 else ('word and neighbours not empty' if interior
                                                         else 'next to an empty word')
            c[(tag, 'matches' if v == r['new'][k] else 'differs')] += 1
            prev = i
    print(f)
    for k in sorted(c, key=str):
        print('  ', k, c[k])


def fentries(M, eras):
    tr = ptab(M)
    s = Sim(tr)
    win = Counter()
    hist = Counter()
    done = 0

    def to_full():
        t, p, st = s.t, s.p, s.st
        seq = []
        while True:
            x = tr.get((st, t[p]))
            if x is None:
                s.p, s.st = p, st
                return 'HALT'
            t[p] = x[0]
            p += x[1]
            st = x[2]
            seq.append('ABCDEF'[st])
            if len(seq) > 64:
                del seq[:32]
            s.lo, s.hi = min(s.lo, p), max(s.hi, p)
            if st == 5:
                w = ''.join('1' if t[j] else '0' for j in range(p - 6, p + 7))
                win[w[:6] + '[' + w[6] + ']' + w[7:]] += 1
                tail = ''.join(seq[-13:-1])
                hist['sweep E C D A ... then F' if tail in ('ECDA' * 3, 'CDAECDAECDAE', 'DAECDAECDAEC',
                                                             'AECDAECDAECD')[0:4] else 'other: ' + tail] += 1
            if st == 0 and t[p] == 0 and t[p + 1:p + 5] in (b'\x00\x00\x01\x00', b'\x01\x00\x01\x00'):
                s.p, s.st = p, st
                f = s.full_event()
                if f:
                    return f
    e, _ = s.run_to_event(10 ** 9)
    while done < eras:
        if e == 'HALT':
            print('HALT')
            break
        n, nw, tok = e
        w = parse_words(tok)
        if w is None:
            e = to_full()
            continue
        j, w2 = jump(w)
        if j == 0:
            w2 = w
        n2, nw2 = add_n(n, nw, j)
        s.load(tape_left(n2, nw2), tape_right(w2))
        e = to_full()
        done += 1
        while e != 'HALT' and parse_words(e[2]) is None:
            e = to_full()
    print('%s: %d changes of era, %d entries into F' % (M, done, sum(win.values())))
    print('the 12 states before F:', dict(hist))
    print('6 cells, [the cell F reads], 6 cells:')
    for k, v in win.most_common():
        print('  ', k, v)


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'collect':
        R = collect(sys.argv[2], int(sys.argv[3]))
        json.dump(R, open(sys.argv[4], 'w'))
        print(len(R), 'changes of era recorded')
    elif mode == 'table':
        table(sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else None)
    elif mode == 'rewrite':
        rewrite(sys.argv[2])
    elif mode == 'fentries':
        fentries(sys.argv[2], int(sys.argv[3]))
