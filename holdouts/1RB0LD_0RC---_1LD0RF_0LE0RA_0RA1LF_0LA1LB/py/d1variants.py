#!/usr/bin/env python3
"""The odometer law of this machine and of the six machines that differ from it only in D1; writes
lean/D1Variants.lean and prints the table of rules.

The law (DeepMind's HasOdometerReduction for this machine, cryptids Accelerations/OdometerReduction): the tape right
of the head holds a stack of tokens L0 = 0010, L1 = 1010, L2 = 110 (nearest cell first, closed by a 1 and blank
tape), left of it a stream w that the head reads leftwards.
  R l w : state A, head on the first cell of w, then 010 and the stack l on the right;
  L l w : state C, head on the first cell of the stack l, w then 010 on its left... (w nearest first, after 010).
Each rule below is found by running the table on a finite part of the tape with the rest unknown (`S` for the
stack, `W` for the stream), and is proved in Lean by evaluation (`rfl`), for every S and W.

usage: python3 py/d1variants.py [--lean]   (from this machine's folder or anywhere)
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
BASE = '1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB'
VARIANTS = ['0RA', '0RD', '0LE', '0RF', '1RB', '1LF', '1RD']
WORD = {'L0': [0, 0, 1, 0], 'L1': [1, 0, 1, 0], 'L2': [1, 1, 0]}
QR, PR, QL, PL = 0, [0, 1, 0], 2, [0, 1, 0]   # state A on the stream / state C on the stack, prefix 010 between

def variant(v):
    rows = BASE.split('_'); rows[3] = rows[3][:3] + v; return '_'.join(rows)

def parse(m):
    """the table with left and right exchanged, so that the stack is on the left in the simulation."""
    T = {}
    for q, row in enumerate(m.split('_')):
        for s in (0, 1):
            t = row[3 * s:3 * s + 3]
            T[(q, s)] = None if t[0] == '-' else (int(t[0]), 'L' if t[1] == 'R' else 'R', ord(t[2]) - 65)
    return T

def run(T, st, left, head, right, target, maxn=500):
    """left: stack side, nearest first, ending in 'S' (unknown) or 'Z' (blank); right: stream side ending in 'W'."""
    used, n = [], 0
    start = (st, list(left), head, list(right))
    while n < maxn:
        r = target(st, left, head, right) if n else None
        if r is not None: return r, used, n, start, (st, left, head, right)
        if head in ('S', 'W'): return ('reads', head), used, n, start, None
        tr = T[(st, head)]; used.append((st, head))
        if tr is None: return ('halt',), used, n, start, (st, left, head, right)
        w, d, ns = tr
        if d == 'R':
            left = [w] + left; head = right[0]; right = right[1:] or ['W']
        else:
            if left[0] == 'Z': head = 0
            else: head = left[0]; left = left[1:]
            right = [w] + right
        st = ns; n += 1
    return ('timeout',), used, n, start, None

def target_for(tail):
    def tg(st, left, head, right):
        if right[-1] != 'W': return None
        if st == QR and head not in ('S', 'Z') and left[:len(PR)] == PR:
            rest = left[len(PR):]
            if rest == tail: return ('R', None, [head] + right[:-1])
            for t, wd in WORD.items():
                if rest == wd + tail: return ('R', t, [head] + right[:-1])
        if st == QL and right[:len(PL)] == PL and [head] + left in (tail, ['S']):
            return ('L', None, right[len(PL):-1])
        return None
    return tg

def rules(m, maxlen=7):
    T = parse(m); out = []
    pend = [[0], [1]]
    while pend:
        p = pend.pop(0)
        res = run(T, QR, PR + ['S'], p[0], p[1:] + ['W'], target_for(['S']))
        if res[0][0] == 'reads' and res[0][1] == 'W' and len(p) < maxlen:
            pend += [p + [0], p + [1]]; continue
        out.append(('R', ''.join(map(str, p)), res))
    for t, wd in WORD.items():
        out.append(('L', t, run(T, QL, wd[1:] + ['S'], wd[0], PL + ['W'], target_for(['S']))))
    out.append(('L', '[]', run(T, QL, ['Z'], 1, PL + ['W'], target_for([1, 'Z']))))
    return out

def show(res):
    r = res[0]
    w = lambda c: ''.join(map(str, c))
    if r[0] == 'R': return 'R %s, stream %s' % ('push ' + r[1] if r[1] else 'same stack', w(r[2]) + '..')
    if r[0] == 'L': return 'L same stack, stream %s' % (w(r[2]) + '..')
    return r[0] + (' ' + r[1] if len(r) > 1 else '')

# ---- Lean
B = {0: 'false', 1: 'true'}
def tape(cells):
    """cells nearest first, ending in 'S', 'W' or 'Z'."""
    tail = {'S': 'S', 'W': 'W', 'Z': 'blank'}[cells[-1]]
    r = tail
    for c in reversed(cells[:-1]): r = 'cons %s (%s)' % (B[c], r)
    return r
def cfg(c):
    st, left, head, right = c
    # physical tape: the stream (simulation's right) is on the left; the stack on the right, head on its first cell
    q = 'ABCDEF'[st]
    if head == 'W':   # the head on the first cell of the unknown stream
        return '⟨tail W, cons (W 0) (%s), .%s⟩' % (tape(left), q)
    rt = tape([head] + left) if head != 'S' else tape(left if left else ['S'])
    return '⟨%s, %s, .%s⟩' % (tape(right), rt, q)

def lean(results):
    sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'tools', 'py'))
    from bbtools.leangen import machine_lean
    parts = ['import TM', '', '/-! The odometer law of ' + BASE + ' and of the six machines that differ from it only in D1',
             '(D1 = 0RA here).  Generated by `py/d1variants.py`; do not edit by hand.', '',
             'In each namespace: the table (`trans`) and one theorem per rule, proved by evaluation for every stack `S`',
             'and stream `W`.  `R` configurations: state A on the stream, `010` and the stack to its right; `L`',
             'configurations: state C on the stack, `010` and the stream to its left.  Stack tokens (nearest cell',
             'first): L0 = 0010, L1 = 1010, L2 = 110.  The theorems whose names begin with `r_` start from an R',
             'configuration with the stream beginning as named; `l_L0`, `l_L1`, `l_L2`, `l_nil` start from an L',
             'configuration with that token on top (`l_nil`: the empty stack, a 1 then blank tape). -/', '']
    for v, m, out in results:
        ns = 'D1_' + v
        mach = machine_lean(m, ns)
        mach = '\n'.join(l for l in mach.splitlines() if not l.startswith('import ') and not l.startswith('namespace ')
                         and not l.startswith('end ') and l.strip() != 'open TM').strip('\n')
        parts += ['namespace ' + ns, '', 'open TM', '', mach, '', 'variable (S W : Tape)', '']
        for kind, name, res in out:
            r, used, n, start, end = res
            if end is None: continue
            uses = 'D1' in ['ABCDEF'[q] + str(s) for q, s in used]
            thm = ('r_' if kind == 'R' else 'l_') + (name if name != '[]' else 'nil')
            doc = '/-- %s %s: %s, %d steps%s. -/' % (kind, name, show(res), n, ', uses D1' if uses else '')
            if r[0] == 'halt':
                parts += [doc, 'theorem %s : ∃ c, steps %d %s = some c ∧ step c = none := ⟨_, rfl, rfl⟩' % (thm, n, cfg(start)), '']
            else:
                parts += [doc, 'theorem %s : steps %d %s = some %s := rfl' % (thm, n, cfg(start), cfg(end)), '']
        parts += ['end ' + ns, '']
    return '\n'.join(parts)

def main():
    results = [(v, variant(v), rules(variant(v))) for v in VARIANTS]
    for v, m, out in results:
        print('D1 = %s  %s' % (v, m))
        for kind, name, res in out:
            used = ['ABCDEF'[q] + str(s) for q, s in res[1]]
            print('   %s %-8s %-40s %3d steps %s' % (kind, name, show(res), res[2], ' uses D1' if 'D1' in used else ''))
    if '--lean' in sys.argv:
        f = os.path.join(HERE, '..', 'lean', 'D1Variants.lean')
        open(f, 'w').write(lean(results)); print('wrote', os.path.normpath(f))

if __name__ == '__main__':
    main()
