"""Explore the front moves of an overflow excursion of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA symbolically.
Right of the head: a word u (cells) followed by R, the rest of the converted old tape, which lies in the language
  00101 Z6^+ S,  S = token* tail,  token = (01)^{>=2} (Z6^+ | 0 Z6^* 010),  tail = (01)^* blank,  Z6 = 010010.
Frames: RA  = L 11 010 C> u R           (return arrival; the nearest group ends in 11)
        EE  = L 11 (01)^P 111 E> u R     (E-turn at a nearest group (P-1).1, groups behind it)
        EEb = 0^inf (01)^P 111 E> u R    (the same with nothing behind; P = 1 is the bounce)
Each move runs to the next carry start  <groups, 001 u' R, B>."""
import sys, os, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
from groups_lean import *
from bbtools.symtm import TouchContext, NeedSplit, Halted
from group_pass import groups as pg, fmt

# NFA over cells '0','1','_'
T = collections.defaultdict(lambda: collections.defaultdict(set))
def tr(a, c, b): T[a][c].add(b)
# S: token boundary (also tail start)
for st in ['S', 'Zend']:
    tr(st, '0', 'T1'); tr(st, '0', 'E1'); tr(st, '_', 'END')
tr('E1', '1', 'E0'); tr('E0', '0', 'E1'); tr('E0', '_', 'END')
tr('T1', '1', 'T2'); tr('T2', '0', 'T3'); tr('T3', '1', 'T4')
tr('T4', '0', 'T5'); tr('T5', '1', 'T4'); tr('T4', '0', 'Z1'); tr('T4', '0', 'B1')
for a, c, b in [('Z1', '1', 'Z2'), ('Z2', '0', 'Z3'), ('Z3', '0', 'Z4'), ('Z4', '1', 'Z5'), ('Z5', '0', 'Zend')]:
    tr(a, c, b)
tr('Zend', '0', 'Z1')
tr('Q0', '0', 'Z1')
tr('B1', '0', 'BZ1'); tr('B1', '0', 'F1')
for a, c, b in [('BZ1', '1', 'BZ2'), ('BZ2', '0', 'BZ3'), ('BZ3', '0', 'BZ4'), ('BZ4', '1', 'BZ5'), ('BZ5', '0', 'B1'),
                ('F1', '1', 'F2'), ('F2', '0', 'S')]:
    tr(a, c, b)

def step(ss, c):
    out = set()
    for s in ss: out |= T[s][c]
    return frozenset(out)

def stop(c):
    if c.state != B or c.steps.is_zero(): return False
    r = c.right
    if not (len(r) >= 3 and all(isinstance(x, int) for x in r[:3]) and r[:3] == [0, 0, 1]): return False
    l = c.left
    if not all(isinstance(x, int) for x in l[1:]): return False
    cells = ''.join(map(str, l[1:]))
    if isinstance(l[0], Blank):
        cells = cells.lstrip('0')
        if cells == '': return True
        if len(cells) % 2: cells = '0' + cells
        g = pg(cells)
        return g is not None and all(p >= 1 and q >= 1 for p, q in g)
    return len(cells) >= 2 and cells[:2] == '11' and (cells == '11' or (pg(cells[2:]) is not None and all(p >= 1 and q >= 1 for p, q in pg(cells[2:]))))

def left_of(kind):
    if kind[0] == 'RA': return 'L 11 010 C>'
    _, P, ctx = kind
    return ('L 11 ' if ctx == 'ctx' else '0^inf ') + '01 ' * P + '111 E>'

def run_move(kind, u, ss, depth=0):
    """returns list of (u_used, ss_after, result) ; result = ('ok', groups(nearest first), u_out, blankR) or ('halt'|'err', info)"""
    blank = 'END' in ss and u.endswith('_')
    right = ' '.join(c for c in u if c != '_') + (' 0^inf' if u.endswith('_') else ' R')
    st = left_of(kind) + ' ' + right
    c = Config.parse(st)
    try:
        S.run(m, c, stop, max_moves=100000, rotate=True)
    except TouchContext as e:
        if str(e) == 'R' and depth < 40:
            out = []
            for ch in '01_':
                ss2 = step(ss, ch)
                if ss2: out += run_move(kind, u + ch, ss2, depth + 1)
            return out
        return [(u, ss, ('err', 'touch ' + str(e) + ' ' + st))]
    except Halted:
        return [(u, ss, ('halt', st))]
    except Exception as e:
        return [(u, ss, ('err', type(e).__name__ + ' ' + str(e) + ' ' + st))]
    l = c.left
    cells = ''.join(map(str, l[1:]))
    if isinstance(l[0], Blank):
        cells = cells.lstrip('0')
        if len(cells) % 2: cells = '0' + cells
        X = pg(cells) if cells else []
        ctxleft = False
    else:
        X = pg(cells[2:]) if len(cells) > 2 else []
        ctxleft = True
    r = c.right
    tailblank = isinstance(r[-1], Blank)
    uo = ''.join(map(str, r[3:-1])) + ('_' if tailblank else '')
    return [(u, ss, ('ok', list(reversed(X)), uo, ctxleft))]

def next_kinds(X, ctxleft):
    """over-approximation of the frame after the next pass (core), from the new groups X (nearest first)"""
    ks = set()
    if X:
        p, q = X[0]
        if q == 1 and p >= 2:
            ks.add(('EE', p + 1, 'ctx' if (len(X) > 1 or ctxleft) else 'blank'))
        else:
            ks.add(('RA',))
            if len(X) == 1 and not ctxleft and p == 1 and q % 3 == 1: ks.add(('OVF',))
    else:
        ks.add(('RA',)); ks.add(('EE', 3, 'ctx'))
    return ks

def explore(start, maxstates=5000):
    seen = {}
    todo = [start]
    edges = []
    while todo and len(seen) < maxstates:
        st = todo.pop()
        if st in seen: continue
        kind, u, ss = st
        if kind == ('OVF',):
            seen[st] = 'ovf'; continue
        res = run_move(kind, u, ss)
        seen[st] = res
        for u_used, ss_after, r in res:
            if r[0] != 'ok':
                edges.append((st, u_used, r)); continue
            _, X, uo, ctxl = r
            # the leftover word uo replaces u_used; R unchanged (state ss_after)
            for k in next_kinds(X, ctxl or kind[0] == 'RA' or (len(kind) > 2 and kind[2] == 'ctx')):
                n = (k, uo, ss_after if not uo.endswith('_') else frozenset(['END']))
                edges.append((st, u_used, ('ok', fmt(list(reversed(X))), n)))
                if n not in seen: todo.append(n)
    return seen, edges

if __name__ == '__main__':
    start = (('EE', 1, 'blank'), '00101', frozenset(['Q0']))
    seen, edges = explore(start, int(sys.argv[1]) if len(sys.argv) > 1 else 3000)
    bad = [e for e in edges if e[2][0] != 'ok']
    print('states', len(seen), 'edges', len(edges), 'bad', len(bad))
    for e in bad[:20]: print('BAD', e[0][0], e[0][1], e[1], e[2])
    us = collections.Counter(len(s[1]) for s in seen)
    print('u lengths', sorted(us.items()))
    ks = collections.Counter(s[0] for s in seen)
    print('kinds', sorted(ks.items(), key=str))
