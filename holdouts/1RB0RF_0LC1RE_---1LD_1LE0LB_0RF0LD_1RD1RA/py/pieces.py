"""usage: python3 pieces.py pieces_table.txt (the table written by orbit.py).
Print the affine pieces of the 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA round map in the A/S notation.
A(a)          = E> 0 (10)^a 1            (left-end tape '' (10)^a '1')
S(a; c1..ck)  = E> 0 (10)^a 1 10 0 (10)^c1 0 (10)^c2 ... 0 (10)^ck 1
"""
import sys, ast
from fractions import Fraction as F
rows = []
for line in open(sys.argv[1]):
    if line.startswith('#'): continue
    use, key, st, c0, grads = line.rstrip('\n').split('\t')
    rows.append((int(use), ast.literal_eval(key), st, ast.literal_eval(c0) if c0 != 'None' else None, ast.literal_eval(grads) if grads != 'None' else None))
def name(seps, cnt, vals):
    if not (seps[:2] == ('', '1') and seps[-1] == '1' and all(s == '0' for s in seps[2:-1]) and len(cnt) > 1 and cnt[1] == 1) and seps != ('', '1'):
        return 'tape %r %r' % (seps, tuple(vals))
    if seps == ('', '1'): return 'A(%s)' % vals[0]
    assert seps[:2] == ('', '1') and seps[-1] == '1' and all(s == '0' for s in seps[2:-1]) and cnt[1] == 1, (seps, cnt)
    return 'S(%s; %s)' % (vals[0], ', '.join(vals[2:]))
def var(seps, i):
    return 'a' if i == 0 else 'c%d' % (i - 1)
def lin(coefs, const):
    out = []
    for v, c in coefs:
        if c == 0: continue
        s = ('' if c == 1 else ('%s' % c if c.denominator == 1 else '(%s)' % c)) + v
        out.append(s)
    if const or not out: out.append(str(const))
    return ' + '.join(out).replace('+ -', '- ')
tot = sum(r[0] for r in rows)
for use, key, st, c0, grads in rows:
    off, q, seps, cnt = key
    big = [i for i, n in enumerate(cnt) if n >= 16]
    cond = []
    for i, n in enumerate(cnt):
        v = var(seps, i)
        if n >= 16: cond.append('%s %s' % (v, 'even' if n % 2 == 0 else 'odd'))
        elif i != 1: cond.append('%s = %d' % (v, n))
    try:
        lhs = name(seps, cnt, [var(seps, i) for i in range(len(cnt))])
    except AssertionError:
        print('%8d  early tape %r' % (use, key)); continue
    if st != 'ok':
        print('%8d  %-40s %-40s -> %s' % (use, lhs, ', '.join(cond), st.upper())); continue
    _, _, s2, c2 = c0
    vals = []
    for j, base in enumerate(c2):
        coefs = []; const = F(base)
        for i in big:
            g = F(grads[i][j], 2); coefs.append((var(seps, i), g)); const -= g * cnt[i]
        vals.append(lin(coefs, const))
    print('%8d  %-40s %-40s -> %s' % (use, lhs, ', '.join(cond), name(s2, c2, vals)))
print('total rounds', tot)
