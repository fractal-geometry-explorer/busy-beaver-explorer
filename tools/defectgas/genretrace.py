# The retrace law, one defect word at a time, and its Lean window rules.
#
# Setting (see the machine READMEs, "Two visits at a merging pair"): a head travelling the slow way (left here; the
# mirror machine is mirrored first) crosses a defect word w, and later a head travelling the fast way (right) meets
# what it left.  Three lemmas, each checked for every travel phase of both heads:
#   REFLECT  the left-mover passes w; the right-mover meets the result and is sent back; at cell -G the head coming
#            back is in the same state as the left-mover was there.
#   PASS     the left-mover passes w; the right-mover passes too; a left-mover then starts right of w in the state the
#            first one had there, crosses again, and at cell -G is in the same state as the first one was.
#   BACKGROUND  after a left and a right crossing the background on both sides of w is as before.
# Chaining REFLECT at the reflecting word with PASS at every word in between (all separated by clean background)
# gives the retrace law for an excursion with one reflection that turns round short of the head's origin.
# Outcomes per (word, left phase, right phase): reflect-same, reflect-shifted, pass-same, pass-shifted,
# pass-then-reflects (the head coming back turns at w: a second reflection, outside the law), and the cases where
# the first left-mover does not pass w (then w is the head's origin, not part of the law).
#
# usage: python3 genretrace.py MACHINE L|R WORDSFILE [OUT.lean NAMESPACE]
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tm import parse
from ptable import travel_sets, embed
G, P = int(os.environ.get('RG', 2)), int(os.environ.get('RP', 6))   # compare at cell -G; heads start / stop P cells further out
S = 'ABCDEF'
def mirror(T): return {k: (None if v is None else (v[0], -v[1], v[2])) for k, v in T.items()}
def run(T, t, p, st, stop, lo, hi, maxn=5000):
    n = 0
    while n < maxn:
        tr = T[(st, t[p])]
        if tr is None: return 'HALT', p, st, n
        w, d, ns = tr; t[p] = w; p += d; st = ns; n += 1
        if not lo <= p <= hi: return 'leaves window', p, st, n
        r = stop(p, d, st)
        if r: return r, p, st, n
    return 'cap', p, st, n
def steady(T, TR, t, p, st, k=4):
    t = dict(t)
    for _ in range(k):
        tr = T[(st, t[p])]
        if tr is None or tr[1] != 1 or (st, t[p]) not in TR: return False
        w, d, ns = tr; t[p] = w; p += d; st = ns
    return True
def lemmas(T, TR, TL, w):
    L = len(w); a = -G-P; b = L+G+P+4
    t0 = embed(w, 400); res = []
    for j in range(4):
        x0 = L+G+P+j
        for s in range(6):
            if (s, t0[x0]) not in TL: continue
            t = dict(t0); arr = {}
            def stopO(p, d, st):
                if d == -1: arr[p] = st
                if p == a: return 'pass'
            rO = run(T, t, x0, s, stopO, a, b)
            if rO[0] != 'pass': res.append(dict(kind='origin' if rO[0] == 'leaves window' else 'first head ' + rO[0], w=w, s=s, j=j)); continue
            T1 = dict(t); nO = rO[3]
            for jj in range(4):
                xr = a+jj
                for sr in range(6):
                    if (sr, T1[xr]) not in TR or not steady(T, TR, T1, xr, sr): continue
                    t = dict(T1); ch = {'rl': 0, 'lr': 0, 'last': 1}
                    def stopR(p, d, st):
                        if d != ch['last']:
                            ch['rl' if d == -1 else 'lr'] += 1; ch['last'] = d
                            if d == -1: ch['at'] = p + 1
                        if ch['rl'] and d == -1 and p == -G: return 'back'
                        if not ch['rl'] and p == b: return 'pass'
                    rR = run(T, t, xr, sr, stopR, a, b)
                    base = dict(w=w, s=s, j=j, x0=x0, nO=nO, sr=sr, jj=jj, xr=xr, t0=t0, T1=T1, sa=arr[-G], arrO=arr[a])
                    if rR[0] == 'back':
                        same = 'same' if rR[2] == arr[-G] else 'shifted'
                        k = 'reflect-' + same if (ch['rl'], ch['lr']) == (1, 0) else f"turns {ch['rl']} times-{same}"
                        if ch['at'] >= L + 3: k = 'right-mover turns at the first head\'s origin'
                        res.append(dict(base, kind=k, nR=rR[3], T2=t, sret=rR[2]))
                    elif rR[0] == 'pass':
                        T2 = dict(t); xs = L+G; t = dict(T2); cb = {'n': 0, 'last': -1}
                        def stopB(p, d, st):
                            if d != cb['last']: cb['n'] += 1; cb['last'] = d
                            if d == -1 and p == -G: return 'back'
                        rB = run(T, t, xs, arr[xs], stopB, a, b)
                        bg = all(T2[x] == t0[x] for x in range(a+jj+4, -G)) and all(T2[x] == t0[x] for x in range(L+2, x0))
                        if rB[0] == 'back' and cb['n'] == 0:
                            k = 'pass-' + ('same' if rB[2] == arr[-G] else 'shifted') + ('' if bg else ' (background changed)')
                            res.append(dict(base, kind=k, nR=rR[3], T2=T2, pR=rR[1], stR=rR[2], xs=xs, sx=arr[xs], nB=rB[3], T3=t, sret=rB[2]))
                        else: res.append(dict(base, kind='pass-then-turns' if rB[0] in ('back', 'leaves window') else 'pass-then-' + rB[0]))
                    else: res.append(dict(base, kind='right-mover turns and leaves' if rR[0] == 'leaves window' else 'right-mover ' + rR[0]))
    return res
def cfg(t, p, st, a, b, mir):
    """Lean configuration for the window [a, b] with the head at p.  The mirror machine's windows are flipped back."""
    if not mir:
        left = [t[i] for i in range(p-1, a-1, -1)]; right = [t[i] for i in range(p, b+1)]
    else:  # mirrored cell x is real cell -x: real left = mirrored cells p+1.. b, real right = p, p-1, ..., a
        left = [t[i] for i in range(p+1, b+1)]; right = [t[i] for i in range(p, a-1, -1)]
    f = lambda c: '[' + ', '.join('true' if x else 'false' for x in c) + ']'
    return f'⟨app {f(left)} L, app {f(right)} R, .{S[st]}⟩'
def lean(M, mir, ns, rows):
    out = [f'''import Machine

/-!
# {M}: the retrace law, one defect at a time

Window rules (every proof `rfl`, kernel) behind the retrace law of the README ("Two visits at a merging pair").
Coordinates{' (for the mirrored machine)' if mir else ''}: the defect word starts at cell 0; cell -{G} is the comparison cell.
For each case: `o_…` a head travelling {'right' if mir else 'left'} crosses the word (it passes); `r_…` a head travelling
{'left' if mir else 'right'} meets what it left and is sent back, reaching cell -{G} in the *same state* as the first head did
(`…_refl`), or passes (`…_pass`) and a third head, starting in the first head's state, crosses again and reaches cell
-{G} in that same state (`…_back`).  Chained along an excursion with one reflection these give the retrace law;
the chaining itself (clean background between words, footprints apart) is argued in the README, not in Lean.
Generated by `tools/defectgas/genretrace.py`.
-/

namespace {ns}
open TM

set_option maxRecDepth 100000
''']
    seenO = set(); seenR = set(); k = 0
    for r in rows:
        if r['kind'] not in ('reflect-same', 'pass-same'): continue
        kk = (r['w'], r['s'], r['j'], r['sr'], (r['xr'] - r['jj']) % 2 if False else r['sr'])
        okey = (r['w'], r['s'], r['j'])
        if (okey, r['sr']) in seenR: continue
        seenR.add((okey, r['sr']))
        w, L = r['w'], len(r['w']); a = -G-P; b = L+G+P+4
        on = f"o_{w}_{S[r['s']]}{r['j']}"
        if on not in seenO:
            seenO.add(on)
            # the first head up to cell -G, then on to the window's edge
            t = dict(r['t0']); p = r['x0']; st = r['s']; n1 = 0
            while not (p == -G and n1 > 0):
                wv, d, ns2 = TT[(st, t[p])]; t[p] = wv; p += d; st = ns2; n1 += 1
            out.append(f"/-- `{w}`: the head arriving in {S[r['s']]} passes it and is in {S[st]} at cell -{G} ({n1} steps). -/\n"
                       f"theorem {on} (L R : Tape) :\n    steps {n1} {cfg(r['t0'], r['x0'], r['s'], a, b, mir)} =\n      some {cfg(t, -G, st, a, b, mir)} := rfl\n")
            out.append(f"/-- ... and travels on to cell {a} ({r['nO'] - n1} steps). -/\n"
                       f"theorem {on}_on (L R : Tape) :\n    steps {r['nO'] - n1} {cfg(t, -G, st, a, b, mir)} =\n      some {cfg(r['T1'], a, r['arrO'], a, b, mir)} := rfl\n")
        k += 1; nm = f"r_{w}_{S[r['s']]}{r['j']}_{S[r['sr']]}"
        if r['kind'] == 'reflect-same':
            out.append(f"/-- After `{on}`, the head arriving in {S[r['sr']]} is sent back and is in {S[r['sret']]} at cell -{G}, as `{on}`'s head was. -/\n"
                       f"theorem {nm}_refl (L R : Tape) :\n    steps {r['nR']} {cfg(r['T1'], r['xr'], r['sr'], a, b, mir)} =\n      some {cfg(r['T2'], -G, r['sret'], a, b, mir)} := rfl\n")
        else:
            out.append(f"/-- After `{on}`, the head arriving in {S[r['sr']]} passes. -/\n"
                       f"theorem {nm}_pass (L R : Tape) :\n    steps {r['nR']} {cfg(r['T1'], r['xr'], r['sr'], a, b, mir)} =\n      some {cfg(r['T2'], r['pR'], r['stR'], a, b, mir)} := rfl\n")
            out.append(f"/-- Then a head in {S[r['sx']]} at cell {r['xs']} (as `{on}`'s head was there) crosses again and is in {S[r['sret']]} at cell -{G}, as `{on}`'s head was. -/\n"
                       f"theorem {nm}_back (L R : Tape) :\n    steps {r['nB']} {cfg(r['T2'], r['xs'], r['sx'], a, b, mir)} =\n      some {cfg(r['T3'], -G, r['sret'], a, b, mir)} := rfl\n")
    out.append(f'end {ns}\n')
    return '\n'.join(out), k
if __name__ == '__main__':
    M, mir, wf = sys.argv[1], sys.argv[2] == 'R', sys.argv[3]
    TT = parse(M); TT = mirror(TT) if mir else TT
    TR, TL = travel_sets(TT)
    words = [l.split()[0] for l in open(wf) if l.strip() and not l.startswith('#')]
    from collections import Counter
    allrows = []; tot = Counter()
    print(f'# {M}: one-defect lemmas of the retrace law (window: compare at cell -{G}); words as the slow-moving head sees them, left to right{" (mirrored)" if mir else ""}')
    for w in words:
        rows = lemmas(TT, TR, TL, w); allrows += rows
        C = Counter(r['kind'] for r in rows); tot.update(C)
        print(f'{w:16s} ' + ', '.join(f'{k} {v}' for k, v in sorted(C.items())))
    print('# total: ' + ', '.join(f'{k} {v}' for k, v in sorted(tot.items())))
    if len(sys.argv) > 4:
        src, k = lean(M, mir, sys.argv[5], allrows)
        open(sys.argv[4], 'w').write(src)
        print(f'# wrote {sys.argv[4]}: {k} cases')
