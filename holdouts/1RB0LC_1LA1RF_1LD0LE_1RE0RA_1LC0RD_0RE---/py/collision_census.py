"""Census of collision kinds on the one-stack simulator (`block_sim.py`), far past `gen_collisions.py`'s 1.6e18.

    python3 holdouts/<M>/py/collision_census.py STEPS_EXP [MAXBOUNCES]

Runs `block_sim.py`'s accelerated exact run (as `blocks`) with an instrumented copy of its bounce.  Within a bounce
every application of a mover lemma (`left_all` LA, `right_gen` RG, the one-pair tail `rm1` R1) cuts the machine run
into segments; a segment is the cell-by-cell steps between two of them, with runs of pairs crossed by a crossing
rule written as one token (`gE`, `gC`) and a mover opened from a block as `op`.  A segment's *kind* is its token
sequence with every repeated block of tokens written once with `*`.  For each kind: how often, the first bounce and
step, and the stack items around the head when it started.  Kinds met inside stretches skipped by `Periodic` are not
seen (those stretches repeat what was run).
"""
import sys, os, collections, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import block_sim as bs
from block_sim import isM, push, push_gap, pop, newQ, T, E_, C_, D_, F_, STAT, CFG, Halt, TooLong

KINDS = collections.OrderedDict(); CUR = {'b': 0, 'step': 0}
SEG = []; CTX = [None]

def compress(sig):
    out, i = [], 0
    while i < len(sig):
        best = None
        for P in range(1, 13):
            blk = sig[i:i + P]; r = 1
            while sig[i + r * P:i + (r + 1) * P] == blk: r += 1
            if r >= 2 and (best is None or r * P > best[0] * len(best[1])): best = (r, blk)
        if best: out.append('[%s]*' % ' '.join(best[1])); i += best[0] * len(best[1])
        else: out.append(sig[i]); i += 1
    return ' '.join(out)

def item(t):
    if isinstance(t, tuple): return 'M' if t[0] == 'M' else 'W'
    if type(t) is int or isinstance(t, int): return 'n' if t >= 3 else str(int(t)) + 'p'
    return t

def ctx(L, R):
    return ' '.join(item(t) for t in L[-6:]) + ' | ' + ' '.join(item(t) for t in reversed(R[-4:]))

def flush(lemma):
    if SEG:
        k = compress(SEG)
        if k not in KINDS:
            KINDS[k] = [0, CUR['b'], CUR['step'], CTX[0]]
            print('NEW kind %d at bounce %d step %.3e: %s   ctx %s' % (len(KINDS), CUR['b'], CUR['step'], k[:300], CTX[0]), flush=True)
        KINDS[k][0] += 1
        SEG.clear()
    CTX[0] = None

def note(tok, L, R):
    if not SEG: CTX[0] = ctx(L, R)
    SEG.append(tok)

def bounce(Y):
    """block_sim.bounce with every step recorded"""
    L = Y; R = ['B']; s = E_; steps = 0; moves = 0
    while True:
        if moves > 0 and s == E_ and len(R) == 1 and R[0] == 'B': flush('end'); return steps
        if moves > CFG['MAXMOVES']: raise TooLong()
        moves += 1
        rt = R[-1]
        if s == E_ and isinstance(rt, int):
            note('gE', L, R); g = R.pop(); push_gap(L, g); steps += 2 * g; continue
        if s == E_ and (rt == '0' or rt == 'B') and isM(L[-1]):
            flush('LA')
            blk = L.pop()[1]
            if blk.exact(): G, m = blk.cost(); steps += 2 * G + 15 * m
            if rt == '0': R.pop()
            R.append(('W', blk)); R.append('0'); STAT['left_all'] += 1
            continue
        if isinstance(rt, tuple):
            blk = rt[1]
            if s not in (D_, F_):
                note('Wop' + 'ABCDEF'[s], L, R)
                g = blk.pop_last()
                if not blk: R.pop()
                for x in reversed([0, 1, 0, 1, 1] + [0, 1] * g): push(R, x)
                STAT['W open %s' % 'ABCDEF'[s]] += 1
                continue
            flush('RG')
            R.pop()
            k, more = blk.lead_ones()
            if blk:
                if blk.exact(): G, m = blk.cost(); steps += 2 * G + 5 * m
                blk.add_first(-2)
                push(L, 1 if s == D_ else 0); push(L, 0); push(L, 1); L.append(('M', blk)); push(L, 0); s = D_
                STAT['right_gen'] += 1
            if k or more:
                for x in ((1 if s == D_ else 0), 0, 1, 0, 0, 1, 1): push(L, x)
                steps += 7 * k; s = F_; STAT['rm1'] += 1
                r = k - 1 if not more else k
                if r > 0 or more:
                    if not (L[-1] == '1' and L[-2] == 1 and L[-3] == '0'): raise RuntimeError('rm1 shape')
                    del L[-3:]
                    q = newQ(runs=[(1, r)])
                    if more:
                        import collections as C_mod
                        q.E = C_mod.deque(q.F); q.F = C_mod.deque(); q.mid = (1, 1); bs.addQ((1, 1))
                    L.append(('M', q)); L.append('0'); L.append(1); L.append('1')
                flush('R1')
            continue
        opened = isM(R[-1])
        c = pop(R)
        if opened: note('op', L, R)
        tr = T[(s, c)]
        note('ABCDEF'[s] + str(c), L, R)
        if tr is None: flush('HALT'); raise Halt()
        w, d, ns = tr; steps += 1; s = ns
        if d > 0:
            push(L, w)
        else:
            push(R, w)
            if s == C_ and isinstance(L[-1], int):
                note('gC', L, R); g = L.pop(); push_gap(R, g); steps += 2 * g
            opened = isM(L[-1])
            x = pop(L)
            if opened: note('op', L, R)
            push(R, x)

bs.bounce = bounce

def main():
    lim = 10 ** int(sys.argv[1]); maxb = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10 ** 60
    ms, Y, steps = bs._exact_start()
    i = 0; t0 = time.time(); last = t0
    while steps < lim and i < maxb:
        CUR['b'] = i; CUR['step'] = steps
        ds, db = bs.advance(Y); i += db; steps += ds
        if time.time() - last > 60:
            last = time.time(); print('  bounce %.3e step %.3e kinds %d items %d %.0fs' % (i, steps, len(KINDS), len(Y), last - t0), flush=True)
    print('end: bounce %d step %.4e, %d kinds' % (i, steps, len(KINDS)))
    for j, (k, v) in enumerate(KINDS.items()):
        print('%3d  %10d  first bounce %d step %.3e  %s   ctx %s' % (j + 1, v[0], v[1], v[2], k[:400], v[3]))

if __name__ == '__main__':
    main()
