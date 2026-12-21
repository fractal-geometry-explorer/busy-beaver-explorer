"""Closure of n-gram languages under the round transducer (see dec.py for the concrete check of the decomposition)."""
import sys, os, collections, time, pickle
from tr3 import *
import tr3
SEPT = ['w0', 1, 'w10']
OSEP = ['O'] + SEPT

class Round2:
    def __init__(s, L, cache):
        s.L = L; s.cache = cache; s.halts = []; s.prob = []; s.ncont = 0; s.nseg = 0

    def sim(s, body, whole):
        k = (tuple(body), whole)
        if k not in s.cache:
            try: s.cache[k] = absround(list(body), whole)
            except AssertionError as e: s.cache[k] = ('ERR', str(e)[:300])
        return s.cache[k]

    def emit(s, outctx, toks, why):
        seq = list(outctx) + list(toks)
        if len(seq) >= N or (seq and seq[0] == '^' and seq[-1] == '$'): s.L.rec(seq, why)
        return s.L.key(seq)

    def run(s):
        start = (('^',), ('^',), ('^',), 'hat')
        seen = {start}; Q = [start]
        while Q:
            st = Q.pop()
            for nst in s.advance(*st):
                if nst not in seen: seen.add(nst); Q.append(nst)
        return len(seen)

    def hstart(s, pend, mode):
        """index in pend where H starts (a run boundary)"""
        if mode == 'hat': return 2 if len(pend) > 1 and isrun(pend[1]) else 1
        return 0

    def cands(s, pend, mode, upto):
        h0 = s.hstart(pend, mode)
        mid = {h0 + x for x in h_sepruns(pend[h0:])}
        lo = 2 if mode == 'hat' else 0
        return [j for j in range(lo, upto) if isrun(pend[j]) and j not in mid]

    def emit_pre(s, outctx, pend, j, mode):
        """Emit pend[:j]; in hat mode with the budget decremented.  Returns the possible output contexts."""
        if mode == 'hat':
            if len(pend) > 1 and isrun(pend[1]):
                ds = dec(pend[1])
                return [s.emit(('^',), ((d,) if d is not None else ()) + tuple(pend[2:j]), ('pass',))
                        for d in (ds if ds else [None])]
            return [s.emit(('^',), tuple(pend[1:j]), ('pass',))]
        return [s.emit(outctx, pend[:j], ('pass',))]

    def advance(s, okey, outctx, pend, mode):
        out = []
        for t in s.L.nexts(okey):
            p2 = pend + (t,); ok2 = s.L.key(list(okey) + [t])
            h0 = s.hstart(p2, mode)
            seps, ci = h_scan(p2[h0:])
            if ci is None:
                # emit up to the latest candidate run that is followed by at least one token
                cs = [j for j in s.cands(p2, mode, len(p2) - 1)]
                if cs and max(cs) > 0:
                    j = max(cs)
                    for oc in s.emit_pre(outctx, p2, j, mode):
                        out.append((ok2, oc, p2[j:], 'pass'))
                else:
                    if len(p2) > 30: s.prob.append(('pend', p2)); continue
                    out.append((ok2, outctx, p2, mode))
                continue
            ci += h0
            cs = s.cands(p2, mode, ci)
            if cs:
                j = max(cs)
                for oc in s.emit_pre(outctx, p2, j, mode):
                    out += s.segment(ok2, oc, p2[j:], False)
            else:
                if mode != 'hat': s.prob.append(('nocand', p2)); continue
                out += s.segment(ok2, ('^',), p2, True)
        return out

    def segment(s, okey, outctx, seg, hat):
        res = []
        stack = [(okey, tuple(seg))]
        while stack:
            ok, W = stack.pop()
            whole = W[-1] == '$'
            core = list(W[:-1] if whole else W)
            body = core[1:] if hat else [50] + SEPT + core
            r = s.sim(body, whole); s.nseg += 1
            if type(r) is tuple and r and r[0] == 'ERR': s.prob.append(('ERR', W, r[1])); continue
            if r == 'needA' and isrun(W[-1]) and not whole:
                r2 = s.sim(body + ST, True)
                xs = []; good = type(r2) is set and 'HALT' not in r2
                if good:
                    for x in r2:
                        x = list(x)
                        if x[-len(ST):] != STR: good = False; break
                        x = x[:-len(ST)]
                        if not hat:
                            if x[:4] != OSEP: good = False; break
                            x = x[4:]
                        if not x or not isrun(x[-1]): good = False; break
                        xs.append(x)
                if good:
                    s.ncont += 1
                    for x in xs:
                        if hat: oc = s.emit(('^',), x[:-1], ('seg', W))
                        else: oc = s.emit(outctx, x[:-1], ('seg', W))
                        res.append((ok, oc, (x[-1],), 'pass'))
                    continue
            if r in ('need', 'needA'):
                if whole or len(W) > MAXW: s.prob.append(('need', W)); continue
                for t in s.L.nexts(ok): stack.append((s.L.key(list(ok) + [t]), W + (t,)))
                continue
            fine = True; xs = []
            if 'HALT' in r: s.halts.append(W); continue
            for x in r:
                x = list(x)
                if not hat:
                    if x[:4] != OSEP: s.prob.append(('reach', W, x)); fine = False; break
                    x = x[4:]
                if not whole and (len(x) < 2 or x[-2:] != list(W[-2:])): fine = False; break
                xs.append(x)
            if not fine:
                if whole or len(W) > MAXW: s.prob.append(('tail', W)); continue
                for t in s.L.nexts(ok): stack.append((s.L.key(list(ok) + [t]), W + (t,)))
                continue
            oc0 = ('^',) if hat else outctx
            for x in xs:
                if whole: s.emit(oc0, x + ['$'], ('end', W)); continue
                def dfs(o, more, k):
                    if k == 0: s.emit(oc0, x + more, ('end', W)); return
                    for t in s.L.nexts(o):
                        if t == '$': s.emit(oc0, x + more + ['$'], ('end', W))
                        else: dfs(s.L.key(list(o) + [t]), more + [t], k - 1)
                dfs(ok, [], N - 2)
        return res

if __name__ == '__main__':
    R = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    L = Lang(); t0 = init(R); print('init', ' '.join(map(str, t0))[:300]); L.rec(t0, 'init')
    cache = {}; it = 0
    while True:
        it += 1; a = time.time(); L.new = 0
        rd = Round2(L, cache); ns = rd.run(); cut(L)
        print(f'iter {it}: {len(L.G)} grams (+{L.new}), {ns} states, {rd.nseg} segment sims, {rd.ncont} goes-on, '
              f'{len(rd.halts)} halts, {len(L.bad)} bad, {len(rd.prob)} problems, {time.time()-a:.0f}s', flush=True)
        if rd.halts: print('HALT', rd.halts[:3])
        if L.bad: print('BAD', L.bad[:3])
        if rd.prob: print('PROB', rd.prob[:3])
        if rd.halts or L.new == 0 or it > 400: break
    pickle.dump((L.G, L.par), open(f'clo4_N{N}_K{K}.pkl', 'wb'))
