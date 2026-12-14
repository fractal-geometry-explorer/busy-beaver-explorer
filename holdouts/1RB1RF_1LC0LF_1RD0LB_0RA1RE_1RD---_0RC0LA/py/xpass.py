"""Python twin of lean/XPass.lean (`xpass`), with the end-move families read from lean/ExcursionFam.lean, and a check
that it reproduces the macro model (`group_macro.py`) pass by pass.

usage: python3 xpass.py real F874.TXT K        (a B-right line of tmrun: run K passes from it)
       python3 xpass.py syn SEED N K           (N random overflow tapes, K passes each)
For every pass it computes xpass on (groups, old tape) and compares with the macro's next frame (old tapes compared
as cell words without trailing blanks).  It reports passes where xpass is undefined or differs."""
import os, re, sys, random, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import group_macro as G
from group_pass import cells_of
from bbtools.symtm import Blank, Rep, Halted

Z6 = [0, 1, 0, 0, 1, 0]
def B(s): return [1 if x.strip() == 'true' else 0 for x in s.strip('[]').split(',') if x.strip()]
def countZ(y):
    k = 0
    while y[6 * k:6 * k + 6] == Z6: k += 1
    return k, y[6 * k:]
def mfam(pre, post, y):
    if y[:len(pre)] != pre: return None
    k, t = countZ(y[len(pre):])
    if t[:len(post)] != post: return None
    return k, t[len(post):]
def mlit(pre, y):
    return y[len(pre):] if y[:len(pre)] == pre else None
def load_fams():
    txt = open(os.path.join(HERE, '..', 'lean', 'ExcursionFam.lean')).read()
    C, E = {}, {}
    for m in re.finditer(r"def (f\d\d) (\(out : List Grp\)|\(P : Nat\) \(r : List Grp\)) \(y : List Bool\) : Option \(List Grp × List Bool\) :=\n  match (.*?) with\n  \| (.*?) => (.*?)\n", txt):
        name, args, call, pat, res = m.groups()
        kindE = args.startswith('(P')
        p1 = 'P, ' in call
        call = call.replace('P, ', '')
        if call.startswith('mfam'):
            lists = re.findall(r"\[[^\]]*\]", call); pre, post = B(lists[0]), B(lists[1]); lit = False
        else:
            pre = B(re.findall(r"\[[^\]]*\]", call)[0]); post = None; lit = True
        blank = res.startswith('if rest.all')
        body = res[res.index('some (') + 6: res.rindex(')')]
        # split "GROUPS, TAIL [++ rest]" at the last top-level ", ["
        i = body.rindex(', [')
        gexpr, texpr = body[:i], body[i + 2:]
        tail = B(texpr.split(' ++ ')[0] if not blank else texpr.split(')')[0])
        def f(*a, pre=pre, post=post, lit=lit, blank=blank, gexpr=gexpr, tail=tail, kindE=kindE, p1=p1):
            if kindE: P, r, y = a
            else: out, y = a
            if lit:
                rest = mlit(pre, y); k = 0
                if rest is None: return None
            else:
                mm = mfam(pre, post, y)
                if mm is None: return None
                k, rest = mm
            if kindE and p1:
                if P == 0: return None
            if blank and any(rest): return None
            env = {'k': k}
            if kindE: env.update(P=P, Pp=P - 1, r=r)
            else: env.update(out=out)
            gs = eval(gexpr.replace("List.replicate k (2, 1)", "[(2,1)]*k").replace("P'", "Pp").replace("++", "+")
                      .replace(":: r", "] + r").replace("(P", "[(P", 1) if kindE else
                      gexpr.replace("List.replicate k (2, 1)", "[(2,1)]*k").replace("++", "+"), {}, env)
            return gs, tail + ([] if blank else rest)
        (E if kindE else C)[name] = f
    return C, E
FC, FE = load_fams()

def GLcells(gs, n):
    out = []
    for p, q in gs:
        out += [1, 1] * q + [1, 0] * p
        if len(out) >= n: break
    return out[:n] + [0] * max(0, n - len(out))
def altCount(y):
    if len(y) % 2 or any(y[2 * i:2 * i + 2] != [0, 1] for i in range(len(y) // 2)): return None
    return len(y) // 2
def newEnd(e, gs): return (3, gs) if e == 1 else (1, [(2, e - 1)] + gs)
def mEnd(e): return 2 if e == 1 else e + 1
def nC(out, y):
    j = altCount(y)
    if j is None: return None
    e, gs = newEnd(j + 1, out); return gs, [0, 1] * (e - 1)
def nE(P, r, y):
    j = altCount(y)
    if j is None: return None
    return [(P, mEnd(j + 1))] + r, []
def f12(out, y):
    if GLcells(out, 3) != [1, 1, 1]: return None
    rest = mlit([0, 0, 0, 1, 0, 0, 1, 0, 1], y)
    return None if rest is None else (out, [0, 1, 0, 1, 0, 1, 0, 1, 0] + rest)
ORDER_C = ['nC', 'f12'] + sorted(FC)
ORDER_E = ['nE'] + sorted(FE)
def xendC(out, y):
    for n in ORDER_C:
        f = nC if n == 'nC' else f12 if n == 'f12' else FC[n]
        r = f(out, y)
        if r is not None: return r
def xendE(P, r, y):
    for n in ORDER_E:
        f = nE if n == 'nE' else FE[n]
        x = f(P, r, y)
        if x is not None: return x
def cvw(g):
    p, q = g
    return [0, 1] * p + Z6 * (q // 3) if q % 3 == 0 else [0, 1] * p + [0] + Z6 * (q // 3) + [0, 1, 0]
def isPass(g): return G.isPass(g)
def turn(rest):
    if not rest: return ('E', 1, [])
    p, q = rest[0]
    if p >= 2 and q == 1: return ('E', p + 1, rest[1:])
    if p >= 2 and q >= 4 and q % 3 == 1: return ('C', [(2, 1)] * ((q - 4) // 3) + [(p + 1, 3)] + rest[1:])
    return None
def core(gs):
    i = 0
    while i < len(gs) and isPass(gs[i]): i += 1
    pre, rest = gs[:i], gs[i:]
    t = turn(rest)
    if t is None: return None
    if t[0] == 'C': return [x for g in pre for x in G.Rs(g)] + t[1]
    if not pre: return None
    return [x for g in pre[:-1] for x in G.Rs(g)] + G.MRs(pre[-1], t[1]) + t[2]
def xpass(gs, y):
    out = core(gs)
    if out is not None: return xendC(out, y)
    i = 0
    while i < len(gs) and isPass(gs[i]): i += 1
    pre, rest = gs[:i], gs[i:]
    t = turn(rest)
    if not pre and t is not None and t[0] == 'E': return xendE(t[1], t[2], y)
    if t is None and len(rest) == 1 and rest[0][0] == 1:
        q = rest[0][1]; cv = [c for g in reversed(pre) for c in cvw(g)]
        if q == 1: return [], [0, 0, 1, 0, 1] + cv + y
        if q >= 4 and q % 3 == 1: return [(1, 1)], Z6 * ((q - 4) // 3 + 1) + cv + y
    return None

def ycells(Y):
    out = []
    for x in Y:
        if isinstance(x, int): out.append(x)
        elif isinstance(x, Rep): out += [int(c) for c in x.word] * int(x.n.k)
        elif isinstance(x, Blank): break
    while out and out[-1] == 0: out.pop()
    return out
def strip(y):
    y = list(y)
    while y and y[-1] == 0: y.pop()
    return y

def check(gs, Y, K, stat, stopnormal=False):
    nov = 0
    for k in range(K):
        y = ycells(Y)
        xp = xpass(gs, y)
        r = G.core(gs)
        if r[0] == 'ok': ngs, nY, _ = G.end_transition(r[1], Y)
        elif r[0] == 'overflow':
            _, pre, g = r; ngs, nY, _ = G.overflow(pre, g, Y); nov += 1
        elif r[0] == 'Eend':
            _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
            ng, nY, _ = G.local(reading, 4, Y, ctxleft=len(rr) > 2); ngs = ng + rr[2:]
        else:
            stat['macro stuck'] += 1; return
        if xp is None: stat['xpass undefined'] += 1; print('UNDEFINED at pass', k, r[0], 'y head', ''.join(map(str, y[:40]))); return
        if list(xp[0]) != list(ngs) or strip(xp[1]) != ycells(nY):
            stat['differs'] += 1; print('DIFF at pass', k, r[0], xp[0][:4], ngs[:4], strip(xp[1])[:30], ycells(nY)[:30]); return
        stat['agree'] += 1
        if not G.is_normal(Y): stat['agree (excursion)'] += 1
        gs, Y = ngs, nY
        if stopnormal and nov and G.is_normal(Y) and k > 20: return

if __name__ == '__main__':
    stat = collections.Counter()
    if sys.argv[1] == 'real':
        e, gs = G.frame_from_tmrun_line(cells_of(open(sys.argv[2]).readline())); gs, Y = G.cs_from_bright(e, gs)
        check(gs, Y, int(sys.argv[3]), stat, True)
    else:
        OVF = [[(1, 4), (2, 5), (2, 3), (4, 3)], [(1, 4), (2, 6), (4, 3)], [(1, 4), (2, 6), (3, 5), (3, 6)], [(1, 4), (2, 5), (2, 3), (3, 5), (3, 3)]]
        rnd = random.Random(int(sys.argv[2])); DP = [(2, 2), (2, 3), (2, 5), (3, 5), (4, 3)]
        for t in range(int(sys.argv[3])):
            far = list(rnd.choice(OVF)); w = rnd.randint(0, 3)
            for i in range(rnd.randint(2, 12)):
                far.append(rnd.choice(DP)); far += [(2, 2)] * w; w = max(0, w * 2 + rnd.randint(-3, 2))
            try: check(list(reversed(far)), [Blank()], int(sys.argv[4]), stat)
            except Halted: stat['HALT'] += 1
    print(dict(stat))
