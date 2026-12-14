"""Collision kinds far past 1.6e18, each as a Lean lemma: write lean/Kinds.lean.

    python3 holdouts/<M>/py/gen_kinds.py [STEPS_EXP] [--no-lean]     (default 74: the run to 1.7e74 steps, 3 min)

Runs `block_sim.py`'s accelerated exact run with the instrumented bounce of `collision_census.py`.  Every segment of
a bounce that is run cell by cell (between two applications of the mover lemmas `left_all`, `right_gen`, `rm1`, or
from/to the right end) is recorded with the stack items around the head when it starts.  A segment's *pattern* is
its token sequence (repeats written once with `*`) together with the items it may read: single cells exactly, runs
of pairs as `n` with the count exact below CAP and `CAP+` above, and the gaps of the movers it opens the same way.

For the first occurrence of each pattern the items become a symbolic configuration (each count `x + k`, k the least
count the run needs; a count the run must know exactly is fixed), everything beyond them a context, and
`bbtools.symtm` runs it to the next lemma point and writes the proof.  Every later occurrence of the same pattern is
an instance of that lemma if the needed offsets and fixed counts are below CAP (checked; otherwise reported).
"""
import sys, os, collections, time, re
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "../../../tools/py"))
import block_sim as bs
import collision_census as cc
from block_sim import isM, E_, D_, F_
from bbtools.symtm import Config, Rep, Ctx, Blank, Lin, run, prove, rules_file, NeedSplit, Halted, TouchContext
from bbtools.machine import Machine

MACH = Machine.parse(bs.MACH)
CAP = 8
PAT = collections.OrderedDict()      # pattern key -> [count, first bounce, first step, snapshot]
SNAP = [None]

def sitem(t, side):
    """a stack item as a hashable snapshot entry"""
    if isinstance(t, tuple):
        q = t[1]
        if side == 'L':
            gs = []
            for g in q.it():
                gs.append(int(g))
                if len(gs) >= 4: break
        else:
            gs = list(q.gaps())[-4:][::-1] if q.size() <= 64 else [int(x) for x in _lastk(q, 4)]
        return (t[0], tuple(gs), q.size())
    if isinstance(t, int) and not isinstance(t, bool) and t not in ('0', '1'):
        return ('r', int(t))
    return t

def _lastk(q, k):
    out = []
    for pat, c in reversed(q.R):
        for g in reversed(pat * min(c, k)):
            out.append(g)
            if len(out) >= k: return out
    return out

def snapshot(L, R, s):
    Ls = []
    for t in reversed(L):
        Ls.append(sitem(t, 'L'))
        if isinstance(t, tuple) or len(Ls) > 40: break
    Rs = []
    for t in reversed(R):
        Rs.append(sitem(t, 'R'))
        if isinstance(t, tuple) or len(Rs) > 40: break
    return (tuple(reversed(Ls)), s, tuple(Rs))     # L bottom..top, R top..bottom

def cap(x): return x if x < CAP else CAP

def akey(snap):
    def a(e):
        if isinstance(e, tuple):
            if e[0] == 'r': return ('r', cap(e[1]))
            return (e[0], tuple(cap(g) for g in e[1]), min(e[2], 4))
        return e
    Ls, s, Rs = snap
    return (tuple(a(e) for e in Ls), s, tuple(a(e) for e in Rs))

# hook the census: snapshot at the start of each segment, pattern at its end
_note = cc.note
def note(tok, L, R):
    if not cc.SEG: SNAP[0] = PEND[0]
    _note(tok, L, R)
PEND = [None]
_flush = cc.flush
def flush(lemma):
    if cc.SEG:
        k = (cc.compress(cc.SEG), akey(SNAP[0]))
        if k not in PAT: PAT[k] = [0, cc.CUR['b'], cc.CUR['step'], SNAP[0]]
        PAT[k][0] += 1
    _flush(lemma)
cc.note = note; cc.flush = flush
cc.print = lambda *a, **k: None

# the census bounce calls note() after popping; take the snapshot before every move instead
_orig_bounce = cc.bounce
def bounce(Y):
    return _orig_bounce(Y)
import types
src = open(os.path.join(HERE, 'collision_census.py')).read()
# re-execute the instrumented bounce with a snapshot hook at the top of the loop
code = src[src.index('def bounce(Y):'):src.index('bs.bounce = bounce')]
code = code.replace("        rt = R[-1]\n", "        rt = R[-1]\n        if not cc.SEG: PEND[0] = snapshot(L, R, s)\n", 1)
g = dict(cc.__dict__); g.update(cc=cc, PEND=PEND, snapshot=snapshot, note=note, flush=flush)
exec(code, g)
bs.bounce = g['bounce']

# ---------------------------------------------------------------- symbolic generalisation
def build(snap, dL, dR, expL, expR, offs, fixed):
    """symbolic configuration of a snapshot: the top dL items on the left and dR on the right (beyond them an
    unknown tape X / Y), with expL / expR movers of a block written out (beyond them the block, L / R)"""
    Ls, s, Rs = snap; vals = {}
    def num(v, nm):
        vals[nm] = v
        return Lin(v) if nm in fixed else Lin(nm) + offs.get(nm, 1)
    n = len(Ls); Lsel = Ls[max(0, n - dL):]
    left = [] if (dL >= n and Ls[0] == 'B') or (dL >= n and isinstance(Ls[0], tuple) and Ls[0][0] == 'M') else [Ctx('X')]
    for j0, e in enumerate(Lsel):
        j = n - len(Lsel) + j0
        if e == 'B': left.append(Blank())
        elif e in ('0', '1'): left.append(int(e))
        elif e[0] == 'r': left.append(Rep((0, 1), num(e[1], 'a%d' % (n - 1 - j))))
        else:                                   # a block of movers at rest, the rightmost gap first
            if expL > len(e[1]) and e[2] > len(e[1]): return None
            gs = e[1][:expL]
            if expL < e[2]: left.append(Ctx('L'))
            else: left.append(Blank()) if False else None
            for i in range(len(gs) - 1, -1, -1):
                left.extend([0, 0, 1, 1, 0]); left.append(Rep((0, 1), num(gs[i], 'm%d' % i)))
    left = [x for x in left if x is not None]
    if not left or not isinstance(left[0], (Ctx, Blank)): left.insert(0, Ctx('X'))
    right = []
    for j, e in enumerate(Rs[:dR]):
        if e == 'B': right.append(Blank())
        elif e in ('0', '1'): right.append(int(e))
        elif e[0] == 'r': right.append(Rep((1, 0), num(e[1], 'b%d' % j)))
        else:                                   # swept movers, the nearest first: 0 1 0 1 (10)^g 1
            if expR > len(e[1]) and e[2] > len(e[1]): return None
            for i, gg in enumerate(e[1][:expR]):
                right.extend([0, 1, 0, 1]); right.append(Rep((1, 0), num(gg, 'w%d' % i))); right.append(1)
            if expR < e[2]: right.append(Ctx('R'))
    if not right or not isinstance(right[-1], (Ctx, Blank)): right.append(Ctx('Y'))
    return Config(left, s, right), vals

def stop(c):
    if c.steps.is_zero(): return False
    if c.state == E_ and len(c.right) == 1 and isinstance(c.right[0], Blank): return True        # the right end
    if c.state == E_ and c.left and c.left[-1] == Ctx('L') and c.right and (c.right[0] == 0 or isinstance(c.right[0], Blank)):
        return True                                                                           # left_all
    if c.state in (D_, F_) and c.right[0] == Ctx('R'): return True                            # right_gen
    return False

def generalise(snap):
    Ls, s, Rs = snap
    dL, dR, expL, expR = 1, 1, 0, 0; offs = {}; fixed = set()
    for _ in range(600):
        r = build(snap, dL, dR, expL, expR, offs, fixed)
        if r is None: return None, 'needs more movers than the snapshot holds'
        cfg, vals = r
        try:
            fin = run(MACH, cfg.copy(), stop, max_moves=20000, rotate=True)
        except NeedSplit as e:
            nm = re.findall(r'[abmw]\d+', str(e))[0]
            if vals[nm] > offs.get(nm, 1): offs[nm] = offs.get(nm, 1) + 1
            else: fixed.add(nm)
            continue
        except TouchContext as e:
            w = str(e)
            if w == 'X':
                if dL >= len(Ls): return None, 'touches below the snapshot'
                dL += 1
            elif w == 'Y':
                if dR >= len(Rs): return None, 'touches beyond the snapshot'
                dR += 1
            elif w == 'L': expL += 1
            elif w == 'R': expR += 1
            else: return None, 'touch %s' % w
            if expL > 6 or expR > 6: return None, 'opens too many movers'
            continue
        except Halted as e:
            return None, 'HALTS: %s' % e
        except RuntimeError as e:
            return None, str(e)[:200]
        bad = [n for n in fixed if vals[n] >= CAP] + [n for n in vals if n not in fixed and offs.get(n, 1) > CAP]
        return (cfg, fin, vals, offs, fixed, bad), None
    return None, 'no convergence'

def canon_ctx(c):
    """contexts renamed L (left) and R (right): which one stood for a block does not matter in the lemma"""
    f = lambda t, nm: Ctx(nm) if isinstance(t, Ctx) else t
    return Config([f(t, 'L') for t in c.left], c.state, [f(t, 'R') for t in c.right], c.steps)

def main():
    exp = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 74
    lean = '--no-lean' not in sys.argv
    ms, Y, steps = bs._exact_start()
    i = 0; t0 = time.time()
    while steps < 10 ** exp:
        cc.CUR['b'] = i; cc.CUR['step'] = steps
        ds, db = bs.advance(Y); i += db; steps += ds
    print('run: bounce %d step %.4e, %d kinds, %d patterns (%.0fs)' % (i, steps, len(cc.KINDS), len(PAT), time.time() - t0))
    lemmas = collections.OrderedDict(); fails = []
    for k, (cnt, b, st, snap) in PAT.items():
        r, why = generalise(snap)
        if r is None: fails.append((k, cnt, st, why)); continue
        cfg, fin, vals, offs, fixed, bad = r
        cfg, fin = canon_ctx(cfg), canon_ctx(fin)
        sk = (str(cfg), str(fin))
        if sk not in lemmas: lemmas[sk] = [cfg, fin, 0, st, [], bad, []]
        lemmas[sk][2] += cnt; lemmas[sk][4].append(k[0]); lemmas[sk][6].append(cnt)
        lemmas[sk][3] = min(lemmas[sk][3], st)
    print('%d patterns -> %d lemmas, %d not generalised' % (len(PAT), len(lemmas), len(fails)))
    for k, cnt, st, why in fails: print('  FAIL %s (%d times, first %.3e): %s' % (k[0][:120], cnt, st, why))
    nbad = sum(1 for v in lemmas.values() if v[5])
    print('lemmas whose offsets or fixed counts reach CAP=%d: %d' % (CAP, nbad))
    for j, (sk, v) in enumerate(lemmas.items()):
        print('%3d %10d first %.3e  %s  ->  %s  %s' % (j + 1, v[2], v[3], v[0], v[1], ('BAD ' + str(v[5])) if v[5] else ''))
    if not lean: return
    ths = []
    for j, (sk, v) in enumerate(lemmas.items()):
        cfg, fin, cnt, st = v[:4]
        doc = ('Kind %d (%d time%s to step 1e%d, first at step %.3g; segments %s): `%s` becomes `%s`.'
               % (j + 1, cnt, '' if cnt == 1 else 's', exp, st, '; '.join(sorted(set(v[4])))[:300].replace('`', ''), cfg, fin))
        txt, _ = prove(MACH, 'kind%d' % (j + 1), cfg, fin, doc=doc, rotate=True, count_first=True, max_seg=400, max_moves=20000)
        ths.append(txt)
    note = ('Every segment run cell by cell, between two applications of the mover lemmas, in the accelerated exact run '
            'of `py/block_sim.py` to step 1e%d (%d patterns), as a lemma with its counts as variables; written by `py/gen_kinds.py`.' % (exp, len(PAT)))
    open(os.path.join(HERE, '../lean/Kinds.lean'), 'w').write(rules_file('Machine', 'H71372', ths, note))
    print('wrote lean/Kinds.lean: %d lemmas' % len(ths))

if __name__ == '__main__':
    main()
