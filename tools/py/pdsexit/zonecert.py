"""A Lean certificate that a Zone simulator never answers `stuck` by a missing rule (`ZoneSafeCore.lean`).

From the pushdown runs of `zone.py` (one per zone, block word and tag) this builds one invariant on simulator
configurations: a finite map from keys (zone, state, block word, the far side's window and DFA state, the other
zone's window and DFA state) to states of one automaton over stack labels (cell, next-to-the-block, stop-DFA state
below).  `py_check` is the Lean check (`ZoneSafeCore.check`) in Python, written from the Lean definitions and not
from the pushdown code; `write` emits the data file.

    python3 zonecert.py 176107 --K 7 --lean DIR
"""
import argparse
import os
import sys
import textwrap
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pds  # noqa: E402
import zone  # noqa: E402

CELL = {'0': 0, '1': 1, '_': 2}


def wcode(window):
    """A window (nearest cell last, '_' beyond the list) as the base-3 number of Lean's `win` (nearest = digit 0)."""
    return sum(CELL[c] * 3 ** i for i, c in enumerate(reversed(window)))


def build(cfg, k):
    groups = []
    res = zone.analyse(cfg, k, collect=groups)
    assert not res['stuck'], res['stuck']
    eps = defaultdict(set)
    tr = defaultdict(set)
    keys = {}
    for gi, (z, blk, tag, rel) in enumerate(groups):
        def node(x, z=z, blk=blk, tag=tag, gi=gi):
            if isinstance(x, tuple) and x and x[0] == 'c':
                _, d, q = x
                if z == 'L':
                    hd, d2 = tag
                    key = (False, q, blk, wcode(d[0]), d[1], CELL[hd], wcode(d2), 0)
                else:
                    key = (True, q, blk, wcode(d), 0, 0, wcode(tag[0]), tag[1])
                keys[('k', key)] = key
                return ('k', key)
            if x == 'F':
                return 'F'
            return ('g', gi, x)
        for (p, g, q) in rel:
            P, Q = node(p), node(q)
            if g is None:
                eps[P].add(Q)
            elif g == 'W':
                tr[P].add(('W', Q))
            else:
                bit, mk, sb = g
                tr[P].add((CELL[bit] + 3 * int(mk) + 6 * (sb or 0), Q))
    memo = {}

    def ecl(x):
        if x in memo:
            return memo[x]
        S = {x}
        fr = [x]
        while fr:
            y = fr.pop()
            for w in eps.get(y, ()):
                if w not in S:
                    S.add(w)
                    fr.append(w)
        memo[x] = S
        return S

    def edges(x):
        return {(g, w) for y in ecl(x) for (g, w) in tr.get(y, ()) if g != 'W'}

    def isbot(x):
        return any(g == 'W' for y in ecl(x) for (g, w) in tr.get(y, ()))

    controls = sorted(keys, key=str)
    seen = set(controls)
    fr = list(controls)
    while fr:
        x = fr.pop()
        for (g, w) in edges(x):
            if w not in seen:
                seen.add(w)
                fr.append(w)
    states = sorted(seen, key=str)
    E = {x: frozenset(edges(x)) for x in states}
    Bt = {x: isbot(x) for x in states}
    cls = {x: (Bt[x],) for x in states}
    while True:
        sig = {x: (Bt[x], frozenset((g, cls[w]) for (g, w) in E[x])) for x in states}
        ids = {}
        new = {x: ids.setdefault(sig[x], len(ids)) for x in states}
        if len(set(new.values())) == len(set(cls.values())):
            cls = new
            break
        cls = new
    order = {}
    for x in states:
        order.setdefault(cls[x], len(order))
    adj = defaultdict(set)
    for x in states:
        for (g, w) in E[x]:
            adj[order[cls[x]]].add((g, order[cls[w]]))
    bots = sorted({order[cls[x]] for x in states if Bt[x]})
    table = defaultdict(set)
    for c in controls:
        table[keys[c]].add(order[cls[c]])
    return {'adj': {p: sorted(v) for p, v in adj.items()}, 'bot': bots, 'table': {k: sorted(v) for k, v in table.items()},
            'n': len(order), 'res': res}


class Check:
    """The Lean check, in Python (see ZoneSafeCore.lean for the meaning of each piece)."""

    def __init__(self, cfg, k, cert):
        self.cfg, self.K, self.c = cfg, k, cert
        self.P = 3 ** (k - 1)
        self.ALL2 = 3 ** k - 1
        far = pds.FarDFA(k, cfg['left_far'], lit=True)
        self.D = [(far.delta[(s, '0')], far.delta[(s, '1')]) for s in range(far.nstates)]
        self.S, self.s0, self.acc = cfg['stop_dfa']
        self.rules = pds.Machine(cfg['tm']).rules
        self.adj = cert['adj']
        self.bot = set(cert['bot'])
        self.table = cert['table']

    def dstep(self, T, s, c):
        return T[s][1] if c == 1 else T[s][0]

    def look(self, key):
        return self.table.get(key, [])

    def out(self, p):
        return self.adj.get(p, [])

    def sub(self, x, y):
        oy = set(self.out(y))
        return all(e in oy for e in self.out(x)) and (x not in self.bot or y in self.bot)

    def accepts(self, p, labs):
        S = {p}
        for a in labs:
            S = {w for y in S for (g, w) in self.out(y) if g == a}
        return bool(S & self.bot)

    def labs(self, cells):
        out = []
        for i, x in enumerate(cells):
            rest = cells[i + 1:]
            sb = self.s0
            for c in reversed(rest):
                sb = self.dstep(self.S, sb, c)
            out.append(x + 3 * (1 if not rest else 0) + 6 * sb)
        return out

    def pushD(self, w, s, c):
        top = w // self.P
        return (c + 3 * (w % self.P), s if top == 2 else self.dstep(self.D, s, top))

    def popD(self, w, s):
        if w // self.P == 2 or s == 0:
            return [(w % 3, w // 3 + self.P * 2, 0)]
        return [(w % 3, w // 3 + self.P * y, s2) for s2 in range(len(self.D)) for y in (0, 1)
                if self.dstep(self.D, s2, y) == s]

    def pushP(self, w, c):
        return c + 3 * (w % self.P)

    def popP(self, w):
        if w // self.P == 2:
            return [(w % 3, w // 3 + self.P * 2)]
        return [(w % 3, w // 3 + self.P * y) for y in (0, 1, 2)]

    def kcells(self, w):
        out = []
        for _ in range(self.K):
            if w % 3 == 2:
                return out, True
            out.append(w % 3)
            w //= 3
        return out, False

    def findA(self, rs, q, m, kc, f):
        for (rq, u, rw, v) in rs:
            if rq != q or rw != m:
                continue
            uu = [int(c) for c in u]
            if len(uu) <= len(kc):
                if kc[:len(uu)] == uu:
                    return ('yes', (rq, u, rw, v))
            elif not f and uu[:len(kc)] == kc:
                return ('unk', None)
        return ('no', None)

    def popsD(self, n, w, s):
        cur = {(w, s)}
        for _ in range(n):
            cur = {(w2, s2) for (w1, s1) in cur for (h, w2, s2) in self.popD(w1, s1)}
        return cur

    def popsP(self, n, h, w):
        cur = {(h, w)}
        for _ in range(n):
            cur = {pair for (h1, w1) in cur for pair in self.popP(w1)}
        return cur

    def stopA(self, key, lab):
        z, q, m, wf, sf, ht, wt, st = key
        bit, sb = lab % 3, lab // 6
        return (not z and q == 'D' and m == '1111' and wf == self.ALL2 and sf == 0
                and self.dstep(self.S, sb, bit) in self.acc)

    def entry(self, key, p):
        """All obligations of one (key, p)."""
        z, q, m, wf, sf, ht, wt, st = key
        bad = []
        rr, rl = self.cfg['rulesR'], self.cfg['rulesL']
        if not z and p in self.bot:  # left zone, head on the block: a rightward crossing must apply
            kc, f = self.kcells(wf)
            kind, r = self.findA(rr, q, m, kc, f)
            if kind != 'yes':
                return [('L-cross', key, p)]
            _, u, w, v = r
            stack = self.labs([ht] + [int(c) for c in u])
            for (w2, s2) in self.popsD(len(u), wf, sf):
                k2 = (True, q, v, wt, 0, 0, w2, s2)
                if not any(self.accepts(p2, stack) for p2 in self.look(k2)):
                    bad.append(('L-cross-target', key, p, k2))
        for (lab, y) in self.out(p):
            bit, mk, sb = lab % 3, (lab // 3) % 2, lab // 6
            if not z:
                if self.stopA(key, lab):
                    continue
                r = self.rules.get((q, '1' if bit == 1 else '0'))
                if r is None:
                    continue
                w, mv, q2 = r
                w = int(w)
                if mv == 'R':
                    w2, s2 = self.pushD(wf, sf, w)
                    k2 = (False, q2, m, w2, s2, ht, wt, st)
                    if not any(self.sub(y, p2) for p2 in self.look(k2)):
                        bad.append(('L-R', key, p, lab))
                else:
                    for (h, w2, s2) in self.popD(wf, sf):
                        h2 = 0 if h == 2 else h
                        k2 = (False, q2, m, w2, s2, ht, wt, st)
                        lw = w + 3 * mk + 6 * sb
                        lh = h2 + 6 * self.dstep(self.S, sb, w)
                        if not any((lh, y2) in self.out(p2) and (lw, y) in self.out(y2)
                                   for p2 in self.look(k2) for (g, y2) in self.out(p2) if g == lh):
                            bad.append(('L-L', key, p, lab))
            else:
                plain = True
                if mk == 1:
                    if bit == 2:
                        kc, f = [], True
                    else:
                        kc, f = self.kcells(wf)
                        kc = [bit] + kc
                    kind, r = self.findA(rl, q, m, kc, f)
                    if kind == 'unk':
                        bad.append(('R-unk', key, p, lab))
                        continue
                    if kind == 'yes':
                        plain = False
                        _, u, rw, v = r
                        stack = self.labs([int(c) for c in u])
                        for (h2, w2) in self.popsP(len(u), bit, wf):
                            k2 = (False, q, v, wt, st, h2, w2, 0)
                            if not any(self.accepts(p2, stack) for p2 in self.look(k2)):
                                bad.append(('R-cross-target', key, p, k2))
                if plain:
                    r = self.rules.get((q, '1' if bit == 1 else '0'))
                    if r is None:
                        continue
                    w, mv, q2 = r
                    w = int(w)
                    if mv == 'R':
                        for (h, w2) in self.popP(wf):
                            k2 = (True, q2, m, w2, 0, ht, wt, st)
                            lw = w + 3 * mk + 6 * sb
                            lh = h + 6 * self.dstep(self.S, sb, w)
                            if not any((lw, y) in self.out(y2)
                                       for p2 in self.look(k2) for (g, y2) in self.out(p2) if g == lh):
                                bad.append(('R-R', key, p, lab))
                    else:
                        if mk == 1:
                            bad.append(('R-stuck', key, p, lab))
                            continue
                        k2 = (True, q2, m, self.pushP(wf, w), 0, ht, wt, st)
                        if not any(self.sub(y, p2) for p2 in self.look(k2)):
                            bad.append(('R-L', key, p, lab))
        return bad

    def all(self):
        bad = []
        n = 0
        for key, ps in self.table.items():
            for p in ps:
                n += 1
                bad += self.entry(key, p)
        return n, bad

    def starts(self, c, tails):
        """ini c T for the given tails (a list of 0/1 strings): L zone, a = [], b = the 14 cells, m = 0111, A,
        o = 0111 0 1^c T."""
        b = [int(x) for x in zone.W('0110110111 0111')]
        o = [0, 1, 1, 1, 0] + [1] * c
        bad = []
        for T in tails:
            oo = o + [int(x) for x in T]
            otail = oo[1:]
            w = sum((otail[i] if i < len(otail) else 2) * 3 ** i for i in range(self.K))
            key = (False, 'A', '0111', self.ALL2, 0, oo[0], w, 0)
            if not any(self.accepts(p, self.labs(b)) for p in self.look(key)):
                bad.append((c, T))
        return bad


QN = {q: i for i, q in enumerate('ABCDEF')}


def kcode(k, key):
    z, q, m, wf, sf, ht, wt, st = key
    mc = 1
    for b in reversed(m):
        mc = 2 * mc + int(b)
    return wf + 3 ** k * (wt + 3 ** k * (sf + 97 * (st + 97 * (ht + 3 * (2 * QN[q] + int(z) + 64 * mc)))))


def lbool(m):
    return '[' + ', '.join('true' if c == '1' else 'false' for c in m) + ']'


def ntree(items, leafname, defs, leaf=48):
    """A balanced NT literal over sorted (code, text) items; subtrees of at most `leaf` items become defs."""
    def go(lo, hi, top):
        if lo >= hi:
            return '.leaf'
        if hi - lo <= leaf and top:
            name = f'{leafname}{len(defs)}'
            defs.append(f'def {name} : NT (List (Key St × List Nat)) :=\n  {go(lo, hi, False)}\n')
            return name
        mid = (lo + hi) // 2
        k, v = items[mid]
        return f'(.node {go(lo, mid, top)} {k} {v}\n    {go(mid + 1, hi, top)})'
    return go(0, len(items), True)


def write(cfg, k, cert, outdir, ns='ZoneCert', chunk=100, machine_ns='H176107', imp=('ZoneSafeStep', 'Reduction')):
    ch = Check(cfg, k, cert)
    n, bad = ch.all()
    if bad:
        raise RuntimeError(f'check failed: {bad[:5]}')
    assert all(s < 97 for (_, _, _, _, s, _, _, t) in cert['table'] for s in (s, t))
    assert len(ch.D) < 97
    buckets = defaultdict(list)
    for key, ps in cert['table'].items():
        z, q, m, wf, sf, ht, wt, st = key
        kl = f"(⟨{'true' if z else 'false'}, .{q}, {lbool(m)}, {wf}, {sf}, {ht}, {wt}, {st}⟩, [{', '.join(map(str, ps))}])"
        buckets[kcode(k, key)].append(kl)
    items = sorted((c, '[' + ', '.join(v) + ']') for c, v in buckets.items())
    tdefs = []
    troot = ntree(items, 'tpart', tdefs)
    adj = cert['adj']
    aitems = sorted((p, '[' + ', '.join(f'({g}, {w})' for g, w in v) + ']') for p, v in adj.items())

    def atree(lo, hi):
        if lo >= hi:
            return '.leaf'
        mid = (lo + hi) // 2
        p, v = aitems[mid]
        return f'(.node {atree(lo, mid)} {p} {v}\n    {atree(mid + 1, hi)})'
    S, s0, acc = ch.S, ch.s0, ch.acc
    assert acc == {6} or len(acc) == 1
    accs = next(iter(acc))
    stops = cfg['stops']
    assert stops == [('L', '1111', 'D', 'empty')], stops
    nb = len(items)
    nch = (nb + chunk - 1) // chunk
    args = f'trans rulesR rulesL {k} zD zS {s0} qn zA zT stopA'
    chunks, tails = [], []
    for i in range(nch):
        lo = i * chunk
        part = f'((zT.toList.drop {lo}).take {chunk})' if i < nch - 1 else f'(zT.toList.drop {lo})'
        chunks.append(f'set_option maxRecDepth 100000 in\ntheorem chk{i} : {part}.all C = true := by decide +kernel\n')
    last = (nch - 1) * chunk
    tails.append(f'theorem tail{nch - 1} : (zT.toList.drop {last}).all C = true := chk{nch - 1}\n')
    for i in range(nch - 2, -1, -1):
        lo = i * chunk
        tails.append(f'theorem tail{i} : (zT.toList.drop {lo}).all C = true :=\n'
                     f'  all_split C {chunk} _ chk{i} (by simpa [List.drop_drop] using tail{i + 1})\n')
    pairs = lambda T: '[' + ', '.join(f'({a}, {b})' for a, b in T) + ']'  # noqa: E731
    imports = '\n'.join(f'import {x}' for x in imp)
    src = f"""{imports}

/-!
# Zone certificate data (generated by `tools/py/pdsexit/zonecert.py`; do not edit by hand)

Machine {cfg['tm']}, K = {k}.  Automaton on stack labels: {cert['n']} states,
{sum(len(v) for v in adj.values())} edges; {len(cert['table'])} keys in {nb} buckets.  `cert_check` is
`ZoneSafeCore.check`, evaluated by the kernel in {nch} chunks.
-/

namespace {machine_ns}
namespace {ns}

open TM TM.Zone TM.Zone.Safe

def qn : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- The far DFA (read from the end of the list inward; state 0 = the end). -/
def zD : List (Nat × Nat) := {pairs(ch.D)}

/-- The stop DFA on stack cells, read from the block up, from state {s0}; state {accs} = decode's head word then ones. -/
def zS : List (Nat × Nat) := {pairs(S)}

/-- The stop predicate: left zone, state D, block 1111, nothing left of the head, and the stack accepted by `zS`. -/
def stopA (k : Key St) (lab : Nat) : Bool :=
  !k.z && decide (k.q = .D) && decide (k.m = [true, true, true, true]) && decide (k.wf = 3 ^ {k} - 1) &&
    decide (k.sf = 0) && decide (dstep zS (lab / 6) (lab % 3) = {accs})

def zA : SA := ⟨{atree(0, len(aitems))},
  [{', '.join(map(str, cert['bot']))}]⟩

{chr(10).join(tdefs)}
def zT : NT (List (Key St × List Nat)) :=
  {troot}

/-- The check of one bucket. -/
abbrev C := fun (x : Nat × List (Key St × List Nat)) =>
  x.2.all fun e => e.2.all fun p => entryOK {args} e.1 p

{chr(10).join(chunks)}
{chr(10).join(tails)}
theorem cert_check : check {args} = true := tail0

end {ns}
end {machine_ns}
"""
    os.makedirs(outdir, exist_ok=True)
    path = os.path.join(outdir, ns + '.lean')
    open(path, 'w').write(src)
    return {'file': path, 'buckets': nb, 'chunks': nch}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('machine')
    ap.add_argument('--K', type=int, default=7)
    ap.add_argument('--lean', default=None)
    ap.add_argument('--chunk', type=int, default=100)
    a = ap.parse_args()
    cfg = zone.CONFIGS[a.machine]
    cert = build(cfg, a.K)
    ch = Check(cfg, a.K, cert)
    n, bad = ch.all()
    print(f"automaton {cert['n']} states, {sum(len(v) for v in cert['adj'].values())} edges, "
          f"{len(cert['table'])} keys, {n} (key, state) entries; check failures: {len(bad)}")
    for b in bad[:10]:
        print('  ', b)
    import itertools
    tails = [''.join(t) for n_ in range(a.K) for t in itertools.product('01', repeat=n_)]
    sb = [x for c in (1, 2, 3) for x in ch.starts(c, tails)]
    print('start failures:', len(sb), sb[:5])
    if a.lean:
        print(write(cfg, a.K, cert, a.lean, chunk=a.chunk))


if __name__ == '__main__':
    main()
