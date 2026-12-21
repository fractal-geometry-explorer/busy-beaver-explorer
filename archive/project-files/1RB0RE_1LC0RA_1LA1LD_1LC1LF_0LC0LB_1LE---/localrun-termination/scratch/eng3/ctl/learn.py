"""Learn a left-word DFA from sampled runs (k-tails merge of the prefix tree), then run exact post* with it.

python3 learn.py K NSAMPLES MAXBLOCKS
"""
import sys, random
from collections import defaultdict
from sample import run
import pds


def collect(nsamples, maxblocks, seed=1):
    random.seed(seed)
    words = set()
    def cb(tape, pos, q):
        words.add(''.join(map(str, tape[:pos])))
    for it in range(nsamples):
        T = [random.choice([0, 1, 1, 2, 2, 3, 4, 5, 6]) for _ in range(random.randint(0, maxblocks))]
        run(T, cb)
    return words


def ktails(words, k):
    # prefix tree: all prefixes of 'W'+w are nodes
    nodes = set()
    for w in words:
        s = 'W' + w
        for i in range(1, len(s) + 1):
            nodes.add(s[:i])
    def fut(p):
        out = []
        for n in nodes:
            if n.startswith(p) and len(n) - len(p) <= k:
                out.append(n[len(p):])
        return frozenset(out)
    # compute futures efficiently: children map
    children = defaultdict(list)
    for n in nodes:
        if len(n) > 1:
            children[n[:-1]].append(n)
    memo = {}
    def fut2(p, depth):
        key = (p, depth)
        if key in memo:
            return memo[key]
        res = {''}
        if depth > 0:
            for c in children.get(p, []):
                for f in fut2(c, depth - 1):
                    res.add(c[-1] + f)
        memo[key] = frozenset(res)
        return memo[key]
    cls = {}
    ids = {}
    for n in sorted(nodes, key=len):
        f = fut2(n, k)
        if f not in ids:
            ids[f] = len(ids)
        cls[n] = ids[f]
    delta = defaultdict(set)
    for n in nodes:
        for c in children.get(n, []):
            delta[(cls[n], c[-1])].add(cls[c])
    conflicts = sum(len(v) > 1 for v in delta.values())
    return cls['W'], delta, len(ids), conflicts


class LearnedDFA:
    def __init__(self, start, delta):
        self.start = start
        self.delta_ = delta
        self.preimg = defaultdict(list)
        for (d, a), d2s in delta.items():
            for d2 in d2s:
                self.preimg[d2].append((d, a))
        self.violations = set()

    def delta(self, d, a):
        if d == ("dead",):
            return [d]
        r = self.delta_.get((d, a))
        if r is None:
            self.violations.add((d, a))
            return [('dead',)]
        return sorted(r)

    def pre(self, d):
        if d == ('dead',):
            return [(('dead',), '0'), (('dead',), '1')]
        out = list(self.preimg.get(d, []))
        if d == self.start:
            out.append((None, 'W'))
        return out


def main():
    k, ns, mb = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    words = collect(ns, mb)
    st, delta, nst, conf = ktails(words, k)
    print(f'words={len(words)} states={nst} conflicts(nondet)={conf}', flush=True)
    if conf:
        # determinize by subset construction would be needed; report and stop
        pass
    # subset construction
    start = frozenset([st])
    dd = {}
    todo = [start]
    seen = {start}
    while todo:
        S = todo.pop()
        for a in '01':
            T = frozenset(x for s_ in S for x in delta.get((s_, a), ()))
            if T:
                dd[(S, a)] = {T}
                if T not in seen:
                    seen.add(T); todo.append(T)
    print('det states', len(seen))
    # representative words for det states (shortest), then complete by longest-common-suffix match
    sw = {start: ''}
    fr = [start]
    while fr:
        nf = []
        for S in fr:
            for a in '01':
                if (S, a) in dd:
                    T = next(iter(dd[(S, a)]))
                    if T not in sw:
                        sw[T] = sw[S] + a; nf.append(T)
        fr = nf
    allw = {}
    for S, w in sw.items():
        allw[w] = S
    # all sample words with their det state
    for w in words:
        S = start
        ok = True
        for a in w:
            if (S, a) not in dd:
                ok = False; break
            S = next(iter(dd[(S, a)]))
        if ok:
            allw[w] = S
    def lcs(x, y):
        n = 0
        while n < len(x) and n < len(y) and x[-1 - n] == y[-1 - n]:
            n += 1
        return n if n < len(x) or n < len(y) else n + 1000
    added = 0
    for S in list(seen):
        for a in '01':
            if (S, a) not in dd:
                target = sw[S] + a
                best = max(allw.items(), key=lambda kv: (lcs(('W' + kv[0])[-40:], ('W' + target)[-40:]), -len(kv[0])))
                dd[(S, a)] = {best[1]}
                added += 1
    print('completed transitions', added)
    dfa = LearnedDFA(start, dd)
    ds = [start]
    for a in '01010101':
        ds = list(set(x for d in ds for x in dfa.delta(d, a)))
    auto = [('S', '1', 'i1'), ('i1', '1', 'i2'), ('i2', '$', 'F'), ('i2', '0', 'i3'),
            ('i3', '0', 'i3'), ('i3', '1', 'i3'), ('i3', '$', 'F')]
    rel, exits, halts = pds.poststar(dfa, ds, 'B', auto)
    print('rel', len(rel), 'exits', {q: len(v) for q, v in exits.items()}, 'halt', bool(halts),
          'violations', len(dfa.violations))
    # shortest words
    sw = {start: ''}
    fr = [start]
    while fr:
        nf = []
        for S in fr:
            for a in '01':
                if (S, a) in dd:
                    T = next(iter(dd[(S, a)]))
                    if T not in sw:
                        sw[T] = sw[S] + a; nf.append(T)
        fr = nf
    for (d_, a) in sorted(dfa.violations, key=lambda x: len(sw.get(x[0], 'x'*999))):
        print('  violation: left word', sw.get(d_), '+', a)


if __name__ == '__main__':
    main()
