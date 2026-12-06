"""closure.py plus the leaf-versus-block order bit, as an assumption (an oracle), not yet a proof.

The only halts closure.py finds come from a leaf countdown on a block of ones
    ... 0 0 1 (10)^a {0 0 | 1} (10)^b E> 1 0 (1)^n ...
in which the abstraction lets the block run out before the leaf's counter a does (the leaf then dies leaving a block of
one or two ones, and a later leaf meets `1 0 1 0 0 1` and halts). The bit is the claim

    BIT:  when a leaf on a block reaches a = 0 (`0 0 1 {0 0 | 1} (10)^b E> 1 0 1^n`), n >= KEEP   (KEEP = 5)

It holds at every checkpoint of the real run to 10^14 steps (the seeds; the script reports how many seeds the bit rules out: 0).
This script uses it as an assumption: an abstract config with a = 0 and an exact block n < KEEP is dropped, and one
with a large block gets the block's lower bound raised to KEEP ones. Then it asks whether the rest closes.
Result (README, "The order bit"): no halt in 1 million configurations, but no closure either.

usage: SEED=1e9 MOD=3 KEEP=5 python3 closure_bit.py N RAD T MAXPROC
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import closure as C

KEEP = int(os.environ.get('KEEP', '5'))

def enc(items):
    out = []
    for it in items:
        if it == '$': out.append('$'); continue
        if it[0] == 's': out.append(it[1]); continue
        w, c = it
        out.append(w * c if isinstance(c, int) else '<%s:%d>' % (w, c[1]))
    return ''.join(out)

LEAF = re.compile(r'001((?:10)*)(<10:\d+>)?((?:10)*)(?:00|1)(?:(?:10)*(?:<10:\d+>)?(?:10)*)$')
BLOCK = re.compile(r'^10(1*)(<11:\d+>)?(1*)')

def leaf_block(L, R):
    """-> (a, n) with a / n an int or None for large, or None if not the shape"""
    mL = LEAF.search(enc(L[-6:])); mR = BLOCK.match(enc(R[:4]))
    if not mL or not mR: return None
    a = None if mL.group(2) else (len(mL.group(1)) + len(mL.group(3))) // 2
    n = None if mR.group(2) else len(mR.group(1))
    return a, n

def refine(cfg):
    """apply BIT at a leaf's death (counter a = 0 on a block): None if ruled out, else the config with the block's
    lower bound raised so that it has at least KEEP ones"""
    L, q, R = cfg
    if q != 4: return cfg
    lb = leaf_block(L, R)
    if lb is None or lb[0] != 0: return cfg
    n = lb[1]
    if n is not None: return cfg if n >= KEEP else None
    mR = BLOCK.match(enc(R[:4]))
    extra = len(mR.group(1)) + len(mR.group(3))
    for i, it in enumerate(R[:4]):
        if it != '$' and it[0] == '11' and not isinstance(it[1], int):
            m = it[1][1]
            while 2 * m + extra < KEEP: m += C.P[0]
            if m == it[1][1]: return cfg
            return (L, q, R[:i] + (('11', C.ge(m)),) + R[i + 1:])
    raise AssertionError(C.show_cfg(*cfg))

def ruled_out(cfg): return refine(cfg) is None

class BitSearch(C.Search):
    pruned = 0; raised = 0
    def process(self, cfg):
        r = refine(cfg)
        if r is None: self.pruned += 1; return
        if r != cfg: self.raised += 1; self.add(r); return
        return C.Search.process(self, cfg)

if __name__ == '__main__':
    n, rad, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    C.P[0] = int(os.environ.get('MOD', '3'))
    S = BitSearch(n, rad, T)
    S.add((('$',), 0, ('$',)))
    gl, gr = C.seed_from_run(S, float(os.environ.get('SEED', '1e9')))
    bad = [c for c in S.queue if ruled_out(c)]
    print('seeded: configs %d grams %d/%d; seeds the bit rules out: %d' % (len(S.queue), len(gl), len(gr), len(bad)))
    for c in bad[:5]: print('  SEED RULED OUT', C.show_cfg(*c)[:300])
    S.grams['L'] |= gl; S.grams['R'] |= gr; S.frozen = True
    ok = S.run(maxproc=int(float(sys.argv[4])), report=int(os.environ.get('REPORT', '50000')), stop_on_fail=False)
    from collections import Counter
    cnt = Counter(); ex = {}
    for cfg, msg in S.fails:
        L, q, R = cfg; k = (msg, C.show_cfg(L[-3:], q, R[:3])); cnt[k] += 1; ex.setdefault(k, cfg)
    print('pruned by the bit', S.pruned, 'raised', S.raised)
    print('distinct fail patterns', len(cnt))
    for k, v in cnt.most_common(20): print(v, k[0], '::', k[1], '   e.g.', C.show_cfg(*ex[k])[:300])
    print('new grams', len(S.newgrams))
    print('closed' if ok else 'not closed', 'proc', S.nproc, 'seen', len(S.seen), 'queue', len(S.queue),
          'grams', len(S.grams['L']), len(S.grams['R']))
