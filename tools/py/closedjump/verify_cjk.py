"""Independent checker for closed-jump certificates with return context (cjk.py output). Imports nothing from
cjk.py, cj.py or blockjump.

Certificate: as for verify_cert.py, except that each assumed return is a table entry [context, q, r]: a visit sent
outwards in state q, when the last k (sent, returned) pairs across the same boundary were `context` (fewer at the
start), comes back in state r. The hub uses one k (cert['k']) on both sides (retL/retR); each level has its own k and
table (rout) for the boundary on its outer side.

What is checked:
 1. t steps from blank tape reach the configuration (up to translation); skipped with --from-config.
 2. Hub: run call by call with retL/retR until (W, head, state, left context, right context) repeats; no halting
    transition, every call answered by a table entry. Gives each side's entry word u v^omega.
 3. Each level: its block is run input by input with its table until (content, index in v, inward context, outward
    context) repeats (index taken once the input is in v). Every visit must leave inwards in the state the inside
    table gives for (inward context, q); the inward context is built from this level's own (q, exit) pairs, i.e. it
    is exactly the context the inside used. Every outward call must have a table entry. Outward calls give the next
    level's word.
 4. Closure: 'finite' (next word empty) or 'repeat' j: levels j.. lie on blank cells, and the next input equals level
    j's input: same word, same inward k, and the inward table agrees with level j's inward table on every key level
    j looked up.

Why this proves nonhalting: as in verify_cert.py, by induction on time. Each finite system above is deterministic, so
the joint-state repetition makes its run eventually periodic and the computed run covers every visit it will ever
receive. A visit to level j+1 sent with context c in state q returns, by the check at level j+1, in the state the
table of level j gives for (c, q), because the context level j+1 computes from its own exits equals the one level j
computed from the returns it received (they are the same pairs, as long as every earlier return was checked, which
holds by induction). Past the last level, level k+i is the same finite system as level j+i (same cells, all blank;
same input; level j+i looks up only keys on which the tables agree), so its checks hold too. A halting transition
would therefore lie in a computed run, and none does.
"""
import sys, json

def parse(m):
    T = {}
    for s, blk in enumerate(m.split('_')):
        for r in range(2):
            x = blk[3*r:3*r+3]
            T[(s, r)] = None if x[2] in '-Z' or x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)
    return T

STEPCAP = 10**6
INCAP = 10**6

def norm_word(u, v):
    u = list(u); v = list(v)
    if not v: return tuple(u), ()
    n = len(v)
    for d in range(1, n + 1):
        if n % d == 0 and v[:d] * (n // d) == v: v = v[:d]; break
    while u and u[-1] == v[-1]: u.pop(); v = v[-1:] + v[:-1]
    return tuple(u), tuple(v)

def table(rows):
    t = {}
    for h, q, r in rows:
        key = (tuple((int(a), int(b)) for a, b in h), int(q))
        if key in t: raise ValueError('duplicate table key')
        t[key] = int(r)
    return t

def last(h, x, k):
    if k == 0: return ()
    h = h + (x,)
    return h[len(h) - k:] if len(h) > k else h

def check(cert, max_direct=10**7, reach=True):
    T = parse(cert['machine'])
    W = [int(c) for c in cert['W']]; left = [int(c) for c in cert['left']]; right = [int(c) for c in cert['right']]
    st = 'ABCDEF'.index(cert['state'])
    if reach:
        t = cert['t']
        if t > max_direct: raise ValueError('t too large for direct check')
        tape = {}; pos = 0; s1 = 0
        for _ in range(t):
            tr = T[(s1, tape.get(pos, 0))]
            if tr is None: raise ValueError('halts before t')
            tape[pos] = tr[0]; pos += tr[1]; s1 = tr[2]
        full = left[::-1] + W + right; hpos = len(left) + cert['head']
        if s1 != st: raise ValueError('state differs')
        a = {i - hpos: v for i, v in enumerate(full) if v}; b = {p - pos: v for p, v in tape.items() if v}
        if a != b: raise ValueError('tape differs')
    k0 = int(cert['k'])
    ret = {-1: table(cert['retL']), 1: table(cert['retR'])}
    w = len(W); p = cert['head']; s = st; seen = {}; calls = []; ctx = {-1: (), 1: ()}
    while True:
        key = (tuple(W), p, s, ctx[-1], ctx[1])
        if key in seen: s0 = seen[key]; break
        seen[key] = len(calls); n = 0
        while 0 <= p < w:
            tr = T[(s, W[p])]
            if tr is None: raise ValueError('halt in hub')
            W[p] = tr[0]; p += tr[1]; s = tr[2]; n += 1
            if n > STEPCAP: raise ValueError('hub loops')
        sd = -1 if p < 0 else 1
        r = ret[sd].get((ctx[sd], s))
        if r is None: raise ValueError('hub call without table entry')
        calls.append((sd, s)); ctx[sd] = last(ctx[sd], (s, r), k0); s = r; p = 0 if sd < 0 else w - 1
        if len(calls) > INCAP: raise ValueError('hub too long')
    for sd, name, cells in ((-1, 'L', left), (1, 'R', right)):
        Ts = {kk: (None if v is None else (v[0], v[1] * sd, v[2])) for kk, v in T.items()}
        u, v = norm_word([q for d, q in calls[:s0] if d == sd], [q for d, q in calls[s0:] if d == sd])
        rin = ret[sd]; kin = k0
        info = cert[name]; start = 0; inputs = []
        ext = len(cells)
        while ext and cells[ext - 1] == 0: ext -= 1
        for L in info['levels']:
            wl = int(L['w']); kout = int(L['k']); rout = table(L['rout'])
            if wl < 1: raise ValueError('bad width')
            cont = tuple(cells[start + i] if start + i < len(cells) else 0 for i in range(wl))
            n = 0; seenl = {}; outs = []; c0 = None; hin = (); hout = (); looked = set()
            while True:
                if n < len(u): q = u[n]
                elif v:
                    kk = (n - len(u)) % len(v); key = (cont, kk, hin, hout)
                    if key in seenl: c0 = seenl[key]; break
                    seenl[key] = n; q = v[kk]
                else: break
                c = list(cont); pp = 0; ss = q; out = []; steps = 0
                while True:
                    tr = Ts[(ss, c[pp])]
                    if tr is None: raise ValueError('halt in block')
                    c[pp] = tr[0]; pp += tr[1]; ss = tr[2]; steps += 1
                    if steps > STEPCAP: raise ValueError('block loops')
                    if pp < 0: break
                    if pp >= wl:
                        r = rout.get((hout, ss))
                        if r is None: raise ValueError('call without table entry')
                        out.append(ss); hout = last(hout, (ss, r), kout); ss = r; pp = wl - 1
                if rin.get((hin, q)) != ss: raise ValueError('return mismatch')
                looked.add((hin, q)); hin = last(hin, (q, ss), kin)
                outs.append(out); cont = tuple(c); n += 1
                if n > INCAP: raise ValueError('level too long')
            inputs.append((u, v, kin, {a: rin[a] for a in looked}, start))
            if c0 is None: u, v = norm_word([x for o in outs for x in o], [])
            else: u, v = norm_word([x for o in outs[:c0] for x in o], [x for o in outs[c0:] for x in o])
            rin = rout; kin = kout; start += wl
        if info['close'] == 'finite':
            if u or v: raise ValueError('stream after last level not empty')
        elif info['close'] == 'repeat':
            j = int(info['repeat_from'])
            if not 0 <= j < len(inputs): raise ValueError('bad repeat_from')
            uj, vj, kj, rj, sj = inputs[j]
            if sj < ext: raise ValueError('repeating levels not on blank tape')
            if (u, v, kin) != (uj, vj, kj) or any(rin.get(a) != b for a, b in rj.items()):
                raise ValueError('no repetition')
        else:
            raise ValueError('bad closure')
    return True

if __name__ == '__main__':
    ok = 0; bad = 0; reach = '--from-config' not in sys.argv
    for line in open([a for a in sys.argv[1:] if not a.startswith('--')][0]):
        line = line.strip()
        if not line or line == 'null': continue
        c = json.loads(line)
        if 'W' not in c: continue
        try:
            check(c, reach=reach); ok += 1
        except Exception as e:
            bad += 1; print('FAIL', c.get('machine'), repr(e))
    print('verified', ok, 'failed', bad)
