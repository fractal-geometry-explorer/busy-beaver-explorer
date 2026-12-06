"""Independent checker for closed-jump certificates (cj.py output). Does not import cj.py or sideacc.py.

Certificate: machine; t; hub window W (string), head (index in W), state; left (cells left of W, nearest first),
right (cells right of W, nearest first); retL/retR (entry state -> return state, the hub's assumptions); for each side
L/R a list of levels {w, rout} (rout: state sent outwards -> state it comes back in, that level's assumptions) and a
closure: 'finite' (the stream into the level after the last is empty) or 'repeat' with repeat_from = j (the input of
the level after the last equals the input of level j, and levels j.. lie entirely on blank tape).

What is checked:
 1. t steps of the machine from blank tape reach exactly this configuration (up to translation).
 2. Hub: with retL/retR, the run of W is followed call by call until (W, head, state) repeats; no halting transition
    and no endless run inside W. This gives each side's entry stream as an eventually periodic word u v^omega.
 3. Each level: the block (its cells of the tape, zeros past the end) is run input by input with its rout until
    (content, index in v) repeats (n >= len(u)); every visit must leave inwards in the state the level inside
    assumed (retL/retR for level 0, rout of the level before otherwise), with no halting transition. Its outward calls
    give the next level's word. Every state sent outwards must have a rout entry.
 4. Closure as above. For 'repeat', levels repeat_from.. cover only blank cells, and the input (word, assumed returns on the
    word's states) of the level after the last equals that of level repeat_from; widths repeat with period k-j.

Why this proves nonhalting: suppose the machine halted at some time. Up to then only finitely many visits happened,
at finitely many levels. By induction on time, every completed visit to a level-j block (j >= 0) is exactly the run
computed for its index in the level's input word, since the visits it makes outwards are, by the same induction,
completed visits of level j+1 that return as rout says (checked at level j+1, and for levels past the last by the
repetition, which makes level k+i the same finite system as level j+i). The halting transition would then occur
inside a computed run of the hub or of some block (an unfinished visit runs the same steps as the computed one up to
that point), but no computed run contains one. An excursion that never returns means the machine never halts either.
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

def norm_word(u, v):
    u = list(u); v = list(v)
    if not v: return tuple(u), ()
    n = len(v)
    for d in range(1, n + 1):
        if n % d == 0 and v[:d] * (n // d) == v: v = v[:d]; break
    while u and u[-1] == v[-1]: u.pop(); v = v[-1:] + v[:-1]
    return tuple(u), tuple(v)

def check(cert, max_direct=10**7, reach=True):
    m = cert['machine']; T = parse(m)
    W = [int(c) for c in cert['W']]; left = [int(c) for c in cert['left']]; right = [int(c) for c in cert['right']]
    st = 'ABCDEF'.index(cert['state'])
    # 1. reachability (skipped with reach=False: the certificate then proves only that its configuration never halts)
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
    # 2. hub
    ret = {-1: {int(k): v for k, v in cert['retL'].items()}, +1: {int(k): v for k, v in cert['retR'].items()}}
    w = len(W); p = cert['head']; s = st; seen = {}; calls = []
    while True:
        key = (tuple(W), p, s)
        if key in seen: s0 = seen[key]; break
        seen[key] = len(calls); k = 0
        while 0 <= p < w:
            tr = T[(s, W[p])]
            if tr is None: raise ValueError('halt in hub')
            W[p] = tr[0]; p += tr[1]; s = tr[2]; k += 1
            if k > STEPCAP: raise ValueError('hub loops')
        sd = -1 if p < 0 else 1
        calls.append((sd, s)); s = ret[sd][s]; p = 0 if sd < 0 else w - 1
    # 3, 4. sides
    for sd, name, cells in ((-1, 'L', left), (1, 'R', right)):
        Ts = {k: (None if v is None else (v[0], v[1] * sd, v[2])) for k, v in T.items()}
        u, v = norm_word([q for d, q in calls[:s0] if d == sd], [q for d, q in calls[s0:] if d == sd])
        rin = ret[sd]; info = cert[name]; levels = info['levels']; start = 0; inputs = []
        ext = len(cells)
        while ext and cells[ext - 1] == 0: ext -= 1
        for L in levels:
            inputs.append((L['w'], u, v, tuple(sorted((q, rin[q]) for q in set(u) | set(v))), start))
            wl = L['w']; rout = {int(k): x for k, x in L['rout'].items()}
            cont = tuple(cells[start + i] if start + i < len(cells) else 0 for i in range(wl))
            n = 0; seenl = {}; outs = []; c0 = None
            while True:
                if n < len(u): q = u[n]
                elif v:
                    kk = (n - len(u)) % len(v)
                    if (cont, kk) in seenl: c0 = seenl[(cont, kk)]; break
                    seenl[(cont, kk)] = n; q = v[kk]
                else: break
                c = list(cont); pp = 0; ss = q; out = []; steps = 0
                while True:
                    tr = Ts[(ss, c[pp])]
                    if tr is None: raise ValueError('halt in block')
                    c[pp] = tr[0]; pp += tr[1]; ss = tr[2]; steps += 1
                    if steps > STEPCAP: raise ValueError('block loops')
                    if pp < 0: break
                    if pp >= wl: out.append(ss); ss = rout[ss]; pp = wl - 1
                if rin[q] != ss: raise ValueError('return mismatch')
                outs.append(out); cont = tuple(c); n += 1
            if c0 is None: u, v = norm_word([x for o in outs for x in o], [])
            else: u, v = norm_word([x for o in outs[:c0] for x in o], [x for o in outs[c0:] for x in o])
            rin = rout; start += wl
        if info['close'] == 'finite':
            if u or v: raise ValueError('stream after last level not empty')
        elif info['close'] == 'repeat':
            j = info['repeat_from']
            wj, uj, vj, rj, sj = inputs[j]
            if sj < ext: raise ValueError('repeating levels not on blank tape')
            # levels k+i are then the same finite systems as levels j+i (widths repeat with period k-j)
            if (u, v, tuple(sorted((q, rin[q]) for q in set(u) | set(v)))) != (uj, vj, rj):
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
