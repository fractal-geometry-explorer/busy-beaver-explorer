"""Long run of the block rules of 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD (py/handsim.py) under longrun.

Watches the near misses of the halting coincidence: every time the ones run out (r = 0) with a block of zeros
last, the size Z of that block is recorded (Z = 2 is the fatal word, Z in {1, 3, 4} is a word no rule covers).
Also the smallest r at a zero-making spawn.  Stops (exit 0) at the first round start no rule covers.
usage: python3 lrhand.py START [MAXCYCLES]"""
import sys, time, json, hashlib
import longrun
import handsim

START = sys.argv[1] if len(sys.argv) > 1 else 'A'
MAXC = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
p0, s0 = {'A': (3, 39), 'C': (7, 126), 'E': (5, 76)}[START]
st = longrun.load(default=dict(w=[('O',), ('P', p0)], q=1, r=0, s=s0, c=0, nst=0, used={}, zmin=[], spawnr=[],
                               cycles=[], stuck=None, done=False))

def keep_small(lst, item, k=40):
    lst.append(item); lst.sort(key=lambda t: t[0]); del lst[k:]

def digest():
    return hashlib.sha256(repr((st['w'], st['q'], st['r'], st['s'])).encode()).hexdigest()[:16]

def save(final=False):
    st['digest'] = digest()
    res = dict(start=START, cycles=st['c'], rule_applications=st['nst'], step=str(st['s']), used=st['used'],
               smallest_Z_when_ones_run_out=[(z, str(step), c) for z, step, c in st['zmin']],
               smallest_r_at_zero_making_spawn=[(r, str(step), c) for r, step, c in st['spawnr']],
               cycles_list=[(c, str(n), str(s)) for c, n, s in st['cycles'][-50:]], stuck=st['stuck'], done=st['done'],
               word_len=len(st['w']), digest=st['digest'])
    longrun.atomic_write("result.json", json.dumps(res, indent=1).encode())
    longrun.save(st, progress=f"start {START} cycle {st['c']} rules {st['nst']} step~1e{len(str(st['s']))-1} "
                 f"minZ@r0 {st['zmin'][0][0] if st['zmin'] else '-'} minr@spawn {st['spawnr'][0][0] if st['spawnr'] else '-'} "
                 f"words {len(st['w'])} {st['digest']}")

t_last = time.time()
w, q, r, s = st['w'], st['q'], st['r'], st['s']
ZERO = ('spawn_zp_odd', 'spawn_p_even', 'spawn_end_odd')
while not st['done'] and st['c'] < MAXC:
    try:
        w2, q2, r2, n, name = handsim.step(w, q, r)
    except handsim.Stuck as e:
        st['stuck'] = dict(word_tail=[list(b) for b in w[-6:]], q=str(q), r=str(r), step=str(s), cycle=st['c'])
        st['done'] = True
        break
    if name in ZERO:
        keep_small(st['spawnr'], (r, s, st['c']))
    w = handsim.norm(w2); q, r = q2, r2; s += n; st['nst'] += 1
    st['used'][name] = st['used'].get(name, 0) + 1
    if r == 0 and w and w[-1][0] == 'Z':
        keep_small(st['zmin'], (w[-1][1], s, st['c']))
    if not w and q == 1:
        st['c'] += 1
        st['cycles'].append((st['c'], r - 1, s - 5))
    if st['nst'] % 20000 == 0 and time.time() - t_last > 240:
        st.update(w=w, q=q, r=r, s=s); save(); t_last = time.time()
st.update(w=w, q=q, r=r, s=s); st['done'] = True
save()
