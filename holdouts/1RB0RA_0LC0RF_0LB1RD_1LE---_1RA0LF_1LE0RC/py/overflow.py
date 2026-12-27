"""The next overflow of the counter, computed exactly (24 December 2026).

Frame: the mirror machine 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE, whose wall is  H D_0 ... D_45 E tail  and
whose digits follow the carry table of its py/carry.py (73 entries, carries X Y P Q R).  This machine is that run in
a mirror (proved), so the sweep numbers below hold for it too.

1. Streams.  Digit 0 receives the periodic stream (X Y X X X)^inf, one carry per trip, 15 trips per sweep.  A digit
   is a finite transducer, so the stream it passes on is eventually periodic and can be computed as a pair of words
   (prefix, period).  From digit 3 on every digit receives the same stream of period 86; a digit returns to its
   state after 8 periods and passes on 3 periods.  With this, "the trip at which the k-th carry enters digit j" and
   "the state of every digit after n trips" are exact integer computations, for n near 10^20 as easily as for 10.
   `python3 overflow.py check` compares them with the table run trip by trip on 6, 9 and 11 digits.

2. Replay.  Start from the real wall at step 20,966,593 of the mirror run (block of 753 words).  For each sweep in
   which a carry enters the last digit still in digit form, build the exact wall at the start of that sweep and
   run the machine itself for that one sweep (the block is replaced by 3 words; the passes over the block are
   proved uniform).  After the sweep the digits must be what the table says; cells that are not form the "end part",
   which is carried over to the next such sweep.  A sweep that is not replayed has no carry beyond the
   second-to-last digit in digit form; that it leaves the end part alone is the table's claim, checked on every
   replayed sweep whose carries stop at the last digit.

What rests on what: the table is checked against the machine on 29,299 sweeps and trip by trip on 4,500 trips, not
proved; the replayed sweeps are the machine itself.

usage: python3 overflow.py            the prediction (a few seconds)
       python3 overflow.py check      the stream arithmetic against brute force
"""
import collections
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE/py'))
import carry  # noqa: E402

T = carry.TABLE
START_STEP, START_BLOCK = 20966593, 753
def run(state,word):
    """returns (state, output string, list of input index (1-based count consumed) for each output)"""
    o=[];idx=[]
    for i,c in enumerate(word):
        state,c2=T[c][state]
        if c2: o.append(c2); idx.append(i+1)
    return state,''.join(o),idx
def normalize(u,v):
    # minimal period
    for P in range(1,len(v)+1):
        if len(v)%P==0 and v[:P]*(len(v)//P)==v: v=v[:P]; break
    while u and u[-1]==v[-1]: u=u[:-1]; v=v[-1]+v[:-1]
    return u,v
class Level:
    """digit with start state d fed by eventually periodic stream (u,v)."""
    def __init__(s,d,u,v):
        s.d=d;s.u=u;s.v=v
        st,ou,iu=run(d,u)
        s.pre_out=ou; s.pre_idx=iu; s.st_after_u=st
        seen={};seq=[];cur=st;k=0
        while cur not in seen:
            seen[cur]=k; st2,o,ix=run(cur,v); seq.append((cur,o,ix)); cur=st2; k+=1
        s.c0=seen[cur]; s.seq=seq   # periods c0..k-1 form the cycle
        U=ou+''.join(o for _,o,_ in seq[:s.c0]); V=''.join(o for _,o,_ in seq[s.c0:])
        s.rawU=U; s.rawV=V
        assert V, 'no carries pass'
        s.out=normalize(U,V)
    def inputs_for(s,k):
        """number of inputs consumed when the k-th output (k>=1) is emitted"""
        if k<=len(s.pre_idx): return s.pre_idx[k-1]
        k-=len(s.pre_idx); base=len(s.u); L=len(s.v)
        for i in range(s.c0):
            n=len(s.seq[i][1])
            if k<=n: return base+s.seq[i][2][k-1]
            k-=n; base+=L
        cyc=s.seq[s.c0:]; per=sum(len(o) for _,o,_ in cyc)
        q,r=divmod(k-1,per); base+=q*L*len(cyc); k=r+1
        for _,o,ix in cyc:
            if k<=len(o): return base+ix[k-1]
            k-=len(o); base+=L
    def state_after(s,n):
        """digit state after consuming n inputs"""
        if n<=len(s.u): return run(s.d,s.u[:n])[0]
        n-=len(s.u); L=len(s.v); q,r=divmod(n,L)
        if q<s.c0: st=s.seq[q][0]
        else: st=s.seq[s.c0+(q-s.c0)%(len(s.seq)-s.c0)][0]
        return run(st,s.v[:r])[0]
def sym(u,v,i):  # i 0-based
    return u[i] if i<len(u) else v[(i-len(u))%len(v)]
def build(digs,u='',v='XYXXX'):
    levels=[]
    for d in digs:
        lv=Level(d,u,v); levels.append(lv); u,v=lv.out
    return levels,(u,v)

def outputs_after(s,n):
    """number of outputs emitted after n inputs"""
    import bisect
    if n<=len(s.u): return bisect.bisect_right(s.pre_idx,n)
    tot=len(s.pre_idx); n-=len(s.u); L=len(s.v); q,r=divmod(n,L)
    for i in range(min(q,s.c0)): tot+=len(s.seq[i][1])
    if q<s.c0: return tot+bisect.bisect_right(s.seq[q][2],r)
    cyc=s.seq[s.c0:]; per=sum(len(o) for _,o,_ in cyc); q-=s.c0
    tot+=(q//len(cyc))*per
    for i in range(q%len(cyc)): tot+=len(cyc[i][1])
    return tot+bisect.bisect_right(cyc[q%len(cyc)][2],r)
Level.outputs_after=outputs_after
def digits_after(levels,n):
    out=[]
    for lv in levels:
        out.append(lv.state_after(n)); n=lv.outputs_after(n)
    return out,n   # n = carries into E so far


def through(levels, nd, n):
    for lv in levels[:nd]:
        n = lv.outputs_after(n)
    return n


def trip_of(levels, nd, k):
    for lv in reversed(levels[:nd]):
        k = lv.inputs_for(k)
    return k


def mk(d):
    x = list(carry.SKEL)
    for k, j in enumerate(carry.FREE):
        x[j] = d[k]
    return ''.join(x)


def machine_sweep(w, n=3):
    """The machine itself from C>0 (01101)^n W to the next visit of the left end in state C: the cells of the wall
    afterwards (it may be longer), the steps, and how far the right end moved."""
    TM = carry.tm_table()
    tape = collections.defaultdict(int)
    s = '0' + '01101' * n + w
    for i, c in enumerate(s):
        tape[i] = int(c)
    hi0 = len(s) - 1
    h, st, steps, lo, mx = 0, 2, 0, 0, hi0
    while True:
        a = TM[(st, tape[h])]
        assert a is not None, 'HALT'
        tape[h] = a[0]
        h += a[1]
        st = a[2]
        steps += 1
        lo, mx = min(lo, h), max(mx, h)
        if st == 2 and h == lo and steps > 10:
            return ''.join(str(tape[k]) for k in range(hi0 - len(w) + 1, mx + 1)), steps, mx - hi0


def start_wall():
    for s, w in carry.walls(3e9):
        if s == START_STEP:
            return w
    raise SystemExit('start wall not found')


def short(x):
    return re.sub(r'(?:10001101){2,}', lambda m: ' t^%d' % (len(m.group()) // 8), x)


def predict(w0, digs=None, verbose=True):
    """Replay from the wall w0 (or from H, the digits digs, and the E and tail of w0).  Returns the list of events
    and (sweep, wall at its start) for the sweep in which the first 44 cells change."""
    H, digs0 = w0[:44], carry.digits(w0) if digs is None else digs
    levels, _ = build(digs0)
    nd, opq, t, ev = len(digs0), w0[1194:], 0, 0
    while True:
        k = through(levels, nd - 1, t) + 1
        s = (trip_of(levels, nd - 1, k) - 1) // 15
        d, _ = digits_after(levels[:nd], 15 * s)
        w = H + ''.join(mk(x) for x in d) + opq
        wall, steps, grow = machine_sweep(w)
        d2, _ = digits_after(levels[:nd], 15 * (s + 1))
        a, b = through(levels, nd, 15 * s), through(levels, nd, 15 * (s + 1))
        typ = ''.join(sym(*levels[nd - 1].out, i) for i in range(a, b))
        if wall[:44] != H:
            if verbose:
                print(f'sweep {s:,}: the first 44 cells change (carries {typ!r} into the end part)')
            return s, w
        good = 0
        while good < nd and wall[44 + 25 * good:69 + 25 * good] == mk(d2[good]):
            good += 1
        newopq = wall[44 + 25 * good:]
        assert typ or (good == nd and newopq == opq), 'the end part changed without a carry'
        if typ:
            ev += 1
            if verbose:
                print(f'carry {ev:2d} into the end part: {typ} in sweep {s:,}; '
                      + (f'digits {good}..{nd - 1} leave the digit form; ' if good < nd else '')
                      + (f'right end +{grow} cells; ' if grow else '') + f'end part now {len(newopq)} cells')
        nd, opq, t = good, newopq, 15 * (s + 1)
        assert nd > 0


def main():
    w0 = start_wall()
    levels, (u, v) = build(carry.digits(w0))
    print('stream into digit j: (prefix, period) lengths', [(len(lv.u), len(lv.v)) for lv in levels[:5]], '... the same to digit 45')
    print('stream into the end part:', v)
    n = trip_of(levels, 46, 1)
    print(f'first carry into the end part: trip {n:,}, sweep {(n - 1) // 15:,} after step {START_STEP:,}')
    s, w = predict(w0)
    blk = START_BLOCK + s
    print(f'block at that sweep: {blk:,} words (mod 5: {blk % 5}); about 22 n^2 = {22 * blk * blk:.2e} steps')
    wall = w
    seen = set()
    for i in range(48):
        wall, steps, grow = machine_sweep(wall)
        seen.add(wall[:24])
    print(f'the 48 sweeps after it (machine, stand-in block): no halt, right end fixed, wall {len(wall)} cells, '
          f'first 24 cells take {len(seen)} values')
    return 0


def check():
    w0 = start_wall()
    digs = carry.digits(w0)
    for K in (6, 9, 11):
        levels, (u, v) = build(digs[:K])
        pred = [(trip_of(levels, K, k), sym(u, v, k - 1)) for k in range(1, 40)]
        d, got, t = list(digs[:K]), [], 0
        while len(got) < 39:
            c = 'Y' if t % 5 == 1 else 'X'
            t += 1
            j = 0
            while c and j < K:
                d[j], c = T[c][d[j]]
                j += 1
            if c:
                got.append((t, c))
        assert pred == got and digits_after(levels, t)[0] == d, K
        print(f'{K} digits: the first 39 carries out of the last digit (to trip {t:,}) and the digits then: as brute force')
    # the replay against a direct run of the machine on a made-up wall with 3 digits
    H = w0[:44]
    s, w = predict(w0, digs[:3], verbose=False)
    wall = H + w0[44:44 + 75] + w0[1194:]
    for i in range(s):
        wall, _, _ = machine_sweep(wall)
    assert wall == w, 'replay differs from the direct run'
    print(f'made-up wall with 3 digits: the replay and a direct run of the machine agree at sweep {s}, where the first cells change')
    return 0


if __name__ == '__main__':
    sys.exit(check() if sys.argv[1:] == ['check'] else main())
