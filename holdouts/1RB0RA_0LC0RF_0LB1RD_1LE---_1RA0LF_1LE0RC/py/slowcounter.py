"""The slower counter that follows the present one, to its end (24 December 2026).

Frame and start: py/overflow.py (mirror machine, sweeps counted from step 20,966,593 of its run).  At sweep
S = 57,868,270,494,902,622,715 the present counter has turned into a wall of 1,581 cells whose first 9 words step
through 16 values, one per sweep, and send one carry into the rest every 16 sweeps.  (A word is a piece of the
wall ending in 110: 0110, 1110, 00110, 10110, and a few others further right.)

1. A carry acts word by word.  Whatever follows a word does not change what the carry does to it (tested on random
   word strings).  For arbitrary strings the carry has too many internal states to tabulate, so the rule is learned
   for the words this wall has, position by position: two prefixes of words lead to the same carry state at
   position p if the machine rewrites every choice of the next K words in the same way.  This gives a table
   (carry state, word) -> (word, carry state) for each of the first M positions, checked against the machine on
   random walls and against a direct run of the machine.
2. With the tables, the carry streams are eventually periodic words again and the state of the first M words after
   any number of carries is an exact computation (as in overflow.py).
3. Replay: every sweep in which a carry enters the last modelled word is run with the machine itself from the
   exact wall.

usage: python3 slowcounter.py        (about a minute)
"""
import bisect
import collections
import ctypes
import itertools
import os
import random
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import overflow  # noqa: E402

SO = os.path.join(tempfile.gettempdir(), 'sweep_114265.so')
if not os.path.exists(SO):
    subprocess.run(['gcc', '-O2', '-shared', '-fPIC', '-o', SO, os.path.join(HERE, '../c/sweep.c')], check=True)
_fs = ctypes.CDLL(SO)
_fs.fsweep.restype = ctypes.c_long
_fs.fsweep.argtypes = [ctypes.c_char_p, ctypes.c_long, ctypes.c_long, ctypes.POINTER(ctypes.c_long),
                       ctypes.POINTER(ctypes.c_long)]
FLIP = {'1110': '0110', '10110': '00110', '0110': '1110', '00110': '10110'}
EM, M, K = 9, 80, 6          # words of the low part; modelled positions; look-ahead of the learner


def sweep(w, n=3, maxsteps=2000000):
    """One sweep of the machine from C>0 (01101)^n W: (wall afterwards, cells the right end moved, status)."""
    s = '0' + '01101' * n + w
    buf = ctypes.create_string_buffer(bytes(4096) + bytes(int(c) for c in s) + bytes(4096))
    lo, hi = ctypes.c_long(), ctypes.c_long()
    r = _fs.fsweep(buf, len(s), maxsteps, ctypes.byref(lo), ctypes.byref(hi))
    if r < 0:
        return None, 0, 'HALT' if r == -1 else 'LONG'
    full = ''.join('1' if b else '0' for b in buf.raw[lo.value:hi.value + 1])
    grow = hi.value - (4096 + len(s) - 1)
    L = len(w) + grow
    return full[-L:], grow, 'ok' if full[-L - 10:-L] == '0110101101' else 'block'


def toks(x):
    t = re.findall(r'[01]*?110', x)
    return t, x[sum(map(len, t)):]


class Level:
    """one position: finite transducer with table tab[(c,state)]=(state',c2) (c2=='' absorbed), start state d,
    fed by the eventually periodic stream u v^inf (strings of symbols)."""
    def __init__(s,tab,d,u,v):
        s.tab=tab;s.d=d;s.u=u;s.v=v
        st,ou,iu=s.run(d,u); s.pre_out=ou; s.pre_idx=iu
        seen={};seq=[];cur=st;k=0
        while cur not in seen:
            seen[cur]=k; st2,o,ix=s.run(cur,v); seq.append((cur,o,ix)); cur=st2; k+=1
        s.c0=seen[cur]; s.seq=seq
        U=ou+''.join(o for _,o,_ in seq[:s.c0]); V=''.join(o for _,o,_ in seq[s.c0:])
        s.dead = not V
        s.out=s.normalize(U,V) if V else (U,'')
    def run(s,state,word):
        o=[];idx=[]
        for i,c in enumerate(word):
            state,c2=s.tab[(c,state)]
            if c2: o.append(c2); idx.append(i+1)
        return state,''.join(o),idx
    @staticmethod
    def normalize(u,v):
        for P in range(1,len(v)+1):
            if len(v)%P==0 and v[:P]*(len(v)//P)==v: v=v[:P]; break
        while u and u[-1]==v[-1]: u=u[:-1]; v=v[-1]+v[:-1]
        return u,v
    def inputs_for(s,k):
        if k<=len(s.pre_idx): return s.pre_idx[k-1]
        k-=len(s.pre_idx); base=len(s.u); L=len(s.v)
        for i in range(s.c0):
            n=len(s.seq[i][1])
            if k<=n: return base+s.seq[i][2][k-1]
            k-=n; base+=L
        cyc=s.seq[s.c0:]; per=sum(len(o) for _,o,_ in cyc)
        assert per, 'no more carries pass'
        q,r=divmod(k-1,per); base+=q*L*len(cyc); k=r+1
        for _,o,ix in cyc:
            if k<=len(o): return base+ix[k-1]
            k-=len(o); base+=L
    def state_after(s,n):
        if n<=len(s.u): return s.run(s.d,s.u[:n])[0]
        n-=len(s.u); L=len(s.v); q,r=divmod(n,L)
        st=s.seq[q][0] if q<s.c0 else s.seq[s.c0+(q-s.c0)%(len(s.seq)-s.c0)][0]
        return s.run(st,s.v[:r])[0]
    def outputs_after(s,n):
        if n<=len(s.u): return bisect.bisect_right(s.pre_idx,n)
        tot=len(s.pre_idx); n-=len(s.u); L=len(s.v); q,r=divmod(n,L)
        for i in range(min(q,s.c0)): tot+=len(s.seq[i][1])
        if q<s.c0: return tot+bisect.bisect_right(s.seq[q][2],r)
        cyc=s.seq[s.c0:]; per=sum(len(o) for _,o,_ in cyc); q-=s.c0
        tot+=(q//len(cyc))*per
        for i in range(q%len(cyc)): tot+=len(cyc[i][1])
        return tot+bisect.bisect_right(cyc[q%len(cyc)][2],r)
def build(tabs,states,u,v):
    levels=[]
    for tab,d in zip(tabs,states):
        lv=Level(tab,d,u,v); levels.append(lv); u,v=lv.out
        if lv.dead and not u: break
    return levels
def through(levels,nd,n):
    for lv in levels[:nd]: n=lv.outputs_after(n)
    return n
def trip_of(levels,nd,k):
    for lv in reversed(levels[:nd]): k=lv.inputs_for(k)
    return k
def states_after(levels,n):
    out=[]
    for lv in levels:
        out.append(lv.state_after(n)); n=lv.outputs_after(n)
    return out,n


class Wall:
    """The slow counter at the start of the sweep of its first carry."""

    def __init__(self, direct_sweeps=8256):
        w0 = overflow.start_wall()
        self.S, wall = overflow.predict(w0, verbose=False)
        self.ref = []
        for i in range(direct_sweeps):
            wall, grow, stt = sweep(wall)
            assert stt == 'ok' and not grow
            self.ref.append(wall)          # ref[i]: the wall at the start of sweep S + 1 + i
        self.first = next(i for i in range(1, 40) if toks(self.ref[i])[0][EM:] != toks(self.ref[i - 1])[0][EM:]) - 1
        t, self.rest = toks(self.ref[self.first])
        self.low, self.low_after = ''.join(t[:EM]), self.ref[self.first + 1][:len(''.join(t[:EM]))]
        self.kinds = t[EM:]
        self.cache = {}

    def vals(self, p):
        w = self.kinds[p]
        return sorted([w, FLIP[w]]) if w in FLIP else [w]

    def query(self, prefix):
        """What one carry does to the words prefix (followed by the wall's own words): the new words, or None."""
        if prefix not in self.cache:
            w = self.low + ''.join(prefix) + ''.join(self.kinds[len(prefix):]) + self.rest
            y, grow, stt = sweep(w, maxsteps=400000)
            if y is None or stt != 'ok' or grow or y[:len(self.low)] != self.low_after:
                self.cache[prefix] = None
            else:
                out, pos = [], len(self.low)
                for wd in prefix:
                    out.append(y[pos:pos + len(wd)])
                    pos += len(wd)
                self.cache[prefix] = out
        return self.cache[prefix]

    def learn(self):
        """tabs[p][(carry state, word)] = (word, carry state or '' for a carry that has stopped)."""
        Q, tabs = {0: ()}, []
        sym = lambda i: chr(0x4e00 + i)
        for p in range(M):
            sufs = list(itertools.product(*[self.vals(p + 1 + j) for j in range(K)]))
            raw, sigs, newQ, ident = {}, {}, {}, set()
            for q, wit in Q.items():
                for b in self.vals(p):
                    pre = wit + (b,)
                    o = self.query(pre)
                    assert o is not None, 'a carry inside the modelled words does something else'
                    sig = []
                    for s in sufs:
                        oo = self.query(pre + s)
                        sig.append(None if oo is None else tuple(oo[len(pre):]))
                    sig = tuple(sig)
                    if sig not in sigs:
                        sigs[sig] = len(sigs)
                        newQ[sigs[sig]] = pre
                        if all(x == s for x, s in zip(sig, sufs)):
                            ident.add(sigs[sig])
                    raw[(q, b)] = (o[-1], sigs[sig])
            tabs.append({(sym(q), b): (b2, '' if q2 in ident else sym(q2)) for (q, b), (b2, q2) in raw.items()})
            Q = newQ
        return tabs


def main():
    W = Wall()
    print(f'slow counter from sweep S = {W.S:,}; first carry in sweep S + {W.first + 1}; then one every 16 sweeps')
    tabs = W.learn()
    print(f'carry tables for {M} positions: at most {max(len({c for c, _ in t}) for t in tabs)} carry states at a position')
    rng, bad = random.Random(4), 0
    for trial in range(3000):
        pre = tuple(rng.choice(W.vals(p)) for p in range(M))
        o, c, pred = W.query(pre), chr(0x4e00), []
        for p in range(M):
            if c:
                wd, c = tabs[p][(c, pre[p])]
            else:
                wd = pre[p]
            pred.append(wd)
        bad += o != pred
    print(f'tables against the machine on 3,000 random walls: {bad} mismatches')
    levels = build(tabs, W.kinds[:M], '', chr(0x4e00))
    ncar = (len(W.ref) - 1 - W.first) // 16
    bad = sum(toks(W.ref[W.first + 16 * k])[0][EM:EM + M] != states_after(levels, k)[0] for k in range(ncar))
    print(f'exact streams against a direct run of the machine, {ncar} carries: {bad} mismatches')
    print('stream periods at positions 0, 10, ...:', [len(lv.v) for lv in levels[::10]])
    nd, opq, t, ev = M, ''.join(W.kinds[M:]) + W.rest, 0, 0
    while True:
        k = through(levels, nd - 1, t) + 1
        n = trip_of(levels, nd - 1, k)
        st, _ = states_after(levels[:nd], n - 1)
        w = W.low + ''.join(st) + opq
        y, grow, stt = sweep(w)
        into = through(levels, nd, n) - through(levels, nd, n - 1)
        sw = W.S + 1 + W.first + 16 * (n - 1)
        if y is None or stt != 'ok' or y[:len(W.low)] != W.low_after:
            print(f'carry {n:,} (sweep {sw:,}): status {stt}: the slow counter ends; block of {overflow.START_BLOCK + sw:,} words')
            return n, sw, w
        st2, _ = states_after(levels[:nd], n)
        good, p = 0, len(W.low)
        while good < nd and y[p:p + len(st2[good])] == st2[good]:
            p += len(st2[good])
            good += 1
        assert into or (good == nd and y[p:] == opq), 'the far part changed without a carry'
        if into:
            ev += 1
            if ev <= 3 or good < nd:
                print(f'carry {n:,} (sweep {sw:,}) is number {ev} to enter the far part'
                      + (f'; words {good}..{nd - 1} leave the model' if good < nd else ''))
        nd, opq, t = good, y[p:], n


if __name__ == '__main__':
    main()
