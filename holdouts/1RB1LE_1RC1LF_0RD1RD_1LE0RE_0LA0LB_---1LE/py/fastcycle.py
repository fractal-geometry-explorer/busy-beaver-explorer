"""One overflow cycle of the list map (lean/Cycle.lean) in about as many operations as there are timers.

A round is one pass (scanF) over the runs, up to the first odd run.  Four passes over  1, 2^m, z  are one pass over z and use up one of the
m runs 2 (lean/FastCycle.lean, `layer`).  So `advance` does many passes over a layer by a quarter as many over the layer behind it.

usage: python3 fastcycle.py run CYCLES [START=6]     from blank tape (6), or from blank tape in state B, the other machine's run (2)
       python3 fastcycle.py check                    against listmap.py, round by round, on random overflows (seconds)
       python3 fastcycle.py near CYCLES [START=6]    how close two neighbouring timers come to running out on the last pass of one cycle

Lists are stacks of [run, count] with the front at the end.  An overflow is a vector v0 v1 ... a for 2^v0 4 2^v1 4 ... 4 2^a, where an entry
-1 stands for two ones more in the run before it (a timer that ran out on its last pass).
"""
import random
import sys
import time

sys.setrecursionlimit(10**6)


class Unmodeled(Exception):
    """an overflow with a run of 12 or more, or with a run of 6 or more at the front"""


class Bouncer(Exception):
    """only one run 1 is left: the machine never halts (lean/Bouncer.lean)"""


def push(L,v,c):
    if c<=0: return
    if L and L[-1][0]==v: L[-1][1]+=c
    else: L.append([v,c])


def bump(L):                      # tailF
    if not L: L.append([1,1]); return
    v=L[-1][0]; L[-1][1]-=1
    if L[-1][1]==0: L.pop()
    push(L,v+1,1)


def scan(L):                      # scanF in place; False if no odd run (L unchanged)
    i=len(L)-1
    while i>=0 and not L[i][0]&1: i-=1
    if i<0: return False
    ev=L[i+1:]; del L[i+1:]
    v=L[-1][0]; L[-1][1]-=1
    if L[-1][1]==0: L.pop()
    bump(L); push(L,1,v//2)
    for v,c in ev:
        if v==2: push(L,2,c)
        else:
            for _ in range(c): push(L,2,1); push(L,1,(v-2)//2)
    return True


def strip(L):
    if L and L[-1][0]==2: return L.pop()[1]
    return 0


def advance(L,N):
    """up to N passes; returns (done, absorbed 2s, ended)"""
    done=0; c=strip(L)
    while N is None or done<N:
        if len(L)>=2 and L[-1][0]==1 and L[-1][1]==1 and L[-2][0]==2 and L[-2][1]>=2:
            m=L[-2][1]; q=m-1
            if N is not None: q=min(q,(N-done)//4)
            if q>=1:
                L.pop(); L.pop()
                d,a,e=advance(L,q)
                push(L,2,m+a-d); L.append([1,1]); done+=4*d
                if e:
                    for _ in range(3):
                        assert scan(L)
                        assert L[-1][0]!=2
                    done+=3
                    return done,c,True
                continue
        if len(L)==1 and L[0]==[1,1]:       # every further pass leaves the single run 1
            if N is None: raise Bouncer
            return N,c,False
        if not scan(L): return done,c,True
        done+=1; c+=strip(L)
    return done,c,False


def mrg(L):
    n=strip(L)
    if L and L[-1][0]==1:
        L[-1][1]-=1
        if not L[-1][1]: L.pop()
        bump(L)
    push(L,2,n)


def overflow(V):
    """V = v0..a with -1 entries -> list after the overflow law"""
    a=V[-1]; g=[]                 # groups right to left: (w, number of -1 behind)
    k=0
    for w in reversed(V[:-1]):
        if w==-1: k+=1
        else: g.append((w,k)); k=0
    if k: raise Unmodeled('front')
    L=[]
    if not g:
        for v in ([1,2,1] if a==0 else [1,1]): push(L,v,1)
        if a: L=[]; push(L,1,2); push(L,2,a-1); bump(L); push(L,1,2)
        return L
    if a==0:
        w,k=g[0]
        push(L,1,1); push(L,2,k+1); push(L,1,1); push(L,2,w); g=g[1:]
        if k>5: raise Unmodeled(k)
    else: push(L,1,2); push(L,2,a-1)
    for w,k in g:
        if k==0: bump(L); push(L,1,2)
        elif k==1: bump(L); bump(L); push(L,2,1); push(L,1,1)
        elif k==2: mrg(L); push(L,1,1); push(L,2,2); push(L,1,1)
        elif k==3: mrg(L); bump(L); push(L,2,3); push(L,1,1)
        else: raise Unmodeled(k)
        push(L,2,w)
    bump(L); push(L,1,2)
    return L


def vector(L):
    V=[];cur=0
    for v,c in reversed(L):
        if v==2: cur+=c
        else:
            assert v%2==0
            for _ in range(c): V.append(cur); cur=0; V+=[-1]*((v-4)//2)
    return V+[cur]


def cycle(V):
    L=overflow(V)
    d,a,e=advance(L,None); assert e
    push(L,2,d+a)
    return vector(L),d


def check(trials=2000):
    from listmap import scanF, ovfF8
    rng = random.Random(1); n = b = u = 0
    for _ in range(trials):
        V = [rng.randrange(0, rng.choice((3, 9, 40))) for _ in range(rng.randrange(1, 7))]
        if len(V) > 1 and rng.random() < .3: V.insert(rng.randrange(1, len(V)), -1)
        x = []
        for v in V[:-1]:
            if v == -1: x[-1] += 2
            else: x += [2] * v + [4]
        x += [2] * V[-1] if V[-1] >= 0 else []
        try: W, rounds = cycle(V)
        except Unmodeled: u += 1; continue
        except Bouncer: W = None
        x = ovfF8(x); k = 0
        while (y := scanF(x)) is not None and k < 3000 and len(x) < 400: x = [2] + y; k += 1
        if W is None: assert y is not None and x[-1] == 1; b += 1; continue
        if y is not None: u += 1; continue                       # too long to compare
        z = []; cur = 0
        for r in x:
            if r == 2: cur += 1
            else: z += [cur] + [-1] * ((r - 4) // 2); cur = 0
        assert (z + [cur], k) == (W, rounds), (V, W, z, cur); n += 1
    print(f'{n} cycles agree with the list map, round by round; {b} end in the bouncer in both; {u} not compared')


def run(cycles, start, near=False):
    V = [start]; t = time.time(); bits = 0; best = None
    for i in range(1, cycles + 1):
        if near:
            left = [(j, D - 1 - x) for j, x in enumerate(reversed(V)) for D in ((2 << 2 * j) if j else 3,) if x < D]
            for (j, d), (k, e) in zip(left, left[1:]):
                if k == j + 1 and (best is None or max(d, e) < best[0]): best = max(d, e), j, i
        V, rounds = cycle(V); bits = max(bits, rounds.bit_length())
        if -1 in V: print('a timer ran out on the last pass: cycle', i, 'place', [len(V) - j for j, x in enumerate(V) if x == -1])
        if i % max(1, cycles // 10) == 0:
            text = f'cycle {i}: {len(V)} timers, longest cycle so far more than 2^{bits - 1} rounds, last timers {V[-4:]}, {time.time() - t:.0f} s'
            if near and best: text += f'; closest pair since the last line: 2^{best[0].bit_length() - 1} from the last pass, at place {best[1]}, cycle {best[2]}'
            print(text, flush=True); best = None


if __name__ == '__main__':
    if sys.argv[1] == 'check': check()
    else: run(int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 6, sys.argv[1] == 'near')
