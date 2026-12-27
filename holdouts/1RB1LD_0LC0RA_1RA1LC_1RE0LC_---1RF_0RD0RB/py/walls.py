#!/usr/bin/env python3
"""A wall (the travelling 00) eats its way through 2-10-6 triples and reaches the boundary.

Same model as cycles.py. Tape = 6^20 (left triples)^30 2 . 3 (triples)^t (6^s) W 1^N. While the wall's
empty run exists every far pass starts there, simulated exactly. Once no empty run is left, far passes
enter at the left in the mode that fits the leftmost 2 or 10 (F before a 2, O before a 10), which is
how passes from the next wall arrive. For each t the script prints the periodic regimes it finds:
(period, cycles, last six runs before the tail at the end of the regime, ticks until the next regime,
next period, change of the tail in between).

    python3 walls.py
"""
from cycles import run_pass, tail

def sim(t, maxticks):
    t=list(t); ticks=0; hist=[]; flag=''
    while ticks<maxticks:
        j=len(t)-1
        while j>=0 and t[j]!=0: j-=1
        if j>=0:
            if j-1<6: flag='L'
            out,rem,h,s=run_pass(t[:j-1],'B',t[j-1]+2,0,t[j+1:])
        else:
            m=None
            for x in t:
                if x==2: m=0; break
                if x==10: m=1; break
                if x!=6: break
            if m is None: return 'UNFIT',hist,flag
            out,rem,h,s=run_pass([],'B',4,m,t)
        if h: return 'HALT',hist,flag
        t=out+rem
        if not rem:
            ticks+=1; m2=tail(t); hist.append((len(t)-m2,tuple(t[m2-6:m2])))
    return 'ok',hist,flag
PER=((22,4),(27,3),(4,2))
def regimes(hist):
    """maximal periodic stretches (period, gain, first tick, last tick) of at least 3 periods"""
    res=[]; i=0; T=len(hist)
    while i<T:
        best=None
        for per,gain in PER:
            k=i
            while k+per<T and hist[k+per][0]-hist[k][0]==gain and hist[k+per][1]==hist[k][1]: k+=1
            if k-i>=2*per and (best is None or k>best[3]): best=(per,gain,i,k+per-1)
        if best: res.append(best); i=best[3]+1
        else: i+=1
    return res


def trial(tape, T=2500):
    st, hist, flag = sim(tape, T)
    if st != 'ok':
        return st, len(hist)
    rg = regimes(hist)
    out = []
    for a, b in zip(rg, rg[1:]):
        w = ' '.join(map(str, hist[a[3]][1])).replace(' 0', ' .')
        out.append((a[0], (a[3]-a[2]+1)//a[0], w, b[2]-a[3]-1, b[0], hist[b[2]][0]-hist[a[3]][0]))
    return out[0] if out else None, flag


if __name__ == '__main__':
    print('22-cycle boundary: triples, then 30 sixes, then the word 14 2 4')
    for t in range(40, 58):
        print(' t =', t, trial([6]*20+[10,2,6]*30+[2,0,3]+[10,2,6]*t+[6]*30+[14,2,4]+[1]*900))
    print('27-cycle boundary: triples up to the word 10 12 5')
    for t in range(40, 55):
        print(' t =', t, trial([6]*20+[10,2,6]*30+[2,0,3]+[10,6,2]*t+[10,12,5]+[1]*900))
