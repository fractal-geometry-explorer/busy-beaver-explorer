#!/usr/bin/env python3
"""The two boundary cycles of 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB as closed rules on runs.

Run-level model as in c/rsim.cpp (tape = runs of 1s separated by single 0s, 0 = an empty run).
The tape is  bulk W 1^N.  A pass that starts at an empty run inside the window is simulated as it is.
When the window holds no empty run the next pass is a far pass: it starts left of the window and enters
in one of the two modes that cross 6s unchanged, F = (B, 4 pending, next run whole) and
O = (B, 4 pending, first 1 of the next run used). Far passes alternate F, O.

cycle() looks for a return of the same boundary word with the same next mode, and reports the ticks
and the gain of the tail. 'safe' means that no pass looked at the first 6 runs of the window outside
the two modes and that every pass that reached the last 6 runs of the tail crossed them in the state
(B, 1 pending), so the same computation is valid for every longer bulk and every longer tail.

    python3 cycles.py
"""
def run_pass(prefix, st, p, e, rest, watch=None):
    """watch: index into rest; records head state when about to read rest[watch]"""
    out=list(prefix); i=0; n=len(rest); seen=None
    while True:
        if watch is not None and i==watch: seen=(st,p,e,len(out))
        k = rest[i] if i<n else 0
        i+=1
        if e: k-=1; e=0
        while True:
            if st=='B':
                while k>=3: out.append(p+2); p=0; k-=3
                if k==0:
                    if p==0:
                        l=out.pop(); p=l+2; break
                    out.append(p); return out, list(rest[i:]), False, seen
                if k==1: out.append(p); p=1; break
                r1 = rest[i] if i<n else 0
                if r1>=1: p+=4; e=1; break
                r2 = rest[i+1] if i+1<n else 0
                if r2<1: return out,[],True,seen
                out.append(p+2); p=2; i+=1; st='F'; e=1; break
            else:
                if k>=1: out.append(p); p=0; k-=1; st='B'; continue
                r1 = rest[i] if i<n else 0
                if r1>=1: p+=2; e=1; st='B'; break
                r2 = rest[i+1] if i+1<n else 0
                if r2<1: return out,[],True,seen
                out.append(p); p=2; i+=1; e=1; st='F'; break
def load(f): return [0 if x=='.' else int(x) for x in open(f).read().split()]
def tail(t):
    j=len(t)
    while j and t[j-1]==1: j-=1
    return j
def step(t, watchback=None):
    """one pass from rightmost dot. returns new tape, info"""
    j=len(t)-1
    while t[j]!=0: j-=1
    m=tail(t)
    w=None
    if watchback is not None and m-watchback>j+1: w=m-watchback-(j+1)
    out,rem,h,seen=run_pass(t[:j-1],'B',t[j-1]+2,0,t[j+1:],w)
    return out+rem, dict(start=j,region=m,tick=(len(rem)==0),halt=h,seen=seen,outlen=len(out))
MARG=6
def cycle(t, P, alt=0, maxticks=120, N0=None):
    t=list(t); ticks=0; safe=True; log=[]; seen={}
    while ticks<maxticks:
        j=len(t)-1
        while j>=0 and t[j]!=0: j-=1
        if j>=0:
            if j-1<MARG: safe=False
            out,rem,h,s=run_pass(t[:j-1],'B',t[j-1]+2,0,t[j+1:],len(t)-MARG-(j+1))
        else:
            m=alt; alt=m^1
            out,rem,h,s=run_pass([],'B',4,m,t,len(t)-MARG)
            log.append((ticks,'FO'[m]))
        if h: return ('HALT',ticks)
        if s is not None and s[:3]!=('B',1,0): safe=False
        if len(out)<MARG: safe=False
        t=out+rem
        if not rem: ticks+=1
        m2=tail(t)
        if 0 in t: continue
        reg=t[:m2]
        key=(tuple(reg[-20:]),alt)
        if key in seen:
            t0,r0,n0,l0=seen[key]
            L=min(len(r0),len(reg))-P
            if reg[-L:]==r0[-L:] and all(reg[i]==reg[i+P] for i in range(2*P)):
                return dict(res='CLOSED',ticks=ticks-t0,bulk=len(reg)-len(r0),tail=len(t)-m2-n0,word=reg[-12:],modes=''.join(l[1] for l in log[l0:]),at=[l[0]-t0 for l in log[l0:]],safe=safe)
        else: seen[key]=(ticks,reg,len(t)-m2,len(log))
    return ('OPEN',safe,log)

if __name__ == '__main__':
    print('sea of 6s, F first:        ', cycle([6]*14+[1]*60, 1, 0))
    print('sea of 6s, O first:        ', cycle([6]*14+[1]*60, 1, 1))
    print('triples with word 10 12 5: ', cycle([10,6,2]*9+[10,12,5]+[1]*80, 3, 1, maxticks=200))
