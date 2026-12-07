# junkmargin.py: for every round of c/junkpair.c output, the junk window of lean/JunkShapes.lean and how far the
# run stays from it.  j = tokens of the round before behind the first B after its last D (the next round reads that B
# as its last doubler, sending an even count c on); junk iff 2^j <= c < 2^(j+1), dangerous iff also c != 2^j.
# Prints, per j, the number of rounds and the closest approaches (distance to the window, c, round), and the junk
# events with their shape.  Checks the window against the real stop (MISMATCH must stay 0).
# usage: python3 py/junkmargin.py pair.txt
import sys, collections, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from junkshapes import tape, pas, LS
stats=collections.Counter(); near=collections.defaultdict(list); junkev=[]
for line in open(sys.argv[1]):
    f=line.split()
    if len(f)<8: continue
    r,d,w,bty,n,junk,dd,zz=f; r=int(r); n=int(n); dd=int(dd); zz=int(zz); d=int(d); junk=int(junk)
    if w=='_' or 'B' not in w: stats['noB']+=1; continue
    i=w.index('B'); j=len(w)-i-1
    if n<=0 or n>10**15: stats['bigcount']+=1; continue
    l = '0' if dd==1 else ('00' if zz else '10')
    toks=['D']+list(w)
    t,P=tape(l,toks); out=[]
    q=pas(t,0,n,out)
    # position of the first B token of w in the window
    pos=len(LS[l])+4+3*i
    blk=[o for o in out if o[0] in (pos-1,pos-2)]
    if not blk or blk[0][1]!='D':
        stats['firstB-not-doubler(or stopped before)']+=1
        if junk: junkev.append((r,'odd',line.strip()))
        continue
    c=2*blk[0][2]
    lo,hi=2**j,2**(j+1)-1
    inwin= lo<=c<=hi
    stats[('j',min(j,8))]+=1
    if inwin != (junk==1 and d==-1): stats['MISMATCH']+=1
    dist = 0 if inwin else (lo-c if c<lo else c-hi)
    near[min(j,8)].append((dist,c,r))
    if inwin: junkev.append((r,j,c,'safe' if c==lo else 'DANGER'))
print(dict(stats))
for j in sorted(near):
    L=sorted(near[j])[:6]
    print('j=',j,'rounds',len(near[j]),'closest (dist,c,round):',L)
print('junk events:',junkev)
