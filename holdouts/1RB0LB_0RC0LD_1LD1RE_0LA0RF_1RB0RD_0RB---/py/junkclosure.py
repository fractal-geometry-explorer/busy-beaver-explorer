"""junkclosure.py MAXTOKENS MAXCOUNT: every dangerous junk word of py/junkshapes.py (a doubler D, then up to MAXTOKENS
tokens A/B, the junk round's count in its window and a third round able to meet 111), then the next round with every
lead-in (0, 10, 00) and every count 1..MAXCOUNT, by the word pass with the rules of lean/Word.lean and any other
visit to 111 simulated directly on the machine.  Reports halts, which 111 visits were met, and the word afterwards:
clean (no two 1s side by side), or which 11 pairs are left (offsets from the word's last 1).
python3 py/junkclosure.py 5 2048: 608 words, 3,735,552 cases, no halt; the 111 visit met is always 111000000
(lean/Word.lean vis_111e) and the word comes out clean in exactly those 3,707,200 cases; the rest are rounds whose
count runs out before the junk (the junk stays, sometimes with a new 11 where the count ran out).
python3 py/junkclosure.py MAXTOKENS 0 DLO DHI: only next-round counts 2n+DLO .. 2n+DHI (n = the junk round's count),
the spread between consecutive rounds that the run shows (DLO = -6, DHI = 10)."""
import sys, itertools
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import junkshapes as J
from endbfs_direct import direct_visit
def pas(t,pos,n,stat):
    while n>0:
        if len(t)<=pos+12: t.extend([0]*64)
        w=t
        if w[pos]==0: w[pos]=1; n-=1
        elif w[pos+2]==0: m=n-1; w[pos]=m&1; w[pos+1]=0; n=1+m//2; pos+=3
        elif w[pos+1]==0 and w[pos+3]==0: n*=2; pos+=4
        elif w[pos+1]==0: w[pos]=0; w[pos+2]=0; w[pos+3]=1; n-=1
        else:
            if w[pos+3]==1: return 'halt'
            if w[pos+4]==1: w[pos+1]=0; n-=1; stat['11101']+=1
            else:
                key=''.join(map(str,w[pos:pos+9]))
                r=direct_visit(w,pos)
                if r!='ok': return r
                stat['direct:'+key]=stat.get('direct:'+key,0)+1; n-=1
    return ('stop',pos)
def last1(t):
    e=len(t)
    while e and t[e-1]==0: e-=1
    return e-1
REAL=len(sys.argv)>4; DLO,DHI=(int(sys.argv[3]),int(sys.argv[4])) if REAL else (0,0)
L=int(sys.argv[1]) if len(sys.argv)>1 else 5
N2=int(sys.argv[2]) if len(sys.argv)>2 else 4096
stat={'11101':0}; bad=[]; nshape=0; ncase=0; after=__import__('collections').Counter()
for k in range(1,L+1):
  for w in itertools.product('AB',repeat=k):
    for l in ('10','00','0'):
      toks=['D']+list(w)
      for n,t in J.junkset(l,toks,2**(k+3)):
        if not J.danger(t,2**(k+4)): continue
        nshape+=1
        for l2 in ('0','10','00'):
          for n2 in ([x for x in range(2*n+DLO,2*n+DHI+1) if x>=1] if REAL else range(1,N2+1)):
            u=list(J.LS[l2])+t[:]+[0]*80
            r=pas(u,0,n2,stat); ncase+=1
            if r in ('halt','bad'): bad.append((l,toks,n,l2,n2,r)); continue
            e=last1(u)
            pairs=[i for i in range(e) if u[i] and u[i+1]]
            # classify: clean, or the only 11 is a stop junk at the word end (stop cell + the last 1)
            if not pairs: after['clean']+=1
            elif pairs==[e-1] and r[1]==e-1: after['new end junk (stop next to the last 1)']+=1
            else: after['other: 11 at '+str([p-e for p in pairs])]+=1
print('dangerous junk words', nshape, 'cases', ncase)
print('halts/stuck', len(bad), bad[:5])
print(dict(after))
print({k:v for k,v in stat.items()})
