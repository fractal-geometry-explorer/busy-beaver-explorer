# Is the left edge protected locally?  Take the real edge zone (first N cells from the leftmost visited cell) each time
# the head leaves it to the right, put every 00-free filler of m cells after it, and send a left-moving head in from
# the right in the travelling state of the leftward sweep, standing on a 0.  Count the runs that halt before the head
# leaves on the right.  (Left edge only.)
# usage: python3 filt.py MACHINE N m STEPS [STATE=B]
import sys,itertools
from coltree import parse
M=sys.argv[1];N=int(sys.argv[2]);m=int(sys.argv[3]);STEPS=int(float(sys.argv[4]));ENTRY='ABCDEF'.index(sys.argv[5]) if len(sys.argv)>5 else 1
T=parse(M);tape={};p=0;st=0;lo=0;zones={}
for n in range(STEPS):
    tr=T[(st,tape.get(p,0))]
    tape[p]=tr[0];q=p+tr[1];st=tr[2]
    if q<lo: lo=q
    if p==lo+N-1 and q==lo+N and n>1000:
        z=tuple(tape.get(lo+i,0) for i in range(N));zones.setdefault(z,[0,n]);zones[z][0]+=1
    p=q
print(len(zones),'zone words')
for z,(c,f) in sorted(zones.items(),key=lambda kv:-kv[1][0])[:12]: print(c,f,''.join(map(str,z)))
tot=0;halt=0;ex=[]
for z in zones:
    for fill in itertools.product((0,1),repeat=m):
        w=list(z)+list(fill)
        if any(w[i]==0 and w[i+1]==0 for i in range(N-1,len(w)-1)): continue
        for s in (ENTRY,):
            if w[-1]!=0: continue
            t=dict(enumerate(w));p=len(w)-1;st=s;k=0;out=None
            while k<20000:
                tr=T[(st,t.get(p,0))]
                if tr is None: out='HALT';break
                if k==0 and tr[1]!=-1: out='skip';break
                t[p]=tr[0];p+=tr[1];st=tr[2];k+=1
                if p>=len(w): out='exit';break
            if out=='skip': continue
            tot+=1
            if out=='HALT':
                halt+=1
                if len(ex)<8: ex.append((''.join(map(str,z)),''.join(map(str,fill)),'ABCDEF'[s],k))
            elif out is None: print('long',z,fill,s)
print(tot,'runs',halt,'halt')
for e in ex: print(e)
