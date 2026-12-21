import sys,re
from sim3 import *
from trace import rle
def trace(m,word,maxn=10**7,minlen=12):
    T=parse(m); tape=dict((i,int(c)) for i,c in enumerate(word) if c=='1'); h=0;q='E';n=0;lastd=None;lastpos=0;lastn=0
    def show(tag):
        lo=min(min(tape),h); hi=max(max(tape),h)
        st=''.join(('[%s>'%q if i==h else '')+str(tape.get(i,0)) for i in range(lo-1,hi+2))
        print(n, tag, rle(st))
    while n<maxn:
        s=tape.get(h,0); t=T[(q,s)]
        if t is None: show('HALT'); return
        w,d,q2=t
        if d!=lastd:
            if abs(h-lastpos)>=minlen: show('turn(after %s sweep %d)'%('R' if lastd==1 else 'L',abs(h-lastpos)))
            lastpos=h
        lastd=d
        if w: tape[h]=1
        else: tape.pop(h,None)
        h+=d;q=q2;n+=1
        if q=='E' and h<min(tape): show('END'); print(decode(''.join(str(tape.get(i,0)) for i in range(h,max(tape)+1)))); return
if __name__=='__main__':
    trace(M3 if sys.argv[1]=='3' else M2, eval(sys.argv[2]), minlen=int(sys.argv[3]) if len(sys.argv)>3 else 12)
