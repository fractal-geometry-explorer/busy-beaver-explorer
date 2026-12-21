# catalogue sweep transitions on the orbit (blocks cut down to 16/17 keeping parity)
import sys, re, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py')
from roundmap import nxt
import eng
def comp(s):
    s=re.sub(r'(?:0111){2,}', lambda m:' b^%d '%(len(m.group(0))//4), s)
    s=re.sub(r'(?:01){2,}', lambda m:' a^%d '%(len(m.group(0))//2), s)
    return ' '.join(s.split())
def cut(x, T=16): return x if x < T else T + (x - T) % 2
def checkpoints(bl):
    s=[0,1]+[0,1]*bl[0]; seps=[]
    for x in bl[1:]:
        seps.append(len(s)); s+= [1,1,0]+[0,1]*x
    end=len(s)
    tape=dict((i,1) for i,b in enumerate(s) if b); h=0;q='E';n=0;mx=0; k=0; out=[]
    while True:
        t=eng.TR[(q,tape.get(h,0))]
        if t is None: out.append(('HALT',)); return out
        w,d,q=t
        if w: tape[h]=1
        else: tape.pop(h,None)
        h+=d; n+=1
        if h>mx:
            mx=h
            if k<len(seps) and h==seps[k]+3:
                out.append((k+1,q,''.join(str(tape.get(i,0)) for i in range(0,h)))); k+=1
            if h==end:
                out.append(('end',q,''.join(str(tape.get(i,0)) for i in range(0,h)))); return out
def tail(s, nb=40):
    return comp(s[-nb:]) if len(s)>nb else '|'+comp(s)
if __name__=='__main__':
    N=int(sys.argv[1]); bl=[0,0,2]; C=collections.Counter(); ex={}
    for r in range(N):
        bl=nxt(bl)
        if r<30: continue
        c=[cut(x) for x in bl]
        cps=checkpoints(c)
        prev=None
        for i,cp in enumerate(cps):
            if cp[0]=='HALT': break
            key=(cp[0] if cp[0]=='end' else ('first' if i==0 else 'mid'), cp[1], tail(cp[2],30))
            C[key]+=1
    for k,v in sorted(C.items(), key=lambda kv:-kv[1]): print(v, k)
