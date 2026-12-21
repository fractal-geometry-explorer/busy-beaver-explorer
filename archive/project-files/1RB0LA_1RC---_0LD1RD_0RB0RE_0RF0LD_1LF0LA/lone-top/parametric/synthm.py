exec(open('/tmp/gc/rpn.py').read())
import itertools
A=['m','0','1','2','3','P0','P2','PM','F4']; NS={'P0','P2','PM','F4'}
L=int(__import__('sys').argv[1])
STD3=set(['m','0','1','2'])
def stuckpair(p,c): return c not in STD3 and (p,c) not in THRU and (p,c) not in RST
W=set()
for n in range(1,L+1):
    for w in itertools.product(A,repeat=n):
        if w[0] not in ('m','0','1','2'): continue
        if sum(x in NS for x in w)>1: continue
        W.add(w)
S=set(w for w in W if not any(stuckpair(w[i],w[i+1]) for i in range(len(w)-1)))
changed=True; it=0
while changed:
    changed=False; it+=1; rem=[]
    for w in S:
        okw=True
        for i in range(len(w)-1):
            pc=(w[i],w[i+1])
            if pc in THRU or pc in RST:
                a,b=(THRU.get(pc) or RST.get(pc))
                w2=w[:i]+(a,b)+w[i+2:]
                if w2 not in S: okw=False;break
                if pc in RST and i>0 and w[:i]+(a,) not in S: okw=False;break
                pass
        # prefix closure
        if okw and len(w)>1 and w[:-1] not in S: okw=False
        if not okw: rem.append(w)
    if rem: changed=True; S-=set(rem)
print('L',L,'iters',it,'|S|',len(S),'of',len(W))
import pickle; pickle.dump(S,open(f'/tmp/gc/SM{L}.pkl','wb'))
