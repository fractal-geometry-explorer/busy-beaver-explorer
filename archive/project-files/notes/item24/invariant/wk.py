import random,sys
from kp import expand
from tok import tokl
random.seed(int(sys.argv[2])); K=int(sys.argv[1])
lines=open('/tmp/i24/allb.txt').readlines()
T={'t0':'1000','t1':'1100','t2':'0100','z0':'0','z1':'1'}
out=open('/tmp/i24/wk.txt','w'); meta=open('/tmp/i24/wk.meta','w'); c=0
while c<1500:
    l=random.choice(lines); a,b=l.split(': ',1); L,R=b.rstrip('\n').split('|')
    t=tokl(expand(L))
    if not t or 'z' not in t: continue
    toks=t.split()[1:]; items=[]; pend=0
    for x in toks:
        if x.startswith('a'): pend=int(x[1:]); continue
        items.append([x,pend]); pend=0
    dig=[i for i,it in enumerate(items) if it[0].startswith('t')]
    if not dig: continue
    ch=dig if K>=99 else random.sample(dig,min(K,len(dig))); olds=[items[j][1] for j in ch]
    for j in ch: items[j][1]=random.randint(0,3)
    s='100'+''.join('10'*k+T[x] for x,k in items)+'10'*pend
    out.write(s+' '+(expand(R) or '-')+'\n'); meta.write('%s|%s|%s\n'%([(j,o,items[j][1]) for j,o in zip(ch,olds)],' '.join('%s%d'%(x,k) for x,k in items),t)); c+=1
