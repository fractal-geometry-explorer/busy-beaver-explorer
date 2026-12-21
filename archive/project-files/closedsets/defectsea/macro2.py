import collections
R=[]
for l in open('/tmp/dca/r1.txt'):
    p=l.split(); s=p[4]
    if len(s)%2==0 and all(s[k:k+2] in('10','00') for k in range(0,len(s),2)):
        b=[1 if s[k:k+2]=='00' else 0 for k in range(0,len(s),2)]
        if not R or R[-1][3]!=b: R.append((int(p[1]),p[2],int(p[3]),b))
T={('F',0):(0,'F'),('F',1):(1,'B'),('B',0):(0,'E'),('B',1):(0,'E'),('E',0):(0,'D'),('D',0):(1,'B'),('D',1):(0,'F')}
def run(a,st,skip):
    out=[None]*len(a); stop=None
    for i in range(len(a)-1-skip,-1,-1):
        if (st,a[i]) not in T: stop=i; break
        o,st=T[(st,a[i])]; out[i]=o
    return out,stop
res=collections.Counter()
for st0 in 'FBED':
  for skip in range(0,3):
    good=0;tot=0
    for k in range(3,len(R)-1):
        a=R[k][3]; b=R[k+1][3]
        out,stop=run(a,st0,skip)
        if stop is not None and stop>6: continue
        tot+=1
        for d in range(-6,7):
            idx=[i for i in range(8,len(a)-6) if out[i] is not None and 0<=i+d<len(b)]
            if idx and all(out[i]==b[i+d] for i in idx): good+=1;break
    print(st0,skip,good,tot)
print('---')
cnt=collections.Counter()
for k in range(3,len(R)-1):
    a=R[k][3]; b=R[k+1][3]
    ok=[]
    for st0 in 'FBED':
        out,stop=run(a,st0,0)
        for d in range(-6,7):
            idx=[i for i in range(8,len(a)-6) if out[i] is not None and 0<=i+d<len(b)]
            if len(idx)>10 and all(out[i]==b[i+d] for i in idx): ok.append((st0,d));break
    same = any(a[i]==b[i+d] for d in [0] for i in range(1))
    ident=None
    for d in range(-6,7):
        idx=[i for i in range(4,len(a)-4) if 0<=i+d<len(b)]
        if idx and all(a[i]==b[i+d] for i in idx): ident=d;break
    cnt[(''.join(map(str,a[-4:])), tuple(ok), ident is not None)]+=1
for k,v in sorted(cnt.items(), key=lambda x:-x[1])[:20]: print(v,k)
print('===')
fails=collections.Counter(); ex=0
for k in range(3,len(R)-1):
    a=R[k][3]; b=R[k+1][3]
    if a[-1]!=1: continue
    out,stop=run(a,'B',0)
    good=False
    for d in range(-6,7):
        idx=[i for i in range(8,len(a)-6) if out[i] is not None and 0<=i+d<len(b)]
        if len(idx)>10 and all(out[i]==b[i+d] for i in idx): good=True;break
    if not good:
        fails[(stop is not None, stop if stop is None else min(stop,30), len(b)-len(a))]+=1
        if ex<2 and stop is None:
            ex+=1; print(''.join(map(str,a[-60:]))); print(''.join(map(str,b[-60:]))); print(''.join('.' if o is None else str(o) for o in out[-60:]))
print(fails)
