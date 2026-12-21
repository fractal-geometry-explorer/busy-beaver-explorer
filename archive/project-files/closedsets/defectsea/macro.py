import collections,sys
R=[]
for l in open('/tmp/dca/r1.txt'):
    p=l.split(); s=p[4]
    clean = len(s)%2==0 and all(s[k:k+2] in('10','00') for k in range(0,len(s),2))
    if clean: R.append((int(p[1]),p[2],int(p[3]),[1 if s[k:k+2]=='00' else 0 for k in range(0,len(s),2)]))
T={('F',0):(0,'F'),('F',1):(1,'B'),('B',0):(0,'E'),('B',1):(0,'E'),('E',0):(0,'D'),('D',0):(1,'B'),('D',1):(0,'F')}
def run(a):
    st='F'; out=[None]*len(a); stop=None
    for i in range(len(a)-1,-1,-1):
        if (st,a[i]) not in T: stop=i; break
        o,st=T[(st,a[i])]; out[i]=o
    return out,stop
stat=collections.Counter(); shifts=collections.Counter()
for k in range(3,len(R)-1):
    a=R[k][3]; b=R[k+1][3]
    out,stop=run(a)
    best=None
    for d in range(-5,6):   # b[i+d] ~ out[i]
        idx=[i for i in range(len(a)) if out[i] is not None and 0<=i+d<len(b) and 3<=i<len(a)-3]
        if len(idx)<5: continue
        m=sum(out[i]!=b[i+d] for i in idx)
        if best is None or m<best[0]: best=(m,d,len(idx))
    if best is None: continue
    kind='stop' if stop is not None else 'full'
    stat[(kind,best[0]==0)]+=1; shifts[(kind,best[1],len(b)-len(a))]+=1
print(stat); print(shifts.most_common(12))
print('---')
st2=collections.Counter()
for k in range(3,len(R)-1):
    a=R[k][3]; b=R[k+1][3]
    out,stop=run(a)
    # identity test
    ident=None
    for d in range(-5,6):
        idx=[i for i in range(3,len(a)-3) if 0<=i+d<len(b)]
        if idx and all(a[i]==b[i+d] for i in idx): ident=d;break
    st2[('stop' if stop is not None else 'full', 'stopidx<=4' if stop is not None and stop<=4 else 'deep' if stop is not None else '-', 'identity' if ident is not None else 'changed')]+=1
print(st2)
