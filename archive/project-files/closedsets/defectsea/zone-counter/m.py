import sys,collections
T={('F',0):(0,'F'),('F',1):(1,'B'),('B',0):(0,'E'),('B',1):(0,'E'),('E',0):(0,'D'),('D',0):(1,'B'),('D',1):(0,'F')}
R=[]
for l in open(sys.argv[1]):
    p=l.split()
    if len(p)<3 or '|' in p[2]: continue
    s=p[2]
    if set(s)<=set('.D'): R.append((int(p[0]),[1 if ch=='D' else 0 for ch in s]))
def run(a):
    st='B'; out=[]
    for i in range(len(a)-1,-1,-1):
        if (st,a[i]) not in T: return None,i,st
        o,st=T[(st,a[i])]; out.append(o)
    return out[::-1],-1,st
cnt=collections.Counter()
for k in range(len(R)-1):
    a=R[k][1]; b=R[k+1][1]
    out,stop,st=run(a)
    if out is None: cnt[('TB',stop)]+=1; continue
    d=len(b)-len(a)
    # compare b[d:] with out
    ok = b[d:]==out
    # try right end diff
    key=(st,d,ok, ''.join(map(str,b[:d])))
    if not ok:
        diff=[i for i in range(len(out)) if b[d+i]!=out[i]]
        key=key+(tuple(i-len(out) for i in diff[:4]),)
    cnt[key]+=1
for k,v in sorted(cnt.items(),key=lambda x:-x[1]): print(v,k)
