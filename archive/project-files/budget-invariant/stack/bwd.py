import itertools, subprocess, pickle, sys
NV=range(0,6); MV=range(0,8); RV=range(0,8)
levels=[(n,m) for n in NV for m in MV]
S=[(a,) for a in levels]+[(a,b) for a in levels for b in levels]
R=[()]+[(a,) for a in RV]+[(a,b) for a in RV for b in RV]+[(a,b,c) for a in RV for b in RV for c in RV]
cfgs=[(s,r) for s in S for r in R]
print(len(cfgs), file=sys.stderr)
inp=''.join(' '.join(f'{n} {m}' for n,m in s)+' | '+' '.join(map(str,r))+'\n' for s,r in cfgs)
out=subprocess.run(['/tmp/ev'],input=inp,capture_output=True,text=True).stdout.splitlines()
def norm(line):
    if line in('HALT','EDGE','MAX'): return line
    a,b=line.split('|'); a=list(map(int,a.split())); b=tuple(map(int,b.split()))
    s=tuple((a[i],a[i+1]) for i in range(0,len(a),2))
    # drop trailing empty levels (0,0) at the far end (blank)
    while len(s)>1 and s[-1]==(0,0): s=s[:-1]
    return (s,b)
nxt={c:norm(o) for c,o in zip(cfgs,out)}
pickle.dump(nxt,open('bwd_nxt.pkl','wb'))
