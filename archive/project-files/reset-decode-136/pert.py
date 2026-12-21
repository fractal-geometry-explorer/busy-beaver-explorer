import subprocess,sys
TM=sys.argv[1]; snapf=sys.argv[2]; nsteps=sys.argv[3]; lo=int(sys.argv[4]); hub=int(sys.argv[5]); w=int(sys.argv[6]); words=sys.argv[7].split(','); side=sys.argv[8]
t,st,h,s=open(snapf).read().split()
def run(flips):
    o=subprocess.run(['./rf',TM,snapf,nsteps]+[str(f) for f in flips],capture_output=True,text=True).stdout.split()
    if o[0]=='HALT': return None
    return int(o[3]), o[4], int(o[2])   # base offset (lo-base), cells, head
b=run([])
for j in range(1,40):
    if side=='L': c0=hub-lo-2-w*j   # index of digit j block start
    else: c0=hub-lo+5+w*(j-1)
    if c0<0 or c0+w>len(s): break
    wd=s[c0:c0+w]
    diff=[k for k in range(w) if words[0][k]!=words[1][k]]
    if wd not in words: print(j,wd,'not a digit'); continue
    r=run([c0+k for k in diff])
    if r is None: print(j,'HALT'); continue
    # align tapes: absolute index = off + i
    o1,c1,_=b; o2,c2,_=r
    A={o1+i:ch for i,ch in enumerate(c1)}; B={o2+i:ch for i,ch in enumerate(c2)}
    ks=sorted(set(A)|set(B)); d=[k for k in ks if A.get(k,'0')!=B.get(k,'0')]
    # report in my coordinates: index k -> lo + k (both relative to snapshot base)
    print(j, wd, 'flip at', lo+c0, ' diffs:', len(d), 'range', (lo+min(d), lo+max(d)) if d else None)
