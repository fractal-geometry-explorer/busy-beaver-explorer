"""Wall distances: for each wall 2.3 more than 120 tokens from the far end, the W's to the next digit on either side.
usage: XPF=path/to/xpass_fast python3 py/wall_gaps.py A|E PASS1,PASS2,... (increasing)
"""
import os,subprocess,sys
S=sys.argv[1]; pts=list(map(int,sys.argv[2].split(',')))
o=subprocess.run([os.environ.get('XPF','./xpass_fast'),S,str(max(pts)+2),'-tok','-at',','.join(map(str,pts))],capture_output=True,text=True,timeout=6000).stdout
for line in o.splitlines():
    if not line.startswith('AT'): continue
    v=list(map(int,line.split('|')[0].split()[3:])); t=int(line.split()[1])
    runs=[tuple(v[i:i+3]) for i in range(0,len(v),3)]
    toks=[]
    for p,q,n in runs: toks+=[(p,q)]*n
    # far first; for each wall: W count to previous non-W token (farther) and next non-W (nearer)
    idx=[i for i,x in enumerate(toks) if x!=(2,2)]
    res=[]
    for j,i in enumerate(idx):
        if toks[i]!=(2,3) or j==0 or j==len(idx)-1: continue
        far=i-idx[j-1]-1; near=idx[j+1]-i-1
        res.append((i,far,near,toks[idx[j-1]],toks[idx[j+1]]))
    deep=[r for r in res if r[0]>120]
    print(t,'walls',len(res),'beyond token 120:',len(deep),'min W to farther',min((r[1] for r in deep),default=None),'min W to nearer',min((r[2] for r in deep),default=None))
    print('   closest:',sorted(deep,key=lambda r:min(r[1],r[2]))[:4])
