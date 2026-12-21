from rm import *
from multiprocessing import Pool
import sys
# single run-out at level i (index from the right), all other blocks large; neighbour residues varied
i=int(sys.argv[1]); m=i+2
def job(a):
    v,rl,rr=a
    ws=[]
    for j in range(m):
        idx=m-1-j
        if idx==i: ws.append(v)
        else:
            r = rl if idx==i+1 else (rr if idx==i-1 else idx%4)
            ws.append(3*D(idx)+40+4*idx+r)
    st,res=R(ws,maxsteps=10**11)
    return a,ws,st,res
args=[(v,rl,rr) for v in range(D(i)+8) for (rl,rr) in ((0,0),(1,1),(2,3),(3,2))]
cnt={}
with Pool(4) as p:
    for a,ws,st,res in p.imap(job,args,chunksize=4):
        key='list' if res is not None else st.split()[0]
        if res is not None and any(not isinstance(x,int) for x in res): key='ODD'
        cnt[key]=cnt.get(key,0)+1
        print(a, ws, st if res is None else res, flush=True)
print('SUMMARY level',i,cnt)
