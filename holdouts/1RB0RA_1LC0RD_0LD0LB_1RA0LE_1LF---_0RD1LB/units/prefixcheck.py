import sys, os, pickle; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from prefix import *
rows=[]
for line in open(sys.argv[1]):
    f=line.split()
    if int(f[0])<1e6: continue
    rows.append((int(f[0]),parse(f[1:])))
m=int(sys.argv[2]); used={}; agree=0; stops=[]; mism=0
i=0
while i<len(rows)-1:
    U,G=rows[i][1]
    if len(U)<m: i+=1; continue
    c=['11']+[ustr(u) for u in U[:m]]; g=[G[0]-1]+G[1:m]
    k=0
    try:
        for k2,(cc,gg) in enumerate(run_prefix(c,g,2*(len(rows)-1-i),used)):
            if k2%2==0: continue
            k=k2//2+1
            U2,G2=rows[i+k][1]
            exp=(tuple(['11']+[ustr(u) for u in U2[:m]]), tuple([G2[0]-1]+G2[1:m]))
            if (cc,gg)!=exp: mism+=1; stops.append((rows[i+k][0],'mismatch')); k-=1; break
            agree+=1
    except GapClosed as e: stops.append((rows[i+k][0],str(e)))
    except Halt as e: stops.append((rows[i+k][0],'HALT in table')); 
    i+=max(k,0)+1
print("m=%d: visits reproduced %d of %d; restarts %d (mismatches %d); table entries %d"%(m,agree,len(rows)-1,len(stops),mism,len(used)))
import collections
print(collections.Counter(s[1] for s in stops).most_common(8))

