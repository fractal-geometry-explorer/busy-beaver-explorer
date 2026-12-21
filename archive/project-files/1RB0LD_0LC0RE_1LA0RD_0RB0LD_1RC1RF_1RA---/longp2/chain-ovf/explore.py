import sys,collections
sys.path.insert(0,'/tmp/w/bt')
from btable import *
REGIONS=[('1010',0),('110',0),('110',1),('110',2)]
K0=('D',3,'')
todo=[K0]; seen={K0:'far end top run'}; table=[]
while todo:
    K=todo.pop(0)
    for rw,j in REGIONS:
        if rw=='1010' and j>0: continue
        for o in run_all(rw,j,K):
            if 'bad' in o: table.append((K,rw,j,o['choices'],'BAD',o['bad'])); continue
            sp=split(o['cells'],o['xp']) if o['broken'] else None
            if not o['broken']:
                table.append((K,rw,j,o['choices'],'NOBREAK',o['ex'])); continue
            if o['normal']:
                out=('absorbed',)+tuple((u,PN[ty]) for u,ty,rows in sp)
                table.append((K,rw,j,o['choices'],o['ex'],o['xlog'],o['cells'],out,[r for _,_,r in sp]))
                continue
            a=o['ex'][-1][1]
            for u,ty,rows in sp[:1]:
                K2=(a,ty,u)
                table.append((K,rw,j,o['choices'],o['exp'],o['ex'],o['xlog'],o['cells'],K2,rows))
                if K2 not in seen: seen[K2]=(K,rw,j); todo.append(K2)
for t in table: print(t)
print(len(seen),'kinds:',list(seen))
