import sys,random,collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/py')
import zonemap as Z
random.seed(int(sys.argv[2])); c=collections.Counter(); mx=0
for t in range(int(sys.argv[1])):
    W=(1,); hist=[]
    for st in range(int(sys.argv[3])):
        p=random.randint(0,1); hist.append(p)
        if len(W)>int(sys.argv[4]): c['big']+=1; break
        r=Z.step_map(W,10**9+p)
        if len(r)==1:
            c[r[0]]+=1; print('FOUND',r[0],hist,Z.show(W),flush=True); break
        W=r[0]; mx=max(mx,len(W))
    else: c['survive']+=1
print(c,'max wall',mx)
