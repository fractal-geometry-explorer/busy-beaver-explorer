import sys,pickle,json
sys.path.insert(0,'/tmp/inv/cl'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
from fix import DFA
import gfp, phasemap as P
S={t:DFA(*v) for t,v in pickle.load(open('/tmp/inv/cl/gfp_S.pkl','rb')).items()}
def ok(w,K,Z):
    t=(gfp.absv(K),gfp.absv(Z))
    if t not in S: return 'tag-missing'
    D=S[t]; return D.run(D.i,list(reversed(list(w)))) in D.F
print("blank start (w empty, K2, Z1):", ok(b"",2,1))
res={}
for n,t,K,Z,w,c in P.phases():
    res[n]=ok(w,K,Z)
    if n>=int(sys.argv[1]): break
print("phase starts 1..",sys.argv[1],"accepted:",sum(1 for v in res.values() if v is True),"of",len(res), [n for n,v in res.items() if v is not True][:20])
for f in ['/mnt/project-files/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/invariant/phase376.json','/mnt/project-files/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/phasemap_ckpt_phase800.json']:
    d=json.load(open(f)); print(f.split('/')[-1], ok(bytes.fromhex(d['w']),int(d['K']),int(d['Z'])))
