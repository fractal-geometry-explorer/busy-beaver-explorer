"""Greatest fixed point for 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA with K,Z exact below T=24 (mod 8 above) and a
sweeps-since-phase-change counter c (0,1,2+). Tags: abstract closure of the tags the real run visits from phase 5 on.
Seeds: J on c=2 tags with K=1,2 mod 4 and Z=1 mod 4; ALL on c<2 tags with Z=1 mod 4; EMPTY elsewhere
(the real run only has Z = 1 mod 4 and K = 1,2 mod 4 at c=2). Any fixed point is sound; useful if it holds the real run."""
import os,sys,time,pickle,json
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import gfpc24 as gfp, ng2, full4
from fix import DFA, ALL, minimize, normalize, intersect, equal
from multiprocessing import Pool
NONE=gfp.NONE
CK=os.environ.get('LR_CKPT','/tmp/inv/cl/ck24'); os.makedirs(CK,exist_ok=True)
SP=os.path.join(CK,'S.pkl'); G={}
def to2(D):
    F={q for q in range(len(D.d)) if D.d[q][2] in D.F}
    return normalize(minimize(DFA([[r[0],r[1]] for r in D.d],F,D.i)))
def seeds(): return {1:to2(full4.jdfa(full4.base({2,3},2),2,0)), 2:to2(full4.jdfa(full4.base({3,0},3),3,0))}
def seed_for(t,J):
    (ka,k),(za,z),c=t
    if z%4!=1: return NONE
    if c<2: return ALL
    if ka=='E' and k<2: return NONE
    return J.get(k%4,NONE)
def tagof(K,Z,c): T=gfp.T; return (('E',K) if K<T else ('B',K%8),('E',Z) if Z<T else ('B',Z%8),min(c,2))
def work(t): return t, normalize(minimize(intersect(G['S'][t],gfp.pre(G['S'],t))))
def init(S): G['S']=S
def save(it,S,done,stats):
    pickle.dump({'it':it,'S':{t:(S[t].d,S[t].F,S[t].i) for t in S},'done':done,'stats':stats},open(SP+'.tmp','wb')); os.replace(SP+'.tmp',SP)
    open(os.path.join(CK,'PROGRESS.tmp'),'w').write(f"iteration {it} done={done} {stats}\n"); os.replace(os.path.join(CK,'PROGRESS.tmp'),os.path.join(CK,'PROGRESS'))
def closure(vis):
    seen=set(vis); st=list(vis)
    while st:
        t=st.pop(); Kc,Zc=gfp.conc(t[0]),gfp.conc(t[1])
        for cs,sc,K2,Z2 in gfp.right(Kc,Zc):
            js=[0] if (sc and sc[-1]==0) else list(range(0,gfp.JCAP))+[('big',r) for r in range(4)]
            for j in js:
                ss=gfp.succ(t,K2,Z2,j)
                if ss:
                    for u in ss:
                        if u not in seen: seen.add(u); st.append(u)
    return seen
if __name__=="__main__":
    if os.path.exists(SP):
        d=pickle.load(open(SP,'rb')); it0=d['it']+1; S={t:DFA(*v) for t,v in d['S'].items()}
        if d['done']: sys.exit(0)
    else:
        vis=pickle.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'vis24.pkl'),'rb'))
        tags=sorted(closure(vis)); J=seeds(); it0=0
        S={t:seed_for(t,J) for t in tags}
        S={t:D for t,D in S.items() if D is not NONE}
        print("tags",len(tags),"nonempty seeds",len(S),flush=True)
    TG=sorted(S)
    for it in range(it0,1000):
        t0=time.time()
        with Pool(int(os.environ.get('NPROC','4')),initializer=init,initargs=(S,)) as pool:
            S2=dict(pool.map(work,TG,chunksize=1))
        changed=[t for t in TG if not equal(S[t],S2[t])]
        nonempty=[t for t in TG if minimize(S2[t]).F]
        stats={"changed":len(changed),"nonempty":len(nonempty),"maxstates":max(len(S2[t].d) for t in TG),"sec":round(time.time()-t0)}
        print("iter",it,stats,flush=True)
        S=S2; done=not changed; save(it,S,done,stats)
        if done:
            json.dump({"fixed_point_iteration":it,"nonempty_tags":[str(t) for t in nonempty]},open(os.path.join(CK,'RESULT.json'),'w')); sys.exit(0)
