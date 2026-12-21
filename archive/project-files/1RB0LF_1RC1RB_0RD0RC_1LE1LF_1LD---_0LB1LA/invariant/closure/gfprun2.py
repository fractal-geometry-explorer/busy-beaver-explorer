"""longrun entry: greatest fixed point for 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA, seeded from the word family
J ∩ zrule (no lone 1, endings in step with K mod 4, lone-0 rules) on tags with K = 1,2 mod 4 and Z = 1 mod 4; ALL elsewhere.
Checkpoint: $LR_CKPT/S.pkl. Exit 0 at the fixed point (RESULT.json)."""
import os,sys,time,pickle,json
from multiprocessing import Pool
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import gfp, ng2, full4, zrule
from fix import DFA, ALL, minimize, normalize, intersect, equal
ng2.DIRECTZERO=True
CK=os.environ.get('LR_CKPT','/tmp/inv/cl/ck2'); os.makedirs(CK,exist_ok=True)
SP=os.path.join(CK,'S.pkl')
G={}
def to2(D):
    F={q for q in range(len(D.d)) if D.d[q][2] in D.F}
    return normalize(minimize(DFA([[r[0],r[1]] for r in D.d],F,D.i)))
def seeds():
    Z=zrule.zdfa()
    mk=lambda f,emin: to2(ng2.minimize3(ng2.product3(full4.jdfa(f,emin,0),Z,lambda x,y:x and y)))
    return {1:mk(full4.base({2,3},2),2), 2:mk(full4.base({3,0},3),3)}
def seed_for(t,J):
    (ka,k),(za,z)=t
    if z%4!=1: return ALL
    if ka=='E' and k<2: return ALL
    return J.get(k%4,ALL)
def work(t):
    S=G['S']
    return t, normalize(minimize(intersect(S[t],gfp.pre(S,t))))
def init(S): G['S']=S
def save(it,S,done=False,stats=None):
    tmp=SP+'.tmp'
    pickle.dump({'it':it,'S':{t:(S[t].d,S[t].F,S[t].i) for t in S},'done':done,'stats':stats},open(tmp,'wb'))
    os.replace(tmp,SP)
    with open(os.path.join(CK,'PROGRESS.tmp'),'w') as f: f.write(f"iteration {it} done={done} {stats}\n")
    os.replace(os.path.join(CK,'PROGRESS.tmp'),os.path.join(CK,'PROGRESS'))
if __name__=="__main__":
    start=(('E',2),('E',1))
    tags=sorted(gfp.reachable_tags(start))
    if os.path.exists(SP):
        d=pickle.load(open(SP,'rb')); it0=d['it']+1; S={t:DFA(*v) for t,v in d['S'].items()}
        if d['done']: sys.exit(0)
    else:
        J=seeds(); it0=0; S={t:seed_for(t,J) for t in tags}
        print("seeded",sum(1 for t in tags if S[t] is not ALL),"of",len(tags),"tags",flush=True)
    for it in range(it0,400):
        t0=time.time()
        with Pool(int(os.environ.get('NPROC','4')),initializer=init,initargs=(S,)) as pool:
            S2=dict(pool.map(work,tags,chunksize=1))
        changed=[t for t in tags if not equal(S[t],S2[t])]
        nonempty=[t for t in tags if minimize(S2[t]).F]
        stats={"changed":len(changed),"nonempty":len(nonempty),"maxstates":max(len(S2[t].d) for t in tags),"sec":round(time.time()-t0)}
        print("iter",it,stats,flush=True)
        S=S2; done=not changed
        save(it,S,done,stats)
        if done:
            json.dump({"fixed_point_iteration":it,"nonempty_tags":[str(t) for t in nonempty],
                       "start_nonempty":bool(minimize(S[start]).F) if start in S else None},open(os.path.join(CK,'RESULT.json'),'w'))
            sys.exit(0)
