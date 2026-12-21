"""longrun entry: greatest fixed point of (K,Z,word) classes for 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA.
Checkpoint: $LR_CKPT/S.pkl (iteration, S). Exits 0 at the fixed point (result in $LR_CKPT/RESULT.json)."""
import os,sys,time,pickle,json
from multiprocessing import Pool
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import gfp
from fix import DFA, ALL, minimize, normalize, intersect, equal
CK=os.environ.get('LR_CKPT','/tmp/inv/cl/ck'); os.makedirs(CK,exist_ok=True)
SP=os.path.join(CK,'S.pkl')
G={}
def work(t):
    S=G['S']
    return t, normalize(minimize(intersect(S[t],gfp.pre(S,t))))
def init(S):
    G['S']=S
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
        it0=0; S={t:ALL for t in tags}
    for it in range(it0,200):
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
            json.dump({"fixed_point_iteration":it,"nonempty_tags":[str(t) for t in nonempty]},open(os.path.join(CK,'RESULT.json'),'w'))
            sys.exit(0)
