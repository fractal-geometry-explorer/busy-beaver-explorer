"""Greatest fixed point restricted to the 19 tags the real run of 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA visits from phase 5 on
(tags carry sweeps since the last phase change, 0,1,2+). Every other tag is EMPTY. Seeds: J on c=2 tags with K=1,2 mod 4, Z=1 mod 4; ALL on c=0,1.
Any fixed point is sound (closed and halt-free); it is useful if it still holds the real phase-5 configuration."""
import os,sys,time,pickle,json
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import gfpc as gfp, gfprunc
from fix import DFA, ALL, minimize, normalize, intersect, equal
from multiprocessing import Pool
VIS=[(('B', 1), ('B', 5), 2), (('B', 1), ('E', 5), 1), (('B', 1), ('E', 13), 2), (('B', 2), ('B', 1), 2), (('B', 2), ('E', 1), 0), (('B', 2), ('E', 9), 2), (('B', 5), ('B', 5), 2), (('B', 5), ('E', 5), 1), (('B', 5), ('E', 13), 2), (('B', 6), ('B', 1), 2), (('B', 6), ('E', 1), 0), (('B', 6), ('E', 9), 2), (('E', 2), ('B', 1), 2), (('E', 5), ('B', 5), 2), (('E', 6), ('B', 1), 2), (('E', 9), ('B', 5), 2), (('E', 10), ('B', 1), 2), (('E', 13), ('B', 5), 2), (('E', 14), ('B', 1), 2)]
CK=os.environ.get('LR_CKPT','/tmp/inv/cl/ckr'); os.makedirs(CK,exist_ok=True)
SP=os.path.join(CK,'S.pkl'); G={}
def work(t): return t, normalize(minimize(intersect(G['S'][t],gfp.pre(G['S'],t))))
def init(S): G['S']=S
def save(it,S,done,stats):
    pickle.dump({'it':it,'S':{t:(S[t].d,S[t].F,S[t].i) for t in S},'done':done,'stats':stats},open(SP+'.tmp','wb')); os.replace(SP+'.tmp',SP)
    open(os.path.join(CK,'PROGRESS.tmp'),'w').write(f"iteration {it} done={done} {stats}\n"); os.replace(os.path.join(CK,'PROGRESS.tmp'),os.path.join(CK,'PROGRESS'))
if __name__=="__main__":
    if os.path.exists(SP):
        d=pickle.load(open(SP,'rb')); it0=d['it']+1; S={t:DFA(*v) for t,v in d['S'].items()}
        if d['done']: sys.exit(0)
    else:
        J=gfprunc.seeds(); it0=0
        S={t:(ALL if t[2]<2 else gfprunc.seed_for(t,J)) for t in VIS}
    for it in range(it0,1000):
        t0=time.time()
        with Pool(int(os.environ.get('NPROC','4')),initializer=init,initargs=(S,)) as pool:
            S2=dict(pool.map(work,VIS,chunksize=1))
        changed=[t for t in VIS if not equal(S[t],S2[t])]
        nonempty=[t for t in VIS if minimize(S2[t]).F]
        stats={"changed":len(changed),"nonempty":len(nonempty),"maxstates":max(len(S2[t].d) for t in VIS),"sec":round(time.time()-t0)}
        print("iter",it,stats,flush=True)
        S=S2; done=not changed; save(it,S,done,stats)
        if done:
            json.dump({"fixed_point_iteration":it,"nonempty_tags":[str(t) for t in nonempty]},open(os.path.join(CK,'RESULT.json'),'w')); sys.exit(0)
