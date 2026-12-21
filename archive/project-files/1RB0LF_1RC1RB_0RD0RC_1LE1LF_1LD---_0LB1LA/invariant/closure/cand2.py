import sys,pickle
sys.path.insert(0,'/tmp/inv/cl')
import ng2
ng2.DIRECTZERO=True
from ng2 import D3
from cand import check
OC=4; ZM=40
def jdfa(R, emin=2, r=2):
    idx={}; st=[]; delta=[]
    def get(s):
        if s not in idx: idx[s]=len(st); st.append(s); delta.append(None)
        return idx[s]
    dead=get('X'); acc=get('A'); s0=get(('Z',0))
    i=0
    while i<len(st):
        s=st[i]
        if s in ('X','A'): delta[i]=[dead]*3; i+=1; continue
        if s[0]=='Z':
            n=s[1]; okz = n>=emin and (n%4) in R
            nn = n+1 if n<emin+4 else n+1-4
            row=[get(('Z',nn)), get(('O',1)) if okz else dead, dead]
        elif s[0]=='O':
            c=s[1]; okc=c>=r
            row=[get(('M',1)) if okc else dead, get(('O',min(c+1,OC))), acc if okc else dead]
        else:
            m=s[1]
            row=[get(('M',1)), get(('O',1)), acc]
        delta[i]=row; i+=1
    return ng2.minimize3(D3(delta,{acc},s0))
G,words=pickle.load(open('/tmp/inv/cl/grams2_m14.pkl','rb'))
for R1,R2,lab in [({2,3},{3,0},"A")]:
    J={1:jdfa(R1),2:jdfa(R2,3)}
    print(lab,"real accepted",{k:sum(J[k].acc(list(w)) for w in words[k]) for k in (1,2)},"of",{k:len(words[k]) for k in (1,2)},flush=True)
    rej=[w for w in words[1] if not J[1].acc(list(w))][:3]
    import itertools
    rl=lambda w:" ".join(f"{k}^{len(list(g))}" for k,g in itertools.groupby(w))
    print(" rejected real e.g.",[rl(w)[-60:] for w in rej])
    check(J,lab)
