import sys,pickle,itertools
sys.path.insert(0,'/tmp/inv/cl')
from fix import DFA
R=pickle.load(open('pc.pkl','rb'))
def short_rejects(D,n=3,maxlen=14):
    out=[]
    for L in range(0,maxlen):
        for w in itertools.product((0,1),repeat=L):
            if L and w[0]==0: continue
            q=D.i
            for a in reversed(w): q=D.d[q][a]
            if q not in D.F: out.append(''.join(map(str,w)))
            if len(out)>=n: return out
    return out
for key in [(33,1),(0,1),(5,1),(2,1)]:
    d,F,i=R[key]; D=DFA(d,F,i); print(key, short_rejects(D,6))
