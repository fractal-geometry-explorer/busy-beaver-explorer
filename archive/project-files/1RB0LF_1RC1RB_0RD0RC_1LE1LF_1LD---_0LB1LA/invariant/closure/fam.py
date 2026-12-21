import pickle,sys,itertools,glob
sys.path.insert(0,'/tmp/inv/cl')
from fix import DFA
n=int(sys.argv[1])
rl=lambda w:" ".join(f"{k}^{len(list(g))}" for k,g in itertools.groupby(w))
for t in [(('B',2),('B',1)),(('B',1),('B',1))]:
    Ss=[DFA(*pickle.load(open(f'/tmp/inv/cl/within_{i}.pkl','rb'))[t]) for i in range(n)]
    print("TAG K mod 4 =",t[0][1])
    def acc(D,w):
        q=D.i
        for a in reversed(w): q=D.d[q][a]
        return q in D.F
    for i in range(n-1):
        diff=[]
        for L in range(1,17):
            for w in itertools.product((0,1),repeat=L):
                if w[0]==0: continue
                if acc(Ss[i],w) and not acc(Ss[i+1],w): diff.append(rl(w))
            if len(diff)>=10: break
        print(" round",i+1,":",diff[:10])
