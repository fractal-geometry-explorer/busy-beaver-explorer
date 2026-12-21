import sys; sys.path.insert(0,'/mnt/project-files/base5-digits')
from b5 import *
def dr(T): return [T[j+1]-5*T[j] for j in range(len(T)-1)]
SM=2000
def classify(E):
    """yield (event, j, k, d, kind, info) for every drift at event i not (nearly) present at event i-1"""
    out=[]
    for i in range(1,len(E)):
        T0=E[i-1][1][1:];T1=E[i][1][1:]
        D0=dr(T0);D1=dr(T1)
        for j,d in enumerate(D1):
            # near-same as an old drift?
            if any(abs(d-x)<=SM for x in D0): continue
            kind='atom';info=None
            for a in range(len(D0)):
                for b in range(a+1,len(D0)):
                    if abs(D0[a]+D0[b]-d)<=SM: kind='sum2';info=(a,b,d-D0[a]-D0[b])
            if kind=='atom':
                import itertools
                for a,b,c in itertools.combinations(range(len(D0)),3):
                    if abs(D0[a]+D0[b]+D0[c]-d)<=SM: kind='sum3';info=(a,b,c)
            out.append((i,j,len(T1),d,kind,info,T1[j],T1[j+1]))
    return out
if __name__=="__main__":
    E=load(sys.argv[1]); C=classify(E[:int(sys.argv[2])])
    from collections import Counter
    print(Counter(c[4] for c in C))
    for i,j,k,d,kind,info,a,b in C:
        if kind=='atom' and i>20: print(i,j,k,kind,b5(d), '   tj',b5(a),' tj+1',b5(b))
