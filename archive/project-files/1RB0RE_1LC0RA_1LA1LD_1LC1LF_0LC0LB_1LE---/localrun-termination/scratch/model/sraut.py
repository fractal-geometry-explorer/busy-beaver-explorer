from srtrace import *
import itertools, collections, random
rnd=random.Random(5)
def outcomes(tok,w,z,trials=40):
    out=collections.Counter()
    for _ in range(trials):
        rest=[rnd.choice(range(0,7)) for _ in range(rnd.randint(0,5))]
        Y=list(w)+([] if z=='e' else [z]+rest)
        (s,st,kids),tape=sr(tok,Y)
        out[s]+=1
    return out
tab={}
for L in range(0,9):
    for w in itertools.product((1,2),repeat=L):
        for z in (0,3,4,'e'):
            o=outcomes(1,w,z, 1 if z=='e' else 30)
            tab[(w,z)]=o
nondet=[(k,dict(v)) for k,v in tab.items() if len(v)>1]
print('nondet',len(nondet)); print(nondet[:10])
import pickle; pickle.dump(tab,open('sraut.pkl','wb'))
# exit by (w,z) compressed
for L in range(0,4):
    for w in itertools.product((1,2),repeat=L):
        print(''.join(map(str,w)) or '-', {z: ''.join(sorted(tab[(w,z)])) for z in (0,3,'e')})
