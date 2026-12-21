import sys,itertools,collections
exec(open('/tmp/inv/cl/zpar.py').read().split("for z in (1,3):")[0])
import fix
def classify(K,z,maxlen):
    langs={'Z1':lang(K,z,{('z',1)}),'Z3':lang(K,z,{('z',3)}),'Zeven':lang(K,z,{('z',0),('z',2)})}
    for L,D in langs.items(): print(K,z,L,"states",len(D.d))
    return langs
def suffix_table(langs,n):
    # classify by the last n cells (all words with given suffix): does the class depend only on suffix?
    tab=collections.defaultdict(set)
    for L in range(1,14):
        for w in itertools.product((0,1),repeat=L):
            if w[0]==0: continue
            for name,D in langs.items():
                q=D.i
                for a in reversed(w): q=D.d[q][a]
                if q in D.F: tab[''.join(map(str,w[-n:])) if len(w)>=n else ''.join(map(str,w))].add(name)
    return tab
for K in (1,2,3,5,6):
    langs=classify(K,1,0)
    if K in (1,3):
        tab=suffix_table(langs,6)
        amb={k:v for k,v in tab.items() if len(v)>1}
        print(" suffix(6) classes ambiguous:",len(amb))
        for k in sorted(tab): 
            if 'Zeven' in tab[k] or len(tab[k])!=1: pass
        good=sorted(k for k,v in tab.items() if v=={'Z1'}); bad=sorted(k for k,v in tab.items() if 'Zeven' in v)
        print(" Z'=1 suffixes:",good[:40]); print(" even suffixes count",len(bad), bad[:20])
