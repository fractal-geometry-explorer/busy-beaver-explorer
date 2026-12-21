import sys,pickle
sys.path.insert(0,'/tmp/inv/cl')
import ng2
m=int(sys.argv[1])
G,words=pickle.load(open(f'/tmp/inv/cl/grams2_m{m}.pkl','rb'))
J={k:ng2.gram_dfa(G[k],m) for k in (1,2)}
print("J sizes",{k:len(J[k].d) for k in J}, "real words accepted:",{k:sum(J[k].acc(list(w)) for w in words[k]) for k in J},"/",{k:len(words[k]) for k in words})
allok=True
for k,exp in ((2,1),(1,2)):
    def target_of(t,exp=exp):
        return J[exp] if (t[0]==('B',exp) and (t[1][1]%2==1)) else None
    for z in [('E',1),('E',5),('E',9),('B',1)]:
        Pk=ng2.pre3(target_of,(('B',k),z))
        bad=ng2.minimize3(ng2.product3(J[k],Pk,lambda a,b:a and not b))
        ex=ng2.shortest(bad) if bad.F else None
        if ex is not None: allok=False
        print("K mod4",k,"Z",z,"closed" if ex is None else "NOT closed, e.g. "+ex, flush=True)
print("ALL CLOSED" if allok else "not closed")
