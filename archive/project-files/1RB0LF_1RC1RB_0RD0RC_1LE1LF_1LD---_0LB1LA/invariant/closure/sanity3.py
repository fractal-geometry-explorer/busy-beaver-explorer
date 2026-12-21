import sys,pickle
sys.path.insert(0,'/tmp/inv/cl')
import ng2
m=int(sys.argv[1])
G,words=pickle.load(open(f'/tmp/inv/cl/grams2_m{m}.pkl','rb'))
J={k:ng2.gram_dfa(G[k],m) for k in (1,2)}
for k,exp in ((2,1),(1,2)):
    tof=lambda t,exp=exp: J[exp] if (t[0]==('B',exp) and t[1][1]%2==1) else None
    Pk=ng2.pre3(tof,(('B',k),('B',1)))
    print(k,"real words in Pre:",sum(Pk.acc(list(w)) for w in words[k]),"/",len(words[k]))
