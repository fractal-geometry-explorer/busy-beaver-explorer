import sys, pickle
sys.path.insert(0,'.')
from fix import Lang, run
from sample import parse
K,grams,words=pickle.load(open(sys.argv[1],'rb'))
grams=set(grams)
log=open(sys.argv[3],'a')
for it in range(int(sys.argv[2])):
    L=Lang(K,grams)
    res=run(L,'0011100')
    if res[0]=='CLOSED': print('CLOSED',res,file=log,flush=True); pickle.dump((K,grams),open('closed_%d.pkl'%K,'wb')); break
    if res[0]=='BAD': print('BAD',res[1],'arg witness',res[3][:80],'S\' examples',res[4],file=log,flush=True); pickle.dump((K,grams),open('bad_%d.pkl'%K,'wb')); break
    w=res[2].rstrip('0')
    seq=parse(w)+['E']*(K-1)
    new={tuple(seq[a:a+K]) for a in range(len(seq)-K+1)}-grams
    print(it,'EMPTY witness',w[:70],'adds',len(new),file=log,flush=True)
    if it%10==0: pickle.dump((K,grams),open('cur_%d.pkl'%K,'wb'))
    grams|=new
