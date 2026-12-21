import sys,time
sys.argv=sys.argv
import slt
from slt import *
# patch adv to tolerate FAIL
_adv=slt.adv
def adv2(G,q,a):
    if q=='FAIL': return 'FAIL'
    return _adv(G,q,a)
slt.adv=adv2
def acc2(G,q): return q!='FAIL' and q+('$',) in G
slt.acc=acc2
steps=int(sys.argv[3])
G=samples([1,2,1],steps)|samples([1,1],steps)
print('N',N,'R',R,'grams',len(G))
nfts=[round_nft(R),ovf_nft()]
for it in range(int(sys.argv[4])):
    r=slt.check(G,nfts)
    if r is None: print('CLOSED',it,len(G)); pickle.dump(G,open(f'G_{N}.pkl','wb')); break
    kind,w=r
    if kind!='img': print('FAIL',kind,w); break
    k,y=stepL(w)
    # safety: run y forward a little
    z=y; ok=True
    for j in range(2000):
        kk,z=stepL(z)
        if kk=='X': ok=False; break
    if not ok or max(y)>R: print('BAD image',w,'->',y); break
    G|=grams(y)
    if it%50==0: print(it,len(G),'cex',w,'->',y,flush=True)
