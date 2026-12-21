import sys; sys.path.insert(0,'.')
import chain2
from chain import Trouble
e=chain2.Engine(sys.argv[1])
orig=e.Rs if False else None
import chain
op=chain.Side.probe
cnt=[0]
def probe(self,k,q,depth=0):
    try: return op(self,k,q,depth)
    except Trouble as ex:
        if depth==0 and cnt[0]<8:
            cnt[0]+=1
            print('probe fail side',self.name,'block',k,'state','ABCDEF'[q],'t',e.t,'b',e.b,'nblocks',len(self.blocks), 'blocks', [''.join(map(str,c)) for c in self.blocks[k:k+6]], 'rho', {('ABCDEF'[a]):'ABCDEF'[b] for a,b in e.core_rho['R'].items()})
        raise
chain.Side.probe=probe
e.run(int(float(sys.argv[2])))
