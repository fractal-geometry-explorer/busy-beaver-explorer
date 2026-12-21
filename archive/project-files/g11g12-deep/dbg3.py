import sys, traceback; sys.path.insert(0,'.')
import chain2, chain
from chain import Trouble
e=chain2.Engine(sys.argv[1])
op=chain.Side.probe
n=[0]
def probe(self,k,q,depth=0,blocks=None):
    try: return op(self,k,q,depth,blocks)
    except Trouble as ex:
        if depth==0 and n[0]<3 and e.t>2.1e12:
            n[0]+=1
            bl = blocks if blocks is not None else self.blocks
            print('t',e.t,'probe k',k,'q','ABCDEF'[q],'nb',len(bl),'tail',[''.join(map(str,c)) for c in bl[k:k+12]])
            traceback.print_stack(limit=6)
        raise
chain.Side.probe=probe
e.run(int(float(sys.argv[2])))
