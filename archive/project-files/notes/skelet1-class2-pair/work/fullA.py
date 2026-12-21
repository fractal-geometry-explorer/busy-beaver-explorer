import sys; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from absrle import fmtI
st,s0,k0=first_K(sys.argv[1]); targets=[int(x) for x in sys.argv[2].split(',')]
cnt=[0]
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    if cnt[0] in targets:
        p=parse_tokens(build(*state)); items=p[0]
        # compress: show first 40 items, then summary of rest
        print(cnt[0],len(items),'items  b=%s'%('1' if p[2]==1 else 'big'))
        print('  ',fmtI(items[:40],0,0)[:-10])
        rest=items[40:]
        print('   rest kinds:',''.join('M' if x=='M' else ('I' if x=='I' else ('Y' if x[0]=='Y' else ('x' if x[0]==1 else 'o'))) for x in rest))
    return cnt[0]<max(targets)
drive(st,s0,k0,log)
