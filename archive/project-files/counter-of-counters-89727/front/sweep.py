import sys; sys.path.insert(0,'/mnt/project-files/counter-of-counters-89727/front')
import explore7 as X, explore2 as E2
from explore2 import Config, Ctx, Blank, m
from explore import S
def run(rest):
    left=[Blank(),0,1,1,1,0,1,0]  # stand-in context: 0^inf 01 11 010
    c=Config(left, E2.C, [int(ch) for ch in rest]+[Blank()])
    try:
        S.run(m,c,X.stop3,max_moves=100000,rotate=True)
        r=''.join(str(x) if isinstance(x,int) else '_' for x in c.right)
        l=''.join(str(x) if isinstance(x,int) else '_' for x in c.left)
        return 'stop', l[-30:], r[:40], c.steps
    except Exception as e: return type(e).__name__, str(e)[:80]
Z='010010'
for rest in ['0'+Z*3+'0101'+Z+'010', '0'+Z*3+'0'+'0101'+Z, '0'+Z*3+'00101', '0'+Z*3+'001001000101', '0'+Z*3+'0101010'+'01'+Z]:
    print(rest, run(rest))
print('---')
for rest in ['0'+'01010010'*4, '00'+'01010010'*4, '0'+'0101'+Z+'010'+'01010010'*3, '00'+'0101'+Z*2+'0101'+Z]:
    print(rest, run(rest))
