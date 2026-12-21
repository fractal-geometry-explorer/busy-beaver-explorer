import json,sys,bacc4
from blocks import to_blocks
def build(bl):
    """block list (left to right) -> L stack (nearest first top)."""
    S=bacc4.Stack()
    for o,z,c in bl:
        k=(o-1)//6
        if z==2 and o%6==1 and c>=2:
            # cells left to right: 1^o 00 repeated; on L the stack bottom is far left; word nearest-first = 00 1^o
            S.pushrun(tuple([0,0]+[1]*o),c)
        else:
            for _ in range(c):
                for b in [1]*o+[0]*z: S.push(b)
    return S
lines=open('ph1.jsonl').read().split('\n')
d=json.loads(lines[int(sys.argv[1])]); bl=to_blocks(d['tape'])
# base check: no mutation, run a while
idx=int(sys.argv[2]); new=int(sys.argv[3])
bl=[list(x) for x in bl]
print('mutating block',bl[idx],'->',new)
if idx>=0:
    o,z,c=bl[idx]; assert c==1; bl[idx][0]=new
S=build(bl)
res=bacc4.run(int(float(sys.argv[4])),init=(S,d['st']))
print(res[0],res[1])
