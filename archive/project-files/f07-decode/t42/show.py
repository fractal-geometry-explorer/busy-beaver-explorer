from bacc2 import *
import sys
def fmt(S):
    out=[]
    for w,n in S.r:
        k=None
        out.append((f'{k[0]}{k[1]}' if k else ''.join(map(str,w)))+(f'^{n}' if n>1 else ''))
    return ' '.join(out)
res=run(int(float(sys.argv[1]))); L,R=res[2],res[3]
print('state','ABCDEF'[res[4]]); print('L(bottom..top):',fmt(L)[-int(sys.argv[2]):]); print(); print('R(bottom..top):',fmt(R)[-int(sys.argv[2]):])
