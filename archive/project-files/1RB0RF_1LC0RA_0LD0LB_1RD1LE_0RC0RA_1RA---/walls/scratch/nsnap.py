import sys,re
from nest import mkstart, T
def comp(s): return re.sub(r'((?:10){3,}|(?:01){3,})', lambda m: f" ({m.group(1)[:2]})^{len(m.group(1))//2} ", s)
a,b=int(sys.argv[1]),int(sys.argv[2]); blocks=[int(v) for v in sys.argv[3].split(',')]; c=int(sys.argv[4])
snaps=sorted(int(v) for v in sys.argv[5].split(',')); lo,hi=int(sys.argv[6]),int(sys.argv[7])
left,right=mkstart(a,b,blocks,c); O=4000
tape=[0]*O+left+right+[0]*20000; h=O+len(left); st='B'; si=0
for s in range(snaps[-1]+1):
    if s==snaps[si]:
        seg=''.join(map(str,tape[O+lo:h]))+'['+st+']'+''.join(map(str,tape[h:O+hi])) if lo<=h-O<=hi else ''.join(map(str,tape[O+lo:O+hi]))+f' (head at {h-O} {st})'
        print(s,comp(seg)); si+=1
    k=(st,tape[h]); wr,d,st=T[k]; tape[h]=wr; h+=d
