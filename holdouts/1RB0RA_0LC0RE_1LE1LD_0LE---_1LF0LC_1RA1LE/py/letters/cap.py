import sys
from parse import parse
from tree import explore
def tailcap(rest):
    tp=[int(c) for c in rest]+[0]*60; n=0
    while True:
        r=explore(tp,'B',())
        if r[0]!='ret' or r[1]!='E': return n
        tp=list(r[3]); n+=1
def N(W):
    L,rest=parse(W); v=tailcap(rest)
    for j,x in reversed(L): v=x+2*(v>>(j-1))
    return v
if __name__=="__main__":
    lines=[l.split() for l in open(sys.argv[1] if len(sys.argv)>1 else '/tmp/w/vis60.txt')]
    # phases: NEW lines
    idx=[i for i,f in enumerate(lines) if len(f)>3 and f[2]=='NEW']
    for a,b in zip(idx,idx[1:]):
        f=lines[a]; ticks=b-a-1   # visits after the first, within the phase
        n=N(f[3])
        print(f[0], 'L0',f[1], 'visits',b-a, 'N(W)',n, 'log2', n.bit_length())

def N2(W):
    """capacity with overflow: B-calls the word answers E before its first C (letters + exact end)."""
    L,rest=parse(W); v=tailcap(rest)
    for j,x in reversed(L):
        m=1<<(j-1)
        v = x + 2*(v//m) + (2 if v % m == m-1 else 0)
    return v
