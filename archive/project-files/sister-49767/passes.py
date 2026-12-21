"""Record every sub-phase of exact rebuilds (Rebuilder with tick jumps): gap, header, counter widths and the local
context above the up-counter and beyond the down-counter, to classify the passes between phases."""
import sys, random, collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
from rebuild import Rebuilder
import map as Mp
M="1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB"
rb=Rebuilder(M)
def phases(H,n,N):
    ev=[]
    def tr(c,lc,key,V,nb):
        L,U,q=lc; g=c.get
        above="".join(str(g(i)) for i in range(q-12,q))
        r0=c.pos+len(key[1])+2*nb
        beyond="".join(str(g(i)) for i in range(r0,r0+12))
        k=min((1<<L)-1-U,V)
        ev.append(dict(G=key[0],H=key[1][-2:],L=L,U=U,V=V,nb=nb,above=above,beyond=beyond,
                       end='U' if k==(1<<L)-1-U else 'V'))
    r=rb.rebuild(H,n,N,trace=tr)
    return ev,r
if __name__=="__main__":
    random.seed(int(sys.argv[1])); B=int(sys.argv[2])
    H=random.choice(Mp.HDR); N=random.getrandbits(B)|(1<<B); n=B+1
    print(H,bin(N),Mp.walk(Mp.HDR.index(H),N))
    ev,r=phases(H,n,N)
    for e in ev:
        print(f"G={e['G']:<5} H{e['H']} L={e['L']:<3} U={e['U']:<6} nb={e['nb']:<4} V={e['V'] if e['V']<10**6 else '~2^%d'%e['V'].bit_length():<8} end={e['end']} above=..{e['above']} beyond={e['beyond']}..")
    print(r[0], len(ev))
