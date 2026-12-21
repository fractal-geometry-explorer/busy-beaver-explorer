# heuristic level map for 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- (and its twin): one reset -> next reset
import sys
ALPHA=7      # x after loading n1 = 3*n1 + ALPHA (measured: 3340 -> 10027)
def f(y): return 5*y-14          # converted block
def g(y): return 2*y-7           # its cost
def step(L, append_cost=6):
    n1=L[0]; assert isinstance(n1,int), n1
    x=3*n1+ALPHA; out=list(L[1:]); i=0
    while i<len(out):
        e=out[i]
        if isinstance(e,int):
            if x>=g(e): x-=g(e); out[i]=f(e); i+=1; continue
            u=max(0,(x-6)//2); out[i]=('P',18+5*u, e-8-u); x=0; break
        else:
            _,m,r=e
            if x>=2*r+2: x-=2*r+2; out[i]=m+5*r+8; i+=1; continue
            u=x//2; out[i]=('P',m+5*u,r-u); x=0; break
    else:
        # front reached the right end: 11, 21, then one 13 per 6
        if x>0:
            out+= [11,21]; x-=26
            out+= [13]*max(0,x//append_cost)
    return out
def fmt(L):
    s=[];i=0
    while i<len(L):
        j=i
        while j+1<len(L) and L[j+1]==L[i]: j+=1
        e=L[i]; t=str(e) if isinstance(e,int) else '%dT%d'%(e[1],e[2])
        s.append(t+('x%d'%(j-i+1) if j>i else '')); i=j+1
    return ' '.join(s)
def parse(s):
    L=[]
    toks=s.split()
    i=0
    while i<len(toks):
        t=toks[i].lstrip('|')
        if i+1<len(toks) and toks[i+1].startswith('T'):
            m=int(t); r=int(toks[i+1][1:]); L.append(('P',m,r)); i+=2; continue
        if 'x' in t: v,k=t.split('x'); L+= [int(v)]*int(k)
        elif t.isdigit(): L.append(int(t))
        else: break   # right-end junk
        i+=1
    return L
if __name__=='__main__':
    rows=[l.split(None,1) for l in open(sys.argv[1])]
    for (t0,a),(t1,b) in zip(rows,rows[1:]):
        L=parse(a); R=parse(b)
        try: P=step(L)
        except AssertionError as e: print(t0,'first element not a block',e); continue
        print('real ',t1,fmt(R)[:150]); print('model',' '*len(t1),fmt(P)[:150])
