import sys; sys.path.insert(0,'.')
from rc import *
def lg4(g): return (g.bit_length()-1)//2
def segs(W):
    out=[];cur=[];i=0
    while i<len(W):
        if W[i:i+4]==TAIL: out.append(cur); cur=[]; i+=4; continue
        a,b=W[i]
        if a==0: cur.append(b)
        elif b!=6: cur.append(('ones',b))
        i+=1
    out.append(cur); return out
def isq(g): # 2*4^k-2
    k=lg4(g+2); return g==2*4**k-2 and k or (g+2==2*4**(k) and k) or None
def desc(g):
    x=g+2
    k=lg4(x)
    if x==2*4**k: return k
    if x==4**(k+1)*2: return k+1
    return None
def summ(seg):
    gs=[g for g in seg if isinstance(g,int)]
    # descent suffix
    j=len(gs); ks=[]
    while j>0 and desc(gs[j-1]) is not None and (not ks or desc(gs[j-1])==ks[-1]+1): ks.append(desc(gs[j-1])); j-=1
    body=gs[:j]
    def b(g):
        k=lg4(g); f=g/4**k if k<500 else float(g>>(2*k-40))/2**40
        return 'Q%d*%.3f'%(k,f)
    lead=b(body[0]) if body else '-'
    blocks=body[1:]
    # compress blocks by (k, rounded factor)
    from itertools import groupby
    bl=[b(g) for g in blocks]
    comp=[]
    for key,grp in groupby(bl): n=len(list(grp)); comp.append(key+('x%d'%n if n>1 else ''))
    return '%s [%s] desc %s' % (lead, ' '.join(comp), ('%d..%d'%(ks[-1],ks[0])) if ks else '-')
if __name__=="__main__":
  Ws=rounds(int(sys.argv[2]))
  for k in range(int(sys.argv[1]),int(sys.argv[2])+1):
    S=segs(Ws[k-1])
    print('W_%d:'%k, ' || '.join(summ(s) for s in S[:int(sys.argv[3]) if len(sys.argv)>3 else 99]))
