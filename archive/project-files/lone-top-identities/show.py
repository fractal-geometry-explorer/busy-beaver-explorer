import sys; sys.path.insert(0,'.')
from rc import *
def tok(g):
    # express g as 2*4^k - x or 8*4^k + e with small |x|
    best=None
    for k in range(1,2000):
        for base,name in ((2*4**k,'2Q%d'%k),(8*4**k,'8Q%d'%k)):
            d=g-base
            if best is None or abs(d)<abs(best[0]): best=(d,name)
        if 2*4**k>4*g: break
    d,name=best
    if abs(d)< 10**6 or abs(d)*10**3<g: return '%s%+d'%(name,d) if abs(d)<10**12 else '%s%+.3g'%(name,d)
    return str(g) if g<10**12 else '%.3g'%g
if __name__=="__main__":
  Ws=rounds(int(sys.argv[1]))
  for k in map(int,sys.argv[2:]):
    W=Ws[k-1]
    s=[]
    for a,b in W:
        if a==0: s.append(tok(b))
        elif b==6: s.append('|')
        else: s.append('1^%d'%b)
    print('W_%d:'%k,' '.join(s))
