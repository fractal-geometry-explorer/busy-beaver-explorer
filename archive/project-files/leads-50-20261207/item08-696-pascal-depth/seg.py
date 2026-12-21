import sys
def segs(c):
    z=[i for i,ch in enumerate(c) if ch=='0']
    S=[];cur=[z[0]]
    for a,b in zip(z,z[1:]):
        if (b-a)%3==0: cur.append(b)
        else: S.append(cur);cur=[b]
    S.append(cur); return S
for fn in sys.argv[1:]:
    k,st,w=open(fn).readline().split(); c=open(fn).read().split('\n')[1]
    S=segs(c); n=len(c)
    print(fn,'trips',k,'width',n,'segments',len(S))
    for s in S:
        nz=len(s); span=s[-1]-s[0]; nx=sum(1 for a,b in zip(s,s[1:]) if b-a!=3)
        print('  start %7d depth %7d zeros %6d span %7d xwords %6d gaps>6 %d'%(s[0],n-s[0],nz,span,nx,sum(1 for a,b in zip(s,s[1:]) if b-a>6)))
