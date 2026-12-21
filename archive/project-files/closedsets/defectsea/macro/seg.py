import collections,sys
R=[]
for l in open('rt.txt'):
    i,q,s=l.split()
    if q=='D' and len(s)%2==0: R.append(s)
def segs(s):
    p=[s[j:j+2] for j in range(0,len(s),2)]
    n=len(p); D=[i for i in range(n) if p[i]=='00']
    # phase relative to right end: (n-1-i)%3
    out=[]; cur=None
    for i in D:
        ph=(n-1-i)%3
        if cur is None or cur[1]!=ph: cur=[i,ph,0,i]; out.append(cur)
        cur[2]+=1; cur[3]=i
    return n,out
for s in R[-40:]:
    n,o=segs(s)
    print(n, ' '.join('[%d-%d ph%d k%d]'%(a,d,ph,k) for a,ph,k,d in o[:6]), '...' if len(o)>6 else '')
