import sys; sys.path.insert(0,'/tmp'); import glue
M=glue.M
ENC={'.':'000','X':'101','b':'001','a':'100','|':'0101'}
def run(left,right,q,maxn=10**7):
    t={}
    for i,c in enumerate(left): t[-1-i]=c
    for i,c in enumerate(right): t[i]=c
    h=0;n=0
    while n<maxn:
        y=t.get(h,'?')
        if y=='?':
            lo=min(t); hi=max(t)
            return n,q,h, ''.join(t[p] for p in range(lo,h))[::-1], ''.join(t.get(p,'?') for p in range(h,hi+1))
        a=M[ord(q)-65][3*int(y):3*int(y)+3]
        if a[2]=='-': return ('HALT',n)
        t[h]=a[0]; h+=1 if a[1]=='R' else -1; q=a[2]; n+=1
    return 'maxn'
