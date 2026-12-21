M='1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---'.split('_')
def run(left, right, q, stop, maxn=10000):
    """left: nearest-first list, right: list starting at head. '?' unknown. stop(left,right,q,n)->bool checked after each step"""
    # tape as dict pos->sym; head at 0
    t={}
    for i,c in enumerate(left): t[-1-i]=c
    for i,c in enumerate(right): t[i]=c
    h=0; n=0
    lo=-len(left); hi=len(right)-1
    while n<maxn:
        y=t.get(h,'?')
        if y=='?': return ('UNKNOWN read at',h,n)
        a=M[ord(q)-65][3*int(y):3*int(y)+3]
        if a[2]=='-': return ('HALT',n)
        t[h]=a[0]; h+=1 if a[1]=='R' else -1; q=a[2]; n+=1
        L=[t.get(p,'?') for p in range(h-1,lo-1,-1)]; R=[t.get(p,'?') for p in range(h,hi+1)]
        if stop(L,R,q,n): return (n,q,''.join(L),''.join(R))
    return 'maxn'
