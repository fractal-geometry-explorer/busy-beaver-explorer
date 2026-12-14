def digits(n,nw): return [(n//3**i)%3 for i in range(nw)]
def pat(n,nw):
    """lowest-first 0^a, then x in {1,2}, then 2^b, then y (or None if digits run out)"""
    d=digits(n,nw); i=0
    while i<len(d) and d[i]==0: i+=1
    if i>=len(d): return None
    x=d[i]; i+=1; b=0
    while i<len(d) and d[i]==2: i+=1; b+=1
    y=d[i] if i<len(d) else None
    return (x,b,y)
