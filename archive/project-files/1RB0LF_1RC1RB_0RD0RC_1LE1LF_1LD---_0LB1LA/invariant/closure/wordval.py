import itertools
def bits(w, onesmode):
    r=[(a,len(list(g))) for a,g in itertools.groupby(w)]
    out=""; cur=[]
    for a,n in r:
        if a==1:
            out+= "1"*(n-1) if onesmode=="m-1" else ("1" if n==2 else "1"*(n//2) if onesmode=="half" else "1")
        else:
            if n%4==2: out+="0"*((n-2)//4)
            elif n%4==3: out+="0"*((n-3)//4); cur.append(len(out))
            else: return None,None
    return out,cur
