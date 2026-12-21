from incf import rpf
SPT={'m':(2,3),'0':(2,2),'1':(3,3),'2':(3,2),'3':(4,3)}
INV={v:k for k,v in SPT.items()}
def asctr(t):
    if len(t)%2: 
        if t[0]!=3: return None
        top='L'; rest=t[1:]
    else:
        top=INV.get((t[0],t[1])); rest=t[2:]
        if top is None: return None
        top='T'+top
    ds=[INV.get((rest[j],rest[j+1])) for j in range(0,len(rest),2)]
    if None in ds: return None
    return top,ds
def totoks(top,ds):
    t=[3] if top=='L' else list(SPT[top[1]])
    for d in ds: t+=list(SPT[d])
    return t
def strip(t):
    for k in range(0,3):
        c=asctr(t[:len(t)-k]) if k else asctr(t)
        if c: return k,c
    return None
