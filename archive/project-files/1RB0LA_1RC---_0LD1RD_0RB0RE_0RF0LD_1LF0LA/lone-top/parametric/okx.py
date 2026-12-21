exec(open('/tmp/gc/rpn.py').read())
NS=['P0','P2','PM','F4']
MAP={'P0':'0','P2':'3','PM':'0','F4':'3'}
def scan(w,s=False):
    for d in w:
        d=MAP.get(d,d)
        if d=='2': continue
        if d=='3':
            if s: s=False
            else: return None
        else: s=True
    return s
def okx(w,strict=True):
    if not w: return True
    if w[0] not in ('1','2'): return False
    if scan(w) is None or sum(x in NS for x in w)>1: return False
    i=1
    while i<len(w) and w[0]=='1' and w[i]=='m': i+=1
    if w[0]=='1' and i<len(w) and w[i]=='PM': return False
    if strict and any(w[k]=='3' and w[k+1]=='PM' for k in range(len(w)-1)): return False
    return True
