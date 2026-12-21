def canon(t):
    t=t.strip('0'); out=[];i=0
    for_=None
    while i<len(t):
        if t.startswith('0001',i): out.append('B'); i+=4
        elif t.startswith('1110',i): out.append('b'); i+=4
        elif t.startswith('001',i): out.append('A'); i+=3
        elif t.startswith('110',i): out.append('a'); i+=3
        else: out.append(t[i]); i+=1
    return out
def rle(L):
    r=[];prev=None;c=0
    for x in L:
        if x==prev:c+=1
        else:
            if prev is not None: r.append(prev+('^%d'%c if c>1 else ''))
            prev=x;c=1
    if prev is not None: r.append(prev+('^%d'%c if c>1 else ''))
    return r
