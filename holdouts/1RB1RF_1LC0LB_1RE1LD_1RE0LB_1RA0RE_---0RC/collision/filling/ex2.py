from ex import *
ZW=(0,1,1,0)
@lru_cache(None)
def send2(s,f):
    """as send, with zero words kept in front so that a return in C can be seen"""
    for pad in (0,6,24):
        try: r=send(s,ZW*pad+f) if s=='E' else send(s,f)
        except AssertionError: r='C'
        if r!='C': return r if r is None else (strip(r[0]),r[1],r[2],pad)
    return 'C'
def cyc2(f,cap=1500):
    seen={};o=[];pads=0
    while f not in seen:
        if len(o)>cap: return None
        seen[f]=len(o);o.append(f)
        r=send2('E',f)
        if r is None: return 'HALT',words(list(f)),len(o)
        if r=='C': return 'Cret',words(list(f)),len(o)
        if r[3]: pads+=1
        f=r[0]
    return o,seen[f],pads
