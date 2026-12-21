import re
SYM={'11':'O','10':'T','00':'Z','01':'U'}
def enc(its, BIG=4):
    s=[]; vals={}
    for x in its:
        if isinstance(x,str): s.append(x)
        else:
            w,n=x
            if n>=BIG and w in SYM: vals[len(''.join(s))]=n; s.append(SYM[w])
            else: s.append(w*n)
    return ''.join(s), vals
FR=re.compile(r'((?:11|O)+)001((?:10|T)*?)(?:00((?:10|T)*))?(?=[01UZ]|$)')
def cnt(s, st, en, vals, w):
    n=0; i=st
    while i<en:
        if s[i] in 'OT': n+=vals[i]; i+=1
        elif s[i:i+2]==w: n+=1; i+=2
        else: return None
    return n
def stack(its):
    s,vals=enc(its)
    out=[]; last=0
    for m in FR.finditer(s):
        j=cnt(s,m.start(1),m.end(1),vals,'11')
        a=cnt(s,m.start(2),m.end(2),vals,'10')
        b=cnt(s,m.start(3),m.end(3),vals,'10') if m.group(3) is not None else None
        out.append((s[last:m.start()], j, a, b)); last=m.end()
    return out, s[last:]
