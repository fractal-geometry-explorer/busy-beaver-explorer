import re
SYM={'11':'O','10':'T','00':'Z','01':'U'}
def enc(its, BIG=6):
    s=[]; vals=[]
    for x in its:
        if isinstance(x,str): s.append(x)
        else:
            w,n=x
            if n>=BIG and w in SYM: s.append(SYM[w]); vals.append(n)
            else: s.append(w*n)
    return ''.join(s), vals
def count(part, vals, pos, w):
    """count copies of w in part (literal w pairs and big symbols)"""
    n=0; i=0; idx=0
    sym=SYM[w]
    while i<len(part):
        if part[i]==sym: n+=vals[pos[i]]; i+=1
        elif part.startswith(w,i): n+=1; i+=2
        else: return None
    return n
FR=re.compile(r'([01])((?:11|O)*)001((?:10|T)*)00((?:10|T)*)')
def frames(its):
    s,vals=enc(its)
    # map index of big symbol -> its value index
    pos={}; k=0
    for i,ch in enumerate(s):
        if ch in 'OTZU': pos[i]=k; k+=1
    out=[]; last=0
    for m in FR.finditer(s):
        j=count(m.group(2),vals,{i-m.start(2):pos[i] for i in range(m.start(2),m.end(2)) if i in pos},'11')
        a=count(m.group(3),vals,{i-m.start(3):pos[i] for i in range(m.start(3),m.end(3)) if i in pos},'10')
        b=count(m.group(4),vals,{i-m.start(4):pos[i] for i in range(m.start(4),m.end(4)) if i in pos},'10')
        out.append((s[last:m.start()][-8:]+'|'+m.group(1), (j,a,b)))
        last=m.end()
    return out, s[last:][:40]
