# fast-ish bit-stack simulator with hooks
def pk(S,i): return S[-1-i] if i<len(S) else 0
def pop(S,k):
    for _ in range(k):
        if S: S.pop()
def push(S,b):
    for x in reversed(b): S.append(x)
def step(st):
    d,L,R=st
    if d=='>':
        a,b,c,e=(pk(R,i) for i in range(4))
        if a==1: pop(R,1);push(L,[0]);return '>1',1
        if b==0: s=9 if c else 5;pop(R,3);push(R,[0,1,1]);st[0]='<';return '>00',s
        if c==0: return 'HALT',2
        if e==0: pop(R,4);push(L,[0,1,1,0]);return '>0110',6
        pop(R,4);push(R,[0,0,0,0]);st[0]='<';return '>0111',7
    a,b,c,e=(pk(L,i) for i in range(4))
    if a==0 and b==0: pop(L,2);push(L,[0,1]);st[0]='>';return '<00',3
    if a==0 and c==0: pop(L,3);push(R,[0,1,1]);return '<010',3
    if a==0 and e==0: pop(L,4);push(R,[0,1,1,1]);return '<0110',12
    if a==0:
        r=pk(R,0);pop(L,4);pop(R,1)
        if r==0: push(L,[1,1,0,0]);push(R,[1]);st[0]='>'
        else: push(L,[1,0,0]);push(R,[0,0])
        return '<0111/%d'%r,9
    if b==0: pop(L,2);push(R,[0,0]);return '<10',2
    if c==0: pop(L,3);push(R,[0,1,1]);return '<110',7
    r=pk(R,0);pop(L,3);pop(R,1);push(L,[0]);push(R,[0,1,1]);return '<111',(8 if r==0 else 12)
def out(S): return ''.join(map(str,S[::-1]))
def tok(s,toks):
    o=[];i=0
    while i<len(s):
        for t,n in toks:
            if s.startswith(t,i): o.append(n);i+=len(t);break
        else: o.append('['+s[i]+']');i+=1
    return ''.join(o)
LT=[('010110','0'),('000110','1'),('0110','/')]
RT=[('011011','M'),('0111','a'),('0000','b'),('0110','c')]
