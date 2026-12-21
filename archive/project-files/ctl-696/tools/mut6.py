import re,random,sys
exec(open('mut2.py').read().split("L=[l.split()")[0])
def tok(s):
    i=0;out=[]
    while i<len(s)-1:
        for t in ('111','110','10','0'):
            if s.startswith(t,i): out.append(t); i+=len(t); break
        else: return None
    assert s[i:]=='1', s[i:]
    return out
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
random.seed(int(sys.argv[1])); E=int(sys.argv[3]); mode=sys.argv[4]; res={}
for trial in range(int(sys.argv[2])):
    i=random.randrange(3000,len(L)); s=L[i][3]; st=ord(L[i][1])-65
    T=tok(s)
    a=0
    while T[a] in ('0','10'): a+=1
    b=a
    while T[b] in ('111','110'): b+=1
    if mode=='same':  W=T[a:b]
    else: W=[random.choice(['111','110']) for _ in range(b-a)]
    cand=''.join(T[:a]+W+T[b:])+'1'
    assert len(cand)==len(s)
    x,sx=cand,st; out='ok'
    for e in range(E):
        r,sx2=epoch(x,sx)
        if r=='HALT': out='HALT'; break
        x,sx=r,sx2
    res[out]=res.get(out,0)+1
print(res)
