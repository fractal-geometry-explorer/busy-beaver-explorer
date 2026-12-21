import re,random,sys
exec(open('mut2.py').read().split("L=[l.split()")[0])
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
random.seed(int(sys.argv[1])); mode=sys.argv[2]; K=int(sys.argv[4]); E=int(sys.argv[5])
res={}
for trial in range(int(sys.argv[3])):
    f=random.choice(L[100:]); s=f[3]; st=ord(f[1])-65; n=len(s); mid=s[3:n-K]
    pool=['111','110','111','110','0','10'] if mode=='def' else ['111','110']
    cur=s[:3]
    while len(cur)-3<len(mid):
        for _ in range(20):
            t=random.choice(pool)
            if not P.search(cur[-300:]+t): break
        else: t='111'
        cur+=t
    cand=cur+('' if cur.endswith('0') else '0')+s[n-K:]
    if P.search(cand): continue
    x,sx=cand,st; out='ok'
    for e in range(E):
        r,sx2=epoch(x,sx)
        if r=='HALT': out='HALT@%d'%e; break
        x,sx=r,sx2
    k=out if out=='ok' else 'HALT'
    res[k]=res.get(k,0)+1
    if out!='ok' and res[k]<=3: print(out, 'ndef', cand.count('00')+len(re.findall(r'(?<=0)10',cand)))
print(res)
