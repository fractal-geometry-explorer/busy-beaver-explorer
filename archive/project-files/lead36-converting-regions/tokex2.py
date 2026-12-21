import sys
def tok(s,h):
    if len(s)%2: s='0'+s; h+=1
    pairs=[s[i:i+2] for i in range(0,len(s),2)]
    hp=h//2
    out=[];i=0
    while i<len(pairs):
        start=i
        p=0
        while i<len(pairs) and pairs[i]=='01': p+=1;i+=1
        q=0
        while i<len(pairs) and pairs[i]=='11': q+=1;i+=1
        if p==0 and q==0: t='['+pairs[i]+']'; i+=1
        else: t=f'{p}.{q}'
        if start<=hp<i: t='<'+t+'>'
        out.append(t)
    res=[];n=0
    for t in out:
        if t=='2.2': n+=1; continue
        if n: res.append(f'W{n}'); n=0
        res.append(t)
    if n: res.append(f'W{n}')
    return res
for l in open(sys.argv[1]):
    k,st,h,s=l.split()
    print(k,st,' '.join(tok(s,int(h))))
