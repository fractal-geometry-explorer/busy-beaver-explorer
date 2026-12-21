import sys
sys.path.insert(0,'/tmp/w')
def tok(s):
    if len(s)%2: s='0'+s
    pairs=[s[i:i+2] for i in range(0,len(s),2)]
    out=[];i=0
    while i<len(pairs):
        p=0
        while i<len(pairs) and pairs[i]=='01': p+=1;i+=1
        q=0
        while i<len(pairs) and pairs[i]=='11': q+=1;i+=1
        if p==0 and q==0: out.append('['+pairs[i]+']'); i+=1
        else: out.append(f'{p}.{q}')
    res=[];n=0
    for t in out:
        if t=='2.2': n+=1; continue
        if n: res.append(f'W{n}'); n=0
        res.append(t)
    if n: res.append(f'W{n}')
    return res
want=sys.argv[1]; off=int(sys.argv[2]); lim=int(sys.argv[3])
n=0
for l in open('/tmp/w/fr.txt'):
    k,st,p,s=l.split(); p=int(p)
    if st!=want: continue
    n+=1
    if n>lim: break
    print(k, ' '.join(tok(s[:p+off])[-14:]), '|', s[p+off:p+off+40])
