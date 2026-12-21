import subprocess,json,sys,math,itertools
from collections import Counter
def runs(t):
    r=[];i=0
    while i<len(t):
        j=i
        while j<len(t) and t[j]==t[i]: j+=1
        r.append((t[i],j-i,i,j));i=j
    return r
def infer(m,steps=3000000,ns=6):
    o=subprocess.run(['./snap',m,str(steps),str(ns)],capture_output=True,text=True).stdout.split('\n')
    C={'0':Counter(),'1':Counter()}
    for l in o:
        p=l.split()
        if len(p)<3: continue
        h=int(p[0]);t=p[2]
        rr=runs(t)
        for (b,n,i,j) in rr[1:-1]:
            if abs(i-h)<6 or abs(j-h)<6: continue
            C[b][n]+=1
    res={}
    mx={b:max(C[b]) if C[b] else 0 for b in C}
    s='0' if mx['0']<=mx['1'] else '1'; d='1' if s=='0' else '0'
    dl=sorted(C[d]);
    off=dl[0] if dl else 1
    g=0
    for n in dl: g=math.gcd(g,n-off)
    return {'dsym':int(d),'stride':g or 1,'offset':off,'seps':sorted(C[s]),'digits':dl[:12],'ndig':len(dl),'maxdig':dl[-1] if dl else 0,'raw':l[:0]}
if __name__=='__main__':
    ms=[l.strip() for l in open(sys.argv[1]) if l.strip()]
    out={}
    for m in ms:
        try: out[m]=infer(m)
        except Exception as e: out[m]={'err':str(e)}
        print(m,out[m],flush=True)
    json.dump(out,open(sys.argv[2],'w'))
