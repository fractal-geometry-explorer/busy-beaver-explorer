import sys, subprocess, re, collections
from symg import parse
from symf import rules
ms=[l.strip() for l in open(sys.argv[1]) if l.strip()]
for m in ms:
    for mm in (m,'m:'+m):
        try: out=subprocess.run(['./gvis',mm,'discover','300000'],capture_output=True,text=True,timeout=60).stdout
        except subprocess.TimeoutExpired: continue
        groups=collections.defaultdict(list)
        for l in out.strip().split('\n'):
            if not l.strip(): continue
            sig,n,ne=l.split(); hc='-'
            if '/' in sig: sig,hc=sig.split('/')
            groups[(sig[1:],hc)].append((sig[0],int(n)))
        for (rest,hc),fs in groups.items():
            D=int(rest[0]); ctx=[int(c) for c in rest[1:-1]]; sout=ord(rest[-1])-65
            forms=[ord(f)-65 for f,_ in fs]
            tm=parse(mm)
            try: R=rules(tm,forms,D,ctx,sout,None if hc=='-' else int(hc),7)
            except Exception as e: print('ERR',mm,rest,hc,e); continue
            cnt=collections.Counter(v[0] for v in R.values())
            good=cnt['ok']+cnt['halt']; bad=cnt['UNRES']+cnt['BAD']+cnt['ctxread']+cnt['long']
            if cnt['ok']>=3 and bad<=4*len(forms):
                print(mm, ''.join(f for f,_ in fs)+rest+('/'+hc if hc!='-' else ''), 'n=%d'%max(n for _,n in fs), dict(cnt), flush=True)
