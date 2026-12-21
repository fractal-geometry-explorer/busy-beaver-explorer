from g import *
import sys
def tok(r): return ''.join(Dw(int(t[1:])) if t[0]=='D' else t for t in r.split())
r=tok(sys.argv[1]); K=int(sys.argv[2])
for i in range(K):
    q,s,n,h=call(r,maxsteps=10**8)
    if h: print('HALT'); break
    if q=='B' and s[0]=='1': r=s[1:]; tag='L'
    elif q=='C' and s[:3]=='100':
        # CfgJ l s: J then goes left: leftJ turns S n on left into D(n+1). treat call as returning J; report
        r=s[3:]; tag='J'
    else: print('??',q,s[:40]); break
    print(i+1,tag,n,parse(r))
