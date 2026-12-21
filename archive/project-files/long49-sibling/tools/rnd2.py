import random,sys
sys.path.insert(0,'.')
from acc2 import mk,Bad
from price import price
S='1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---'
calls=mk(S)
W={'t':'1010','d0':'01010','d1':'11010','a0':'01001010','a1':'11001010','E0':'010001010','E1':'110001010','E2':'010011010','E3':'110011010'}
ODD={'d1','a1','E1','E3'}
def ip(c,a,hr):
    b=7 if c[-1] in '13' else 0
    if c=='t': return a/2,hr
    if c[0]=='d': return 4+b+2*a,hr
    if c[0]=='a': return 10.5+b+a+(0 if hr else 1.25),True
    n=int(c[1]); return 12+(7 if n%2 else 0)+(14 if n>=2 else 0)+4*a,hr
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); pE=float(sys.argv[3])
res=[];viol=0
for it in range(N):
    seq=[];a=3.0;hr=False
    for j in range(random.randint(2,30)):
        opts=['t']*4+['d0','d1','a0','a1']+(['E0','E1','E2','E3'] if random.random()<pE else [])
        c=random.choice(opts)
        a2,hr2=ip(c,a,hr)
        if a2*0.25>32: c='t'; a2,hr2=ip(c,a,hr)
        seq.insert(0,c);a,hr=a2,hr2
    # legality
    ok=all(not(seq[j-1]=='t' and seq[j]!='t' and seq[j] not in ODD) for j in range(1,len(seq)))
    if seq[0]!='t' and seq[0] not in ODD: ok=False
    if not ok or a/4>32: continue
    x=''.join(W[c] for c in seq)+'100101'; r='10101010'+x
    pr=price(x)
    if pr is None or pr[0]>32: continue
    try: r2=''.join(map(str,calls([1,0]+[int(ch) for ch in r],1)))
    except (Bad,RecursionError): print('fail',seq); continue
    p2=price(r2[8:]) if r2.startswith('10101010') else None
    v=999 if p2 is None else float(p2[0])
    res.append((v,float(pr[0]),' '.join(seq)))
    if v>32: viol+=1; print('VIOL',v,float(pr[0]),' '.join(seq),flush=True)
res.sort(key=lambda w:-w[0]); print(len(res),'viol',viol)
for w in res[:6]: print(w)
