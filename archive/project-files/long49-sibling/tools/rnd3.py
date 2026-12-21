import random,sys
sys.path.insert(0,'/tmp/w')
from acc2 import mk,Bad
from price import price
S='1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---'
calls=mk(S)
W={'t':'1010','d0':'01010','d1':'11010','a0':'01001010','a1':'11001010','E0':'010001010','E1':'110001010','E2':'010011010','E3':'110011010'}
ODD={'d1','a1','E1','E3'}
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
res=[];viol=0;tried=0
for it in range(N):
    # targeted: prefix (t|d1)* then a0, then random tail
    seq=[]
    for j in range(random.randint(0,4)): seq.append(random.choice(['t','d1','t']))
    seq.append(random.choice(['d1','t']) if (not seq or seq[-1]=='t') else random.choice(['d1','a0']))
    if seq[-1]=='t': seq.append('d1')
    seq.append('a0')
    for j in range(random.randint(0,8)):
        c=random.choice(['t','t','d0','d1','a0','a1','E0','E1','E2','E3'][:8 if random.random()<0.7 else 10])
        if seq[-1]=='t' and c not in ODD and c!='t': c='d1'
        seq.append(c)
    if seq[0]!='t' and seq[0] not in ODD: continue
    x=''.join(W[c] for c in seq)+'100101'; r='10101010'+x
    pr=price(x)
    if pr is None or pr[0]>32: continue
    tried+=1
    try: r2=''.join(map(str,calls([1,0]+[int(ch) for ch in r],1)))
    except (Bad,RecursionError): continue
    p2=price(r2[8:]) if r2.startswith('10101010') else None
    v=999 if p2 is None else float(p2[0])
    res.append((v,float(pr[0]),' '.join(seq)))
    if v>32: viol+=1; print('VIOL',v,float(pr[0]),' '.join(seq),flush=True)
res.sort(key=lambda w:-w[0]); print(tried,'viol',viol)
for w in res[:6]: print(w)
