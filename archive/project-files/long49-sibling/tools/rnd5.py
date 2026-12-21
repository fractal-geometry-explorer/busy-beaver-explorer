import random,sys
sys.path.insert(0,'/tmp/w')
from acc2 import mk,Bad
from price import price
calls=mk('1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---')
W={'F0':'010001001010','F1':'110001001010','F2':'010011001010','F3':'110011001010','t':'1010','d0':'01010','d1':'11010','a0':'01001010','a1':'11001010','E0':'010001010','E1':'110001010','E2':'010011010','E3':'110011010'}
ODD={'d1','a1','E1','E3','F1','F3'}
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); pE=float(sys.argv[3])
viol=0;tried=0;res=[]
while tried<N:
    seq=[]
    for j in range(random.randint(2,14)):
        opts=['t','t','t','d0','d1','a0','a1']
        if random.random()<pE: opts=['E0','E1','E2','E3','F0','F1','F2','F3']
        c=random.choice(opts)
        if (not seq or seq[-1]=='t') and c not in ODD and c!='t': c=c[:-1]+random.choice('13') if c[0] in 'EF' else c[:-1]+'1'
        seq.append(c)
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
for w in res[:5]: print(w)
