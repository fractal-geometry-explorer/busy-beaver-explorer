import random,sys
sys.path.insert(0,'/tmp/w')
from acc2 import mk,Bad
from collections import Counter
calls=mk('1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---')
W={'t':'1010','d0':'01010','d1':'11010','a0':'01001010','a1':'11001010'}
for n in range(4):
    b,c=n%2,n//2
    W['E%d'%n]='%d100%d1010'%(b,c); W['F%d'%n]='%d100%d1001010'%(b,c)
    for i in (0,1): W['G%d%d'%(n,i)]='%d100%d100%d1010'%(b,c,i)
LET=sorted(W.items(),key=lambda kv:-len(kv[1]))
ENDS=('1','0101','1101','11','01001','11001','100101')
def tok(s):
    out=[];i=0
    while i<len(s):
        if s[i:] in ENDS: out.append('|'); return out
        for k,w in LET:
            if s.startswith(w,i): out.append(k); i+=len(w); break
        else: out.append('?'+s[i:i+20]); return out
    return out
ODD=[k for k in W if k!='t' and W[k][0]=='1']
random.seed(int(sys.argv[1])); C=Counter(); ex={}; N=0
NEW=[k for k in W if k[0] in 'EFG']
while N<int(sys.argv[2]):
    seq=[]
    for j in range(random.randint(2,10)):
        c=random.choice(['t','t','t','d0','d1','a0','a1']) if random.random()>0.3 else random.choice(NEW)
        if (not seq or seq[-1]=='t') and c!='t' and c not in ODD: continue
        seq.append(c)
    if not seq: continue
    r='10101010'+''.join(W[c] for c in seq)+'100101'
    try: r2=''.join(map(str,calls([1,0]+[int(ch) for ch in r],1)))
    except (Bad,RecursionError): continue
    N+=1
    T=tok(r2)
    if T[-1][0]=='?':
        q=T[-1]; key=q[:9]; C[key]+=1; ex.setdefault(key,(' '.join(seq),' '.join(T)))
    else: C['ok']+=1
print(C.most_common(25))
for k,v in list(ex.items())[:25]: print(v[0],' => ',v[1][:160])
