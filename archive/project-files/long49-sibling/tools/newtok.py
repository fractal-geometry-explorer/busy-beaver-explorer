import random,sys
sys.path.insert(0,'/tmp/w')
from acc2 import mk,Bad
from collections import Counter
calls=mk('1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---')
W={'t':'1010','d0':'01010','d1':'11010','a0':'01001010','a1':'11001010','E0':'010001010','E1':'110001010','E2':'010011010','E3':'110011010'}
LET=sorted(W.items(),key=lambda kv:-len(kv[1]))
ODD={'d1','a1','E1','E3'}
def tok(s):
    out=[];i=0
    while i<len(s):
        for k,w in LET:
            if s.startswith(w,i): out.append(k); i+=len(w); break
        else: out.append('?'+s[i:i+14]); return out
    return out
random.seed(int(sys.argv[1])); C=Counter(); ex={}
for it in range(int(sys.argv[2])):
    seq=[]
    for j in range(random.randint(2,12)):
        c=random.choice(['t','t','t','d0','d1','a0','a1','E0','E1','E2','E3'])
        if (not seq or seq[-1]=='t') and c not in ODD and c!='t': c=random.choice(['d1','a1','E1','E3'])
        seq.append(c)
    r='10101010'+''.join(W[c] for c in seq)+'100101'
    try: r2=''.join(map(str,calls([1,0]+[int(ch) for ch in r],1)))
    except (Bad,RecursionError): continue
    T=tok(r2+'') 
    for x in T:
        if x[0]=='?': C[x[:9]]+=1; ex.setdefault(x[:9],(' '.join(seq),r2))
print(C.most_common(30))
for k,v in list(ex.items())[:12]: print(k,'<=',v[0],'\n   ',v[1][:150])
