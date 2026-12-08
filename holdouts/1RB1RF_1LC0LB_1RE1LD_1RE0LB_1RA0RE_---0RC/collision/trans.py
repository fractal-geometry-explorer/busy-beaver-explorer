import os; HERE = os.path.dirname(os.path.abspath(__file__))
# A-send entering SAT3 + D: trace the head word by word through D: which words change, where it turns back
import sys, itertools
sys.path.insert(0, HERE)
from scaled import T
SAT3='110011001101'
WORDS={'1000':0,'1001':1,'1011':2}
def asend(X, m=50):
    t=[int(c) for c in '1101'*2+X+'1001'*m+'1']+[0]*50
    h=8; st='A'; mx=h
    while h>=0:
        o=T[st][t[h]]; assert o
        t[h],d,st=o; h+=d; mx=max(mx,h)
    return ''.join(map(str,t)), st, mx
for D in ['', '1000','1001','1011','10111011','101110111011','10001000','1011100010011000']:
    out,st,mx=asend(SAT3+D)
    words=[out[i:i+4] for i in range(8,8+4*(3+len(D)//4+3),4)]
    print(D or '-', '->', ' '.join(words), 'ret',st,'max word',(mx-8)//4)
print('--- check transducer on all D up to length 7')
W={0:'1000',1:'1001',2:'1011'}
def model(ds):
    ds=list(ds)+[1]*3; st='P'; i=0
    while True:
        d=ds[i]
        if st=='P':
            if d==1: ds[i]=2; break
            ds[i]=1 if d==0 else 0; st='Q'
        else:
            if d==0: ds[i]=2; break
            if d==1: ds[i]=0; break
            ds[i]=1
        i+=1
    return ds
bad=0; tot=0
for L in range(0,8):
    for ds in itertools.product(range(3),repeat=L):
        out,st,mx=asend(SAT3+''.join(W[d] for d in ds))
        exp='0110'*2+SAT3+''.join(W[d] for d in model(ds))
        tot+=1
        if not out.startswith(exp) or st!='B': bad+=1
print('mismatches',bad,'of',tot)
