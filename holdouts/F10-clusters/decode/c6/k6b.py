import sys,re,collections,pickle,os
import os;sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','gen'))
from k6 import *
fn=sys.argv[1]
pk=fn+'.pkl'
if os.path.exists(pk): ev=pickle.load(open(pk,'rb'))
else: ev=load(fn); pickle.dump(ev,open(pk,'wb'))
def sig(k):
    """kink types with gap classes: gap written exactly if <=4 else '*' ; comb (K3 [3])^n collapsed"""
    out=[]
    for i,x in enumerate(k):
        if i%2==1: out.append('K%d'%x if x>0 else 'Z%d'%(-x))
        else: out.append(str(x) if x<=4 else '*')
    s=' '.join(out)
    s=re.sub(r'(?:K3 3 ){3,}','COMB ',s)
    return s
C=collections.Counter();ex={}
stretch=0;prev=None
for (t,k),(t2,k2) in zip(ev,ev[1:]):
    a=sig(k).split();b=sig(k2).split()
    if a==b: continue
    # local diff of signatures
    i=0
    while i<min(len(a),len(b)) and a[i]==b[i]: i+=1
    j=0
    while j<min(len(a),len(b))-i and a[-1-j]==b[-1-j]: j+=1
    key=(' '.join(a[max(0,i-2):len(a)-j+2]),' '.join(b[max(0,i-2):len(b)-j+2]))
    C[key]+=1; ex.setdefault(key,t)
print(len(ev),'events;',sum(C.values()),'signature changes;',len(C),'distinct local changes')
for (a,b),n in C.most_common(int(sys.argv[2]) if len(sys.argv)>2 else 60): print(n,'|',a,' -> ',b,'| first t=',ex[(a,b)])
