import sys, pickle, collections
P='/home/user/busy-beaver-explorer/holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py'
sys.path.insert(0,P)
import cdigits as C
memo,st,T=pickle.load(open(sys.argv[1],'rb'))
def fr(x): return 'n' if isinstance(x,tuple) else str(x)
def lin(l,names):
    c,t=l; s=[]
    for v,a in t.items(): s.append(('' if a==1 else str(a))+names.get(v,v))
    if c or not s: s.append(str(c))
    return '+'.join(s).replace('+-','-')
out=collections.OrderedDict()
for key,res in memo.items():
    usepre,rd,lb,end=key
    # strip the T-chain with big runs for display
    names={}
    lhs=[]
    for i,(sh,b) in enumerate(rd):
        if isinstance(b,tuple): names['v%d'%i]=chr(97+i); lhs.append('[%s]%s'%(chr(97+i),sh))
        else: lhs.append('[%d]%s'%(b,sh))
    names['z']='L'
    L=('L' if isinstance(lb,tuple) else str(lb))
    l=('^' if usepre else '..')+' '.join(lhs)+' [%s]'%L
    if res[0]=='ok':
        ctx,nd,nl,ne,steps=res[1]
        r=' '.join('[%s]%s'%(lin(x,names),sh) for sh,x in nd)+' [%s]'%lin(nl,names)
    else: r=res[0].upper()+' '+str(res[1:])[:80]
    print(l,' -> ',r)
