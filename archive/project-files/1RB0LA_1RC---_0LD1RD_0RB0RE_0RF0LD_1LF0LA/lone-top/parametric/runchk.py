# Check that real rounds are Run derivations of Round.v and that Round.round predicts the next packet.
import pickle,sys
P='/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/model/inv2/'
WS=pickle.load(open(P+'W9.pkl','rb'))
def M(n): return (2*4**(n+1)-5)//3
def Z2(N): return 0 if N==0 else 12+sum(2*4**j for j in range(2,N+1))
def KS(N,x):
    out=[]
    while N>=2: out.append(x+3*N+9); x=2*4**N-3*N-8; N-=1
    if N==1: out.append(x+12)
    return out[::-1]
def S3B(ks):
    out=[]
    for k in reversed(ks): out+=[[0,k],[1,6]]
    return out
TAIL=[[0,6],[1,9],[0,1],[1,7]]
def cap(v,n): return 3*v<2*(4**(n+1)-1)
def NDv(V,n):
    w=V//4
    if V%4==0 and (3*w+4**n==1 or 6*w==4**n+2): return False
    if V%4==3 and 6*w==4**n-4: return False
    return True
class Fail(Exception): pass
def req(c,msg):
    if not c: raise Fail(msg)
def round_(W):
    st=dict(ks=[],T=70,v=5712,n=6); steps=[]
    def inc(k):
        req(cap(st['v']+k,st['n']),'inc cap'); st['T']+=2*k; st['v']+=k; steps.append(('inc',k))
    def over(c,I):
        n=st['n']; a=n-2; req(a>=0,'over n'); req(3*(st['v']+c)==2*4**(a+3)-5,'over max')
        req(2*a+9<=I<=4**(a+2),'over I %d %d'%(I,n)); req((3*I-5-4**(a+2))%3==0,'v2')
        st['ks']=[st['T']+2*c-(4*a+7)]+st['ks']; st['T']=4*a+1+2*I; st['v']=(3*I-5-4**(a+2))//3; st['n']=a+1
        steps.append(('over',c,I))
    def zeros(I,last_rest):
        """consume I increments; returns ('end',c,rest) if the round ends here"""
        while True:
            v,n=st['v'],st['n']; c=M(n)-v
            if I<=c: inc(I); return None
            if 2*I>=2*c+Z2(n)+8 and last_rest is not None:
                return ('end',c,last_rest-(2*c+Z2(n)+8))
            req(n>=2,'n=1 overflow')
            J=min(I-c,4**n); over(c,J); I-=c+J
            if I==0: return None
    i=0; carry=6; pend_odd=None
    while True:
        if i>=len(W): Z=None
        else: Z=W[i][1]-carry
        carry=0
        if Z is not None and W[i:i+4]==TAIL and i+4<=len(W):
            req(pend_odd is None,'odd before tail')
            req(st['v']%4==0,'tail mod'); req(cap(st['v']+3,st['n']),'tail cap')
            st['T']+=29; st['v']=64*(st['v']+3)+16; st['n']+=3; steps.append(('tail',)); i+=4; carry=6; continue
        if Z is None: zz=2*(M(st['n']+1)+8)+Z2(st['n']+1)+20
        else: zz=Z
        if pend_odd is not None:
            # R_odd: K increments from this gap (without overflow), the rest by inc/over
            v,n=st['v'],st['n']; K=min(zz//2, M(n+1)-4*(v-2))
            req(n>=1,'odd n'); req(cap(v,n),'odd cap'); req(NDv(v,n),'odd ND'); req(2*n+5<=K,'odd K %d n %d'%(K,n))
            req(cap(4*(v-2)+K,n+1),'odd cap2')
            st['T']+=11+2*K; st['v']=4*(v-2)+K; st['n']=n+1; steps.append(('odd',K)); pend_odd=None
            zz-=2*K
        incs=zz//2
        r=zeros(incs, zz if Z is None or i==len(W)-1 or True else None)
        if r:
            _,c,rest=r
            return st,steps,c,rest,i
        if zz%2==1: pend_odd=True; i+=2; carry=4; continue
        else:
            req(cap(st['v'],st['n']),'even cap'); st['T']+=6; st['v']*=4; st['n']+=1; steps.append(('even',))
        i+=2
ok=0
for k in range(int(sys.argv[2]) if len(sys.argv)>2 else 1,int(sys.argv[1])):
    W=WS[k][6:]
    try: st,steps,c,rest,gi=round_(W)
    except Fail as e: print('round',k,'FAIL',e); continue
    ks=st['ks']; kl=ks[-1]; ks0=ks[:-1]; n=st['n']; x=st['T']+2*c-(7*n+8)
    req(n>=1 and kl>=52,'end cond')
    pred=[[0,kl-52],[1,6]]+S3B(KS(n,x)+ks0)+TAIL
    if gi<len(W): pred+=[[0,rest]]+W[gi+1:]
    real=WS[k+1][6:]
    from collections import Counter
    print('round',k,'steps',Counter(s[0] for s in steps),'end n',n,'match',pred==real, len(pred),len(real))
    if pred!=real:
        for j,(a,b) in enumerate(zip(pred,real)):
            if a!=b: print('  first diff at',j,a,b); break
