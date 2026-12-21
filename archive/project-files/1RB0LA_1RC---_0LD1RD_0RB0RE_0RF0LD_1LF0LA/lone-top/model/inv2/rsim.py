# value-level round simulator: W (runs after the seed) from RecT 112110|0
import pickle,sys
def wv(w):
    v=0
    for d in w: v=4*v+d
    return v
def M(n): return (2*4**(n+1)-5)//3
def Z2(N): return 0 if N==0 else 12 if N==1 else 2*4**N+Z2(N-1)
FLAGS=[]
def count(v,n,I):
    """I incs. returns ('ok',v,n) or ('exh', incs_used_to_exhaust)"""
    if v+I<=M(n): return ('ok',v+I,n)
    used=M(n)-v; I-=M(n)-v; v=M(n)
    while n>=2 and I>=4**n:
        I-=4**n; used+=4**n; n-=1; v=M(n)
    if n==1:
        if I>=6: return ('exh',used+6)
        FLAGS.append(('short-last',I)); return ('exh?',used)
    if I==0: return ('ok',v,n)
    if I<2*n+5: FLAGS.append(('Tregion',n,I))
    return ('ok',M(n)+I-3*4**n,n-1)
TAIL=[[0,6],[1,9],[0,1],[1,7]]
def run(W):
    v=wv([1,1,2,1,1,0,0]); n=6; i=0; carry=6; log=[]
    while True:
        if i>=len(W): Z=10**100; nxt=None   # blank
        else:
            assert W[i][0]==0; Z=W[i][1]-carry; nxt=W[i+1] if i+1<len(W) else None
        carry=0
        if nxt is not None and W[i:i+4]==TAIL:
            # tail: 0^6 1^6 TREST(...0^6)  -- tail_step needs 3 incs within the 0^6
            r=count(v,n,3)
            if r[0]!='ok': return log+[('exh-in-tail',)]
            v,n=r[1],r[2]; v=64*(v)+16; n+=3   # value after: 64*(v+3)+16 with v+3 already counted
            log.append(('T',n)); i+=4; carry=6; continue
        incs=Z//2 if Z%2==0 else (Z-1)//2
        r=count(v,n,incs)
        if r[0]!='ok':
            used=r[1]; rem=Z-2*used
            log.append(('EXH','zeros used',2*used,'remaining',rem,'gap index',i,'parity',Z%2))
            return log
        v,n=r[1],r[2]
        if Z%2==1: v-=2; carry=4
        v*=4; n+=1; log.append(('M',Z,n)); i+=2
WS=pickle.load(open(sys.argv[1],'rb'))
for k,R in enumerate(WS[1:-1],1):
    FLAGS.clear()
    W=R[6:]
    log=run(W)
    print('round',k,'events',len(log),log[-1],'flags',FLAGS[:5])
    nxtW=WS[k+1][6:]
    print('   next W head',nxtW[:8], 'this W at exhaust gap', (W[log[-1][6]] if log[-1][0]=='EXH' and log[-1][6]<len(W) else 'blank'))
