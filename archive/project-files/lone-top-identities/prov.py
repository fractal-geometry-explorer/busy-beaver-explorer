# provenance-tagged rounds: each gap of W carries a tag describing who wrote it
import sys; sys.path.insert(0,'.')
from ev import *
def predict_tag(W, tags, k):
    """W runs list, tags: list parallel to the gap entries (index i of W with W[i][0]==0) -> tag"""
    lg=derive_log(W)
    st, steps, c, rest, gi = derive(W)
    ovs=[(b[0],info) for kind,b,a,info in lg if kind=='over']
    # trail blocks in chronological order; block j spans overflow j-1 -> j
    blk_tags=[]; prevn='S'
    for n,info in ovs:
        blk_tags.append(('B',k,prevn,n)); prevn=n
    ks = st['ks']; n = st['n']; x = st['T'] + 2 * c - (7 * n + 8)
    P=[];T=[]
    def add(g,t):
        P.extend([[0,g],[1,6]]); T.append(t)
    chron=list(reversed(ks))   # oldest first
    if ks:
        add(chron[0]-52, blk_tags[0])
        for j,g in enumerate(chron[1:],1): add(g, blk_tags[j])
        kk=KS(n,x)
        for j,g in enumerate(reversed(kk)): add(g, ('KS',k,prevn,n-j))
    else:
        kk=KS(n,x); first=True
        for j,g in enumerate(reversed(kk[:-1]+[None])):
            pass
        P0=[[0, x + 3 * n - 43], [1, 6]] + S3B(KS(n, x)[:-1])
        P=list(P0); T=[('B0',k)]+[('KS',k,'S',n-1-j) for j in range(len(KS(n,x))-1)]
    P+=TAIL; T.append('TAIL')
    if gi < len(W):
        P += [[0, rest]] + W[gi + 1:]
        # tags of W: gap at index gi has tag tags[gi//?]
        pos=tokidx(W).index(gi)
        T += [('rest',k,tags[pos])] + tags[pos+1:]
    return norm(P), T
def tokidx(W):
    out=[];i=0
    while i<len(W):
        out.append(i)
        if W[i:i+4]==TAIL: i+=4
        else: assert W[i][0]==0 and (i+1==len(W) or W[i+1]==[1,6]), (i,W[i:i+3]); i+=2
    return out
def gaps_with_tags(W,T):
    return [('TAIL',t) if W[i:i+4]==TAIL else (W[i][1],t) for i,t in zip(tokidx(W),T)]
def run(K):
    W=W1(); T=['init']*len(tokidx(W)); hist=[(W,T)]
    for k in range(1,K+1):
        W,T=predict_tag(W,T,k); hist.append((W,T))
    return hist
