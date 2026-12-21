# token-bigram inward DFAs learned from the real run; closure test with explore()
import sys, random
from explore import Auto, explore, path
from val import sim_samples
X=int(sys.argv[1]) if len(sys.argv)>1 else 2
def cls(n):
    return n if n<=X else 'B%d'%(n%4)
def nxt(c):
    if isinstance(c,int):
        return c+1 if c+1<=X else 'B%d'%((c+1)%4)
    return 'B%d'%((int(c[1])+1)%4)
def toks(cells):  # inward order list of bits, first is far end (after infinite zeros)
    out=[];i=0
    while i<len(cells):
        j=i
        while j<len(cells) and cells[j]==cells[i]: j+=1
        out.append((cells[i],j-i)); i=j
    return out
def collect(T,n,start):
    BL=set();BR=set()
    for k,st,t,h,lo,hi in sim_samples(T,n):
        if k<start: continue
        left=[0]+list(t[lo:h]); right=[0]+list(t[h:hi+1])[::-1]
        for side,cells,B in (('L',left,BL),('R',right,BR)):
            tk=toks(cells)
            # first token is the infinite zeros: class 'inf'; last token is partial (head end): not closed
            prev=('inf',)
            for (b,l) in tk[1:-1]:
                cur=(b,cls(l)); B.add((prev,cur)); prev=cur
            B.add((prev,'END'))  # previous closed token before partial head-end token
    return BL,BR
def build(B):
    # states: (prev_closed_token, bit, lenclass); start: ('inf',) zeros
    start=(('inf',),0,'inf')
    idx={start:0}; st=[start]; inward={}
    i=0
    while i<len(st):
        prev,b,c=st[i]
        for x in (0,1):
            if c=='inf':
                if x==0: n=start
                else: n=(prev,1,1)
            elif x==b:
                n=(prev,b,nxt(c))
            else:
                cur=(b,c)
                if (prev,cur) not in B: continue
                n=(cur,x,1)
            # partial state must be extendable to END eventually: require prev allowed before END? keep loose
            if n not in idx: idx[n]=len(st); st.append(n)
            inward[(i,x)]=idx[n]
        i+=1
    return inward,st,idx
def feed(inward,cells):
    q=0
    for x in cells:
        q=inward.get((q,x))
        if q is None: return None
    return q
if __name__=='__main__':
    T=int(sys.argv[2]); n=int(sys.argv[3]); start=int(sys.argv[4])
    BL,BR=collect(T,n,start)
    print('bigrams',len(BL),len(BR))
    iL,sL,_=build(BL); iR,sR,_=build(BR)
    print('states',len(sL),len(sR))
    # start config: last sample config
    for k,st,t,h,lo,hi in sim_samples(T,1,seed=7): pass
    ql=feed(iL,[0]+list(t[lo:h])); qr=feed(iR,[0]+list(t[h:hi+1])[::-1])
    print('start',k,st,ql,qr)
    acc=list(range(len(sL)))
    AL=Auto(iL,[ql]+[q for q in acc if q!=ql]); AR=Auto(iR,[qr]+[q for q in range(len(sR)) if q!=qr])
    S,hs=explore(AL,AR,start=st,limit=300000)
    print('abstract configs',len(S),'failures',len(hs))
    for a,x in hs[:2]:
        p=path(S,a); print('fail',x,len(p))
        for s in p[-30:]: print('  ',"ABCDEF"[s[0]],sL[s[1]],sR[s[2]])
