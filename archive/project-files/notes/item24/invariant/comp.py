from model import tm
import sys
sys.setrecursionlimit(100000)
def analyse(w,maxn=20000):
    n0=len(w); tape={i:int(c) for i,c in enumerate(w)}; b=n0; tape[b]=0
    p=n0-1; s='C'; minp=p
    for n in range(maxn):
        if p<0: return 'need'
        if s=='A' and p==b: return 'stop'
        if p>b: return 'right'
        tr=tm[(s,tape[p])]
        if tr is None: return 'halt'
        w_,d,ns=tr; tape[p]=w_; p+=d; s=ns
    return 'loop'
res={'stop':0,'halt':0,'right':0,'loop':0}; leaves=[]
def explore(suf,depth):
    r=analyse(suf)
    if r=='need':
        if depth==0: leaves.append(suf); return
        for c in '01': explore(c+suf,depth-1)
    else: res[r]+=1
if __name__=="__main__":
    D=int(sys.argv[1]); explore("",D)
    print(D,res,'open',len(leaves))
