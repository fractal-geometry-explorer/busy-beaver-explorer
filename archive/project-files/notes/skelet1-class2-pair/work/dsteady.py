import sys,time,collections; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from absrle import toks, fmtI
st,s0,k0=first_K('D'); K0=int(sys.argv[1]); K1=int(sys.argv[2])
cnt=[0]
def short(p,k=6):
    items,a,b=p
    return fmtI(items[-k:],a,b) if len(items)>k else fmtI(*p)
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    if cnt[0]<K0: return True
    A=build(*pre); B=build(*state)
    pa=parse_tokens(A); pb=parse_tokens(B)
    q=0
    while A[q]==B[q]: q+=1
    # show items near the change: count items whose tokens are before q? simpler: show last 8 items
    if not pb: print(cnt[0],'NOPARSE'); return cnt[0]<K1
    ia,ib=pa[0],pb[0]; i=0
    while i<min(len(ia),len(ib)) and ia[i]==ib[i]: i+=1
    typ='O' if state[3]==1 else 'C'
    print(cnt[0],typ,'item#%d/%d'%(i,len(ia)), fmtI(ia[max(0,i-3):i+4],0,0)[:-10],' ==> ',fmtI(ib[max(0,i-3):i+4],0,0)[:-10])
    return cnt[0]<K1
drive(st,s0,k0,log)
