# per overflow: law-exact (matches A or B law at its index) or not; report the smallest margins of the others
import sys; sys.path.insert(0,'.')
from logs import L
from law import runs, ulist
import heapq
from math import log10
def lg10(x): return len(str(x)) if x>10**300 else log10(max(x,1))
worst=[]; nlaw=0; noth=0
for k,lg in enumerate(L,1):
    for n,Js in runs(lg):
        uA=ulist(n,len(Js)); uB=ulist(n+1,len(Js)); X=4**n
        for i,J in enumerate(Js):
            law = (X-J==uA[i]) or (4*J+2*(n+1)-9==uB[i])
            m=J-(2*n+5); top=X-J   # top: distance from the other end (I <= 4^n)
            if law: nlaw+=1; continue
            noth+=1
            heapq.heappush(worst,(-min(lg10(m),lg10(top)),k,n,i)); 
            if len(worst)>12: heapq.heappop(worst)
print('law-exact',nlaw,'others',noth)
for w in sorted(worst,reverse=True): print('round %d n %d entry %d  log10 min(J-(2n+5), 4^n-J) = %.1f'%(w[1],w[2],w[3]+1,-w[0]))
