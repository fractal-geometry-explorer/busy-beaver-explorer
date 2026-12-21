import sys,pickle,collections; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep, split
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
W=collections.Counter(); ex=[]; MX=[0]; MI=[10**9]
for n in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b); c=cut(it); L=len(it)
    for i in range(c,L):
        x=it[i]; v=min(x[1],x[2])
        if v<2**28:
            fb=L-1-i; W[min(fb,50)]+=1; MX[0]=max(MX[0],fb); MI[0]=min(MI[0],i-c)
            if len(ex)<8: ex.append((n,r,'depth below cut',i-c,'from bottom',fb,x[0],x[1].bit_length(),x[2]))
print("max height from bottom",MX[0],"min depth below cut",MI[0]); print('small (<2^28) values below the cut, by distance from bottom (50=50+):',sorted(W.items())); print(ex)
