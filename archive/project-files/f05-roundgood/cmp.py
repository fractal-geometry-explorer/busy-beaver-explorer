import sys, time; sys.path.insert(0,'.')
import fast
from decimal import Decimal
N=int(Decimal(sys.argv[3]))
ha,ra,_=fast.run(sys.argv[1],N)
hc,rc,_=fast.run(sys.argv[2],N)
A=[x[2] for x in ha.top]; C=[x[2] for x in hc.top]
print("events",len(A),len(C),ra,rc,"F",len(ha.fev),len(hc.fev))
# find alignment: C index j such that C[j] == A[i] with first+16
off=None
for j in range(len(C)):
    for i in range(len(A)):
        if C[j][0]==A[i][0]+16 and C[j][1:]==A[i][1:] and len(A[i])>1:
            off=j-i;break
    if off is not None:break
print("offset",off)
bad=0
for i in range(len(A)):
    j=i+off
    if 0<=j<len(C):
        ok = C[j][0]==A[i][0]+16 and C[j][1:]==A[i][1:]
        if not ok:
            print("PART at A event",i,"steps~1e%d"%(len(str(ha.top[i][0]))-1),A[i][:4] if len(str(A[i][:4]))<300 else '', C[j][:4] if len(str(C[j][:4]))<300 else ''); bad+=1
            if bad>3: break
print("done")
