from mid import runrule
from sweep import cells
n=2;k=3
w='0'+'10'*n+'111'+'01'*k+'10'+'10'*6
hist,tape,K=runrule(w,n)
B=6*n
init={i+1:c for i,c in enumerate(cells(w))}
print('cells from B:',''.join(str(init.get(B+i,0)) for i in range(0,50)))
print('final from B:',''.join(str(tape.get(B+i,0)) for i in range(0,50)))
for (t,h,st,b) in hist:
    if t>=22: print(t,h-B,"ABCDEF"[st],b, end=' | ')
