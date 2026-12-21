import pickle,sys
sys.set_int_max_str_digits(0)
R=pickle.load(open(sys.argv[1],'rb'))
def parse(L):
    ws=[x[1] for x in L if isinstance(x,tuple)]
    j=max(range(len(ws)),key=lambda t:ws[t])
    return ws[:j], ws[j], ws[j+1:]
def f(v): return str(v) if v<10**12 else 'E%d'%(len(str(v))-1)
last=None
for i in range(5,len(R)-1):
    p0,F0,t0=parse(R[i][2]); p1,F1,t1=parse(R[i+1][2])
    std = len(t0)==len(t1) and all(x-y==2*4**(len(t0)-1-k) for k,(x,y) in enumerate(zip(t0,t1)))
    if not std:
        print(i, len(str(R[i][0])), 'F',f(F0),'T',[f(x) for x in t0],'->','F',f(F1),[f(x) for x in t1], 'seps', [x for x in R[i+1][2] if not isinstance(x,tuple)][-4:])
