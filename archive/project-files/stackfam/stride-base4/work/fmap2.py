import pickle,sys
sys.set_int_max_str_digits(0)
R=pickle.load(open(sys.argv[1],'rb'))
def parse(L):
    ws=[x[1] for x in L if isinstance(x,tuple)]
    j=max(range(len(ws)),key=lambda t:ws[t])
    return ws[:j], ws[j], ws[j+1:]
a,b=int(sys.argv[2]),int(sys.argv[3])
for i in range(a,b):
    p0,F0,t0=parse(R[i][2]); p1,F1,t1=parse(R[i+1][2])
    d=F1-3*F0 if F1>2*F0 else F1-F0
    print(i, 'x3' if F1>2*F0 else '+', d, 'pre', p0, 'timers', [x-y for x,y in zip(t0,t1)] if len(t0)==len(t1) else ('LEN',len(t0),len(t1)))
