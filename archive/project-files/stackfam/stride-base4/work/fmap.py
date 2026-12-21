import pickle,sys
sys.set_int_max_str_digits(0)
R=pickle.load(open(sys.argv[1],'rb'))
a,b=int(sys.argv[2]),int(sys.argv[3])
prev=None
for i in range(a,min(b,len(R))):
    st,q,L=R[i]
    ws=[x[1] for x in L if isinstance(x,tuple)]
    seps=[x for x in L if not isinstance(x,tuple)]
    # find the biggest
    j=max(range(len(ws)),key=lambda t:ws[t])
    F=ws[j]
    pre=ws[:j]
    out=[i,len(ws)-j-1,'pre',pre,'F%4096',F%4096,'F%3',F%3,'lenF',len(str(F))]
    if prev: 
        import math
        out+=['ratio~%.4f'%(F/prev) if F<10**300 else '']
    prev=F
    print(*out)
