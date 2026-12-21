import pickle,sys
sys.set_int_max_str_digits(0)
R=pickle.load(open(sys.argv[1],'rb'))
a,b=int(sys.argv[2]),int(sys.argv[3])
def f(x):
    if isinstance(x,tuple):
        v=x[1]; return 'w'+(str(v) if v<10**12 else 'E%d:%d'%(len(str(v))-1, v%(4**6)))
    return '|%d'%x
for i in range(a,min(b,len(R))):
    st,q,L=R[i]
    print(i, len(str(st)), q, ' '.join(f(x) for x in L))
