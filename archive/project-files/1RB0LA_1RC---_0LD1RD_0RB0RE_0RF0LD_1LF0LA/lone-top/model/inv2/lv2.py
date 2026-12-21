import sys
exec(open('wstruct.py').read().split("for k in range(1,int")[0])
lo,hi=int(sys.argv[2]),int(sys.argv[3])
for k in range(1,int(sys.argv[1])+1):
    wall,Wp,fl=predict(W); W=[[0,wall+19],[1,6]]+Wp
    g=[x[1] for x in W if x[0]==0]
    L=[x for x in g if geo(x) is None and lo<=len(str(x))<=hi]
    if L and k%4 in (1,3) and k>=10:
        b=max(L).bit_length()
        P=2**(b-1) if abs(L[0]-2**(b-1))<abs(L[0]-2**b) else 2**b
        print(k,'P=2^%d'%(P.bit_length()-1),[x-P for x in L])
