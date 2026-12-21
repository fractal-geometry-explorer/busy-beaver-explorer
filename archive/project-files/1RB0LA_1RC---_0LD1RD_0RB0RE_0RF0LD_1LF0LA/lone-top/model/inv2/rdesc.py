import sys
exec(open('wstruct.py').read().split("for k in range(1,int")[0])
A,B=int(sys.argv[1]),int(sys.argv[2])
for k in range(1,B+1):
    if k>=A:
        print('ROUND',k+1,'W:',fmt(W)[:200])
    wall,Wp,fl=predict(W)
    if k>=A:
        # compress MM n-sequence
        ns=[m[1] for m in MM]; s=[];j=0
        while j<len(ns):
            a=ns[j]; b=a; j+=1
            while j<len(ns) and ns[j]==b-1: b-=1; j+=1
            s.append('%d'%a if a==b else '%d..%d'%(a,b))
        e=[x for x in ('EXH',)]; 
        print('   M-moments:',' '.join(s))
    W=[[0,wall+19],[1,6]]+Wp
