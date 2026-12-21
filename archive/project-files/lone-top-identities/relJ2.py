import sys; sys.path.insert(0,'.')
from ev import *
K=int(sys.argv[1]); W=W1(); logs=[]
for k in range(1,K+1):
    logs.append(derive_log(W)); W,_=predict(W)
def detail(lg,n):
    # for overflow runs at level n: list of J; and y after each following even marker
    Js=[];ys=[]
    for idx,(kind,b,a,info) in enumerate(lg):
        if kind=='over' and b[0]==n:
            Js.append(info[1])
            # next even marker
            for kind2,b2,a2,info2 in lg[idx+1:]:
                if kind2=='even': ys.append(a2[1]); break
                if kind2 in('over','tail','odd','END'): ys.append(None); break
    return Js,ys
for (ka,kb,n) in [(int(a),int(b),int(c)) for a,b,c in (s.split(',') for s in sys.argv[2:])]:
    JA,yA=detail(logs[ka-1],n); JB,yB=detail(logs[kb-1],n-1)
    print('A round',ka,'n',n,'J:',JA); print('B round',kb,'n',n-1,'y after marker:',yB, 'J', JB)
    print(' yB - JA - (2n-4):',[ (b-a-(2*n-4)) if b is not None else None for a,b in zip(JA,yB)])
