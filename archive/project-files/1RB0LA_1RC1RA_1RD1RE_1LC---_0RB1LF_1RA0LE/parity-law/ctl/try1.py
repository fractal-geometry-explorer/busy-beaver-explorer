from explore import *
R={(0,0):0,(0,1):1,(1,1):2,(1,0):3,(2,0):3,(3,0):4,(3,1):1,(4,0):5,(4,1):1,(5,0):4}
L={(0,0):0,(0,1):1,(1,1):2,(2,1):1,(2,0):3,(3,1):1}
AL=Auto(L,[0]);AR=Auto(R,[0])
S,h=explore(AL,AR)
print(len(S),len(h))
names_r="Bk O1 O2 Z1 Ze Zo".split(); names_l="Bk P1 P2 S".split()
if h:
    a,x=h[0]
    for c in path(S,a): print("ABCDEF"[c[0]],names_l[c[1]],names_r[c[2]])
    print("halt reading",x)
