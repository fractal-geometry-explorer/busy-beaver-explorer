import sys,random
def cell(x,e):
    if e==0: return x,0
    if e==1: return x^1,0
    if e==2: return x,(3 if x else 1)
    return x^1,(3 if x else 2)
random.seed(int(sys.argv[1])); L=int(sys.argv[2]); N=int(sys.argv[3])
Z=[random.randint(0,1) for _ in range(L)]; n=random.randint(0,2)
open('st.txt','w').write(f"0 {n} 0 "+''.join(map(str,Z))+"\n")
for s in range(N):
    pat=1 if (n%3)!=2 else 0; e=3 if pat else 2
    for j in range(L):
        Z[j],e=cell(Z[j],e)
        if e==0: break
    if e:
        print("EXIT", {1:'F',2:'P0',3:'P1'}[e], "at sweep", s); print(''.join(map(str,Z))); break
    n+=1
else: print("none")
