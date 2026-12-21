import random,sys,collections
sys.path.insert(0,'/mnt/project-files/notes/item26')
from call import T
from parse import parse
random.seed(int(sys.argv[1])); END='1001010110101'+'001'*3
stat=collections.Counter(); ex=[]
for it in range(int(sys.argv[2])):
    L=[]; S=0
    while S<random.randint(2,12):
        j=random.choice([1,1,1,2,2,3]); L.append((j,random.randint(0,1))); S+=j
    W=''.join('1'+str(x)+'1'*(2*j-1)+'0' for j,x in L)+END
    tape=collections.defaultdict(int); p=0; st=4; tape[1]=1; tape[2]=0
    for i,c in enumerate(W): tape[3+i]=int(c)
    Lp,rest=parse(W); B=[3]
    for j,x in Lp: B.append(B[-1]+2*j+2)
    bs=set(B); pend={}; t=0; lastv=0; lastL=1; seq={b:'' for b in B}; first=None
    while t<10**7:
        r=T.get((st,tape[p]))
        if r is None: break
        old=p; tape[p]=r[0]; p+=r[1]; st=r[2]; t+=1
        if r[1]==1 and p in bs: pend[p]='ABCDEF'[st]
        if r[1]==-1 and old in bs:
            pr=pend.get(old,'?')+'ABCDEF'[st]
            code={'BC':'c','EF':'f','AF':'a','EC':'g'}.get(pr,'['+pr+']') if pr!='BE' or seq[old] else ''
            seq[old]+=code
            if pr not in ('BE','BC','EF','AF','EC'):
                k=B.index(old); first=(k,len(Lp),pr); break
        if r[1]==-1 and p==min(tape) and st==4 and t-lastv>2:
            lastv=t; Lv=0
            while tape[p+1+Lv]==1: Lv+=1
            if Lv!=lastL+2: break
            lastL=Lv
    if first:
        k,nk,pr=first
        stat[(k==nk, pr)]+=1
        if len(ex)<12: ex.append((' '.join(f"{j}{'+' if x else '-'}" for j,x in Lp), k, nk, pr, seq[B[k-1]] if k>0 else '', seq[B[k]]))
    else: stat['clean']+=1
print(stat)
for e in ex: print(e)
