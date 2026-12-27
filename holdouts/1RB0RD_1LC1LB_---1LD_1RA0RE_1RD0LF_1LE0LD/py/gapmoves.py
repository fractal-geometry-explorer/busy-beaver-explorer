"""gapmoves.py STEPS: checks the three main moves on the list of gaps (README, "One trip as moves on the gap list") at every turn of the real run."""
import sys,collections
M="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD"
T={}
for s,p in zip("ABCDEF",M.split('_')):
    for b in(0,1):
        a=p[3*b:3*b+3]; T[s,b]=None if a[0]=='-' else (int(a[0]),1 if a[1]=='R' else -1,a[2])
N=int(float(sys.argv[1])); K=5
t=[0]*400000; p=200000; s='A'; hi=p; ps=None
base=p-1
def side(i,d,k=K):
    o=[];c=1
    while len(o)<k:
        if d>0 and i>=hi: o.append((c,'|'));break
        if i<p-60000: break
        if t[i]==t[i+d]: o.append((c,'zo'[t[i]])); c=1
        else: c+=1
        i+=d
    return o
Q=collections.Counter();prev=None; C=collections.Counter(); ex={}; n=0
def f(l): return ' '.join(f"{a}{b}" for a,b in l)
for k in range(N):
    if ps=='D' and s=='E' and t[p]==1:
        cur=(side(p-1,-1),side(p+1,1),p,k)
        if prev:
            L,R,_,pk=prev; L2,R2=cur[0],cur[1]; n+=1
            a,x=L[0]; b,y=L[1]; r=R[0]; rule=None
            if x=='o' and a%2==0 and b>1:
                if L2[0]==(b-1,y) and L2[1:]==L[2:]+L2[-1:]:
                    if r==(1,'o') and R2[:2]==[(1,'o'),(a+1,'o')]: rule='1one'
                    elif R2[:3]==[(1,'o'),(a,'z'),r]: rule='1'
            elif x=='z' and a%2==1 and b>1 and r==(1,'o'):
                if L2[:2]==[(a+3,'o'),(b-1,y)] and R[1][0]>1 and R2[0]==(R[1][0]-1,R[1][1]): rule='2'
            q=None
            if all(z!='|' for _,z in R[:3]) and len(L)>2 and len(R)>2:
                if x=='o' and a%2==0 and b>1: q='1one' if r==(1,'o') else '1' if (r[1]=='z')==(r[0]%2==1) else None
                if x=='z' and a%2==1 and b>1 and r==(1,'o') and R[1][0]>1: q='2'
            Q[(q,rule==q)]+=1
            if q and rule!=q: print('EXC',q,f(L),';',f(R),'=>',f(L2),';',f(R2))
            if rule: C[rule]+=1
            else:
                key=(x+str(min(a,3+a%2)),y+str(min(b,3+b%2)),r[1]+str(min(r[0],3+r[0]%2)),*( [R[1][1]+str(min(R[1][0],3+R[1][0]%2))] if len(R)>1 else []))
                C[key]+=1
                if k>2e4 or key not in ex: ex.setdefault(key,[]).append(f"{pk}+{k-pk}: {f(L)} ; {f(R)}  =>  {f(L2)} ; {f(R2)}")
        prev=cur
    hi=max(hi,p)
    ps=s; w,d,q=T[s,t[p]]; t[p]=w; p+=d; s=q
print(n);print(Q);sys.exit()
for k,v in C.most_common(60):
    print(v,k); 
    if k in ex: print('    ',ex[k][-1]); print('    ',ex[k][len(ex[k])//2])
