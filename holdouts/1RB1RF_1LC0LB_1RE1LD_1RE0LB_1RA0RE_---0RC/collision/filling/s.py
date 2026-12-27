import sys
T={}
for i,r in enumerate("1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC".split('_')):
    for b in (0,1): T[("ABCDEF"[i],b)]=r[3*b:3*b+3]
def send(s,t,lim=10**7):
    t=list(t);p=0;k=0
    while p>=0:
        if p>=len(t): t.append(0)
        a=T[(s,t[p])]
        if a[0]=='-': return 'H',t,k
        t[p]=int(a[0]);p+=1 if a[1]=='R' else -1;s=a[2];k+=1
        if k>lim: return 'T',t,k
    while t and t[-1]==0:t.pop()
    return s,t,k
pk=[2595,2995,3003,2851,2611,2619,2979,2867,2875]
def b12(x): return [x>>i&1 for i in range(12)]
row=[1,0,0,1]
wd=[[0,1,1,0],[0,0,1,0],[1,1,1,0]]
def end(i,m): return b12(pk[i])+row*m+[1]
def words(t):
    out=[];
    for j in range(0,len(t),4): out.append(''.join(map(str,(t[j:j+4]+[0]*3)[:4])))
    # rle
    r=[]
    for w in out:
        if r and r[-1][0]==w: r[-1][1]+=1
        else: r.append([w,1])
    return ' '.join(w if c==1 else f"{w}^{c}" for w,c in r)
if __name__=="__main__":
  for name,dg in (("016/017",[2,0]),("020",[2,2,1]),("021",[2,0]),("022",[2,2])):
    for i in range(9):
      t=sum((wd[d] for d in dg),[])+end(i,60)
      print("==",name,"phase",i)
      for j in range(14):
        s,t,k=send('E',t)
        if j in(0,1,2,3,4,5,13): print("  ",j+1,s,k,words(t))
        if s in 'HT':break
