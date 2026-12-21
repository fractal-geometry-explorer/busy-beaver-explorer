from mutlib import *
b={'111':0,'110':1}
for fn in ('lo1.txt','lo5.txt'):
  eps=[];cur=None;last=None
  for line in open(fn):
    f=line.split(); T=tok(f[3])
    if T is None: continue
    n=len(T)
    D=[n-k for k in range(n) if T[k]=='10' and 2<n-k<n-30]
    ally=[]
    for k in range(n):
        if T[k]=='10' and 2<n-k<n-30:
            j=k+1
            while T[j] in b: j+=1
            if all(T[i]=='110' for i in range(k+1,j)): ally.append((T[k-1],j-k-1))
    if D and cur is None: cur=[int(f[0]),min(D),max(D),0,set()]
    if D and cur: cur[1]=min(cur[1],min(D));cur[2]=max(cur[2],max(D)); cur[3]+=1; cur[4]|=set(ally); last=int(f[0])
    if not D and cur: cur.append(last); eps.append(cur); cur=None
  print(fn,len(eps))
  for e in eps[:40]: print('  start',e[0],'end',e[5],'dist',e[1],'-',e[2],'snapshots',e[3],'all-y gaps (word before, len)',sorted(e[4]))
