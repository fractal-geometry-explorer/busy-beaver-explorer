import pickle,re,collections,sys,functools
seen=pickle.load(open(sys.argv[1],'rb'))
CW=('0110','0010','1100')
def parse(s):
  s=s.rstrip('0')
  m=re.match(r'^((00110)*)',s);k=len(m.group(1))//5;s=s[5*k:]
  n=len(s);INF=10**9
  best=[INF]*(n+1);back=[None]*(n+1);best[n]=0
  for i in range(n-1,-1,-1):
    # C word (allow tail padding with zeros)
    for w in CW:
      seg=s[i:i+4]
      if len(seg)<4: seg=seg+'0'*(4-len(seg))
      if seg==w:
        j=min(i+4,n)
        if best[j]<best[i]: best[i]=best[j];back[i]=('w',j)
    for L in range(1,6):
      j=i+L
      if j<=n and best[j]+1<best[i]: best[i]=best[j]+1;back[i]=('d',j)
  out=[];i=0;pos=0
  while i<n:
    t,j=back[i]
    if t=='d': out.append((s[i:j],i))
    i=j
  return k,best[0],out
D=collections.Counter();ND=collections.Counter()
for s,c in seen.items():
  k,nd,out=parse(s);ND[nd]+=c
  D[tuple(x for x,_ in out)]+=c
print(ND)
for d,c in D.most_common(60): print(c,d)
