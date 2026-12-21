import sys, collections
f=sys.argv[1]; side=sys.argv[2]
seqs=[]
for line in open(f):
    p=line.split()
    if p[0]!=side: continue
    s=p[4]
    seqs.append(s)
def bits(s):
    # pairs from the left; defect if pair == '00' (R) -- generic: second char of pair? use pair != majority
    return [1 if s[i:i+2]=='00' else 0 for i in range(0,len(s)-1,2)]
D=[bits(s) for s in seqs[50:250]]
print('lengths', [len(d) for d in D[:10]], [len(D[i+1])-len(D[i]) for i in range(20)])
# right-aligned window fit: new[-1-j] = f(old[-1-j-a .. -1-j+b])
best=None
for shift in range(-3,4):
  for a in range(0,7):
    for b in range(0,7):
      tab={}; conf=0; tot=0
      for k in range(len(D)-1):
        o=D[k]; n=D[k+1]
        for j in range(len(n)):
          idx=len(o)-1-j+shift  # old position aligned
          key=tuple(o[x] if 0<=x<len(o) else 2 for x in range(idx-a, idx+b+1))
          v=n[len(n)-1-j]
          tot+=1
          if key in tab and tab[key]!=v: conf+=1
          else: tab[key]=v
      if best is None or conf<best[0]: best=(conf,tot,shift,a,b)
      if conf==0: print('exact',shift,a,b,len(tab)); 
print(best)
