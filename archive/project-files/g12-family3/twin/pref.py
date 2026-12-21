import pickle,re,collections
seen=pickle.load(open('vstarts.pkl','rb'))
Cre=re.compile(r'^(0110|0010|1100)*0*$')
U=collections.Counter()
for s,c in seen.items():
  for i in range(len(s)+1):
    if Cre.match(s[i:]): U[s[:i]]+=c;break
print(len(U))
# generalize: compress (00110)^k at the start
G=collections.Counter()
for u,c in U.items():
  m=re.match(r'^((00110)*)(.*)$',u);G[('P*' if m.group(1) else '')+'|'+m.group(3)]+=c
print(len(G))
for u,c in sorted(G.items(),key=lambda x:len(x[0]))[:400]: print(c,u)
