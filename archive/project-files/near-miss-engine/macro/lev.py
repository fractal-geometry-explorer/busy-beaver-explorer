import re,sys,collections
s=open(sys.argv[1]).read()
fr=s.split('fr:')[1].split('bk:')[0].split()
toks=[]
for t in fr:
    n,c=t[1:].split('^',1); toks.append((int(n),c))
# a level head: count != '1' and n big
levels=[];junk=[]
cur=None
for i,(n,c) in enumerate(toks):
    if c!='1' and n>20:
        if cur: levels.append(cur)
        cur=[n,c,[]]
    elif cur: cur[2].append((n,c))
levels.append(cur)
J=collections.Counter()
prev=None
for n,c,j in levels:
    js=' '.join('D%d%s'%(a,'' if b=='1' else '^'+b) for a,b in j)
    # express relative to n
    js2=' '.join(('D(n-%d)'%(n-a) if a>20 else 'D%d'%a)+('' if b=='1' else '^'+b) for a,b in j)
    J[js2]+=1
    print(n, prev-n if prev else '', c, '|', js2); prev=n
print(J.most_common())
