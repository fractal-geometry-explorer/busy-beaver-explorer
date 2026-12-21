from Tg import Tg
import collections, sys
s=('A',6); N=int(sys.argv[1]); st=collections.Counter(); maxk=0
for i in range(N):
    if s[0]=='halt': print('HALT at',i); break
    if s[0]=='S':
        a,cs=s[1],s[2]; maxk=max(maxk,len(cs))
        if a<=4: st['a=%d'%a]+=1
        for j,c in enumerate(cs):
            if c<=3: st['c%s=%d'%('odd' if j%2==0 else 'even',c)]+=1
        if any(c<0 for c in cs): st['neg']+=1
    else:
        if s[1]<=4: st['A=%d'%s[1]]+=1
    s=Tg(s)
    if i<40: print(i,s if s[0]=='A' else (s[0],s[1],s[2][:6],len(s[2])))
print(dict(st), 'maxk',maxk, 'final', s[0], len(s[2]) if s[0]=='S' else '', s[1].bit_length())
