exec(open('/tmp/w/two.py').read().split('st={}; worst=None')[0])
import collections
cases=[]
for k in range(4,41,3):
    n=k+8; pats=[['a']*n,['b']*n]
    for j in range(n):
        p=['a']*n; p[j]='b'; pats.append(p); q=['b']*n; q[j]='a'; pats.append(q)
    for p in pats: cases.append(['D']*k+p)
tops=collections.Counter(); lastD=collections.Counter()
for F in cases:
    if not okf(F) or Sof(Pt+F)>9: continue
    for I in Is:
        t1=toks(epoch(P+''.join(T[c] for c in ''.join(F)+I)))
        if inv(t1): continue
        s=''.join(t1)
        ld=len(s)-1-s.rfind('D'); lastD[ld]+=1
        tops[s[-(ld+3):]]+=1
print('distance of last D from end:',sorted(lastD.items()))
print(len(tops),'distinct tails (from 2 before the last D)')
for k,v in tops.most_common(12): print(v,k)
# check: prefix before the tail (from the last 'DD' before the tail) has fracOK-like property, S, and total excess
bad=0; Smax=0
for F in cases:
    if not okf(F) or Sof(Pt+F)>9: continue
    for I in Is:
        t1=toks(epoch(P+''.join(T[c] for c in ''.join(F)+I)))
        if inv(t1): continue
        s=''.join(t1); ld=len(s)-1-s.rfind('D'); cut=len(s)-(ld+3)
        head=t1[:cut]; w=0; mx=-99
        for t in head: w+= -1 if t=='D' else 1; mx=max(mx,w)
        Smax=max(Smax,Sof(head))
        tot=w
        for t in t1[cut:]: tot+= -1 if t=='D' else 1
        if mx>1 or tot!=17: bad+=1
print('heads violating (max excess<=1 and total 17):',bad,'max S of head %.3f'%Smax)
