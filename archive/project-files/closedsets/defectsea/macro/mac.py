import sys,collections
R=[]
for l in open('rt.txt'):
    i,q,s=l.split()
    if q=='D' and len(s)%2==0: R.append((int(i),s))
T={('F','10'):('10','F'),('F','00'):('00','B'),('B','10'):('10','E'),('B','00'):('10','E'),('E','10'):('10','D'),('D','10'):('00','B'),('D','00'):('10','F')}
PRE={'B':'101010','F':'10101000','E':'1010'}
def pred(s):
    p=[s[k:k+2] for k in range(0,len(s),2)]
    st='B'; out=[]
    for i in range(len(p)-1,-1,-1):
        if (st,p[i]) not in T: return None,(st,i,p[i])
        o,st=T[(st,p[i])]; out.append(o)
    out.reverse()
    if st not in PRE: return None,(st,-1,'')
    return PRE[st]+''.join(out)[:-2]+'00',st
ok=bad=0; badc=collections.Counter(); ex=[]
for k in range(len(R)-1):
    a=R[k][1]; b=R[k+1][1]
    p,info=pred(a)
    if p==b: ok+=1
    else:
        bad+=1; badc[str(info)[:20] if p is None else 'mismatch']+=1
        if len(ex)<6: ex.append((k,a,b,p,info))
print(ok,bad,badc.most_common(10))
for k,a,b,p,info in ex:
    print(k,info); print(' a',a[:80]); print(' b',b[:80]); print(' p',(p or '')[:80])
