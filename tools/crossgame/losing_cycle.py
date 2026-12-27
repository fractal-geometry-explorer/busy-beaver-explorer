"""losing_cycle.py TABLE... : is there a cycle with negative sum in the table written by oneround (TEF)?"""
import sys
for f in sys.argv[1:]:
    E={}
    for l in open(f):
        a,b,c,d,w=l.split();E[(a+' '+b,c+' '+d)]=int(w)
    V={x for e in E for x in e};D=dict.fromkeys(V,0);P={}
    for it in range(len(V)+1):
        ch=None
        for (u,v),w in E.items():
            if D[u]+w<D[v]:D[v]=D[u]+w;P[v]=u;ch=v
        if ch is None:break
    if ch is None:print(f,len(V),'nodes',len(E),'edges no losing cycle, worst',min(D.values()));continue
    x=ch
    for _ in V:x=P[x]
    c=[x];y=P[x]
    while y!=x:c.append(y);y=P[y]
    c=c[::-1];print(f,len(V),len(E),'LOSING',sum(E[(c[i],c[(i+1)%len(c)])] for i in range(len(c))),[(c[i],E[(c[i],c[(i+1)%len(c)])]) for i in range(len(c))])
