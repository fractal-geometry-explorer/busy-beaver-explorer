def parse(m):
    t={}
    for i,g in enumerate(m.split('_')):
        for y in (0,1):
            s=g[3*y:3*y+3]
            t[(chr(65+i),y)]=None if s[2]=='-' else (int(s[0]),1 if s[1]=='R' else -1,s[2])
    return t
def run(m,q,N):
    T=parse(m);tape={};p=0;out=[]
    for n in range(N):
        tr=T[(q,tape.get(p,0))]
        if tr is None: return out,('halt',n)
        tape[p],d,q=tr; p+=d; out.append((q,p,dict(tape)) if n%9973==0 else None)
    return out,None
m3='1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---'
m3a='1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---'
mp={'A':'E','B':'A','C':'B','D':'C','E':'D','F':'F'}
# check tables
T3=parse(m3);Ta=parse(m3a)
ok=all((T3[(q,y)] is None and Ta[(mp[q],y)] is None) or (T3[(q,y)][0]==Ta[(mp[q],y)][0] and T3[(q,y)][1]==-Ta[(mp[q],y)][1] and mp[T3[(q,y)][2]]==Ta[(mp[q],y)][2]) for q in 'ABCDEF' for y in (0,1))
print('mirror conjugate:',ok)
# and compare 3' with machine 1 only differ in D1,E1,F0
print(m3a); print('1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---')
