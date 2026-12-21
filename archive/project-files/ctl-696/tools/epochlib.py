import random,re,sys
T="1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
tr={}
for i,g in enumerate(T.split('_')):
    for r in range(2):
        s=g[3*r:3*r+3]
        if s[0]!='-': tr[(i,r)]=(int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
def epoch(w, maxsteps=10**7):
    tape=[0]*2000+[0]+list(map(int,w))+[0]*2000
    p=2000; st=0; lo=p; hi=0; t=0
    while t<maxsteps:
        k=(st,tape[p])
        if k not in tr: return 'HALT',None,None
        a,d,ns=tr[k]; tape[p]=a; p+=d; st=ns; t+=1
        hi=max(hi,p)
        if p<lo: return ''.join(map(str,tape[p:])).rstrip('0'), hi-2000, st
    return 'TIMEOUT',None,None
