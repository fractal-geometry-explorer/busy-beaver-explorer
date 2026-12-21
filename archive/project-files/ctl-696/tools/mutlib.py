import re,random,sys
T="1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
tr={}
for i,g in enumerate(T.split('_')):
    for r in range(2):
        s=g[3*r:3*r+3]
        if s[0]!='-': tr[(i,r)]=(int(s[0]),1 if s[1]=='R' else -1,ord(s[2])-65)
P=re.compile(r'(?<=0)10(?:110)*0')
def epoch(s,st,maxsteps=10**7):
    tape=[0]*50+list(map(int,s))+[0]*50; p=50; lo=p; k=0
    while k<maxsteps:
        key=(st,tape[p])
        if key not in tr: return 'HALT',None
        a,d,ns=tr[key]; tape[p]=a; p+=d; st=ns; k+=1
        if p<lo: return ''.join(map(str,tape[p:])).rstrip('0'), st
    return 'TIMEOUT',None
def tok(s):
    i=0;out=[]
    while i<len(s)-1:
        for t in ('111','110','10','0'):
            if s.startswith(t,i): out.append(t); i+=len(t); break
        else: return None
    assert s[i:]=='1', s[i:]
    return out
