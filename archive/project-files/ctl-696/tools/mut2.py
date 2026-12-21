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
L=[l.split() for l in open('/tmp/claude-0/w/lo1.txt')]
random.seed(int(sys.argv[1])); mode=sys.argv[2]
res={'HALT':0,'P':0,'ok':0,'TIMEOUT':0}
for trial in range(int(sys.argv[3])):
    f=random.choice(L[100:]); s=f[3]; st=ord(f[1])-65
    # tokens after the head cell: keep first 3 cells and last K cells, randomize a middle stretch of tokens
    n=len(s); K=int(sys.argv[4])
    mid=s[3:n-K]
    # cut mid at token boundaries: find positions of '0' preceded by '1'
    pool=['111','110','111','110','0','10'] if mode=='def' else ['111','110']
    cur=s[:3]
    while len(cur)-3<len(mid):
        for _ in range(20):
            t=random.choice(pool)
            if not P.search(cur[-300:]+t): break
        else: t='111'
        cur+=t
    new=cur[3:]
    # ensure join boundaries end with 0 so following content aligned: append '0' if needed
    if not new.endswith('0'): new+='0'
    cand=s[:3]+new+s[n-K:]
    if P.search(cand): continue
    r,_=epoch(cand,st)
    if r=='HALT': res['HALT']+=1; print("HALT example", cand[:60],'...',cand[-K-20:]); 
    elif r=='TIMEOUT': res['TIMEOUT']+=1
    elif P.search(r): res['P']+=1
    else: res['ok']+=1
print(res)
