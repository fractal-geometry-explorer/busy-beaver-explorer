import re, sys
s=open('/tmp/dump.out').read()
s=s[s.index('= [(')+2:]
s=s[:s.rindex(']')+1]
s=s.replace('BB62.S1','1').replace('BB62.S0','0').replace('%N','')
s=re.sub(r'RAW BB62\.(\w) TM\.(\w)',r"('RAW','\1','\2')",s)
s=re.sub(r'\b(VA|VB|VC|MR|ML|MJ)\b',r"'\1'",s)
s=re.sub(r'SW_raw \[([^\]]*)\]',r"('raw',[\1])",s)
s=re.sub(r'SW_(D|S|PL) (\d+)',r"('\1',\2)",s)
s=s.replace('{|','{').replace('|}','}')
s=re.sub(r'(r_raw|d_front|d_back|r_tail) :=',r"'\1':",s)
s=s.replace(';',',')
data=eval(s)
print('states',len(data))
def D(n): return [1]+[1,1]*n+[0,0]
def S(n): return [1]+[0,1]*(1+n)
def PL(n): return [1,0]*(n+4)+[1,1]*n+S(0)+S(0)
def word(w):
    t,a=w
    return a if t=='raw' else {'D':D,'S':S,'PL':PL}[t](a)
def runs(xs): return [x for w,k in xs for x in word(w)*k]
def rt(r):
    out=runs(r['r_raw'])
    for n,k in r['d_front']: out+=D(n)*k
    for n,k in reversed(r['d_back']): out+=D(n)*k
    out+=runs(r['r_tail'])
    return out
def conf(m,L,R):
    if isinstance(m,tuple):
        _,q,d=m
        return (q, L, R, d=='R')
    pre={'VA':('E',[1],True),'VB':('B',[1],False),'VC':('C',[1],False),'MR':('E',[1,0,1,0,0],True),'ML':('B',[1,1],False),'MJ':('C',[1,1,0,0],False)}[m]
    return (pre[0], L, pre[1]+R, pre[2])
def canon(q,L,R,onR):
    L=L+[0]*3; R=R+[0]*3
    # tape: reversed L then R ; head index
    tape=list(reversed(L))+R; h=len(L) if onR else len(L)-1
    # strip zeros
    i=0
    while i<len(tape) and tape[i]==0 and i<h: i+=1
    j=len(tape)
    while j>0 and tape[j-1]==0 and j-1>h: j-=1
    return (q,h-i,bytes(tape[i:j]))
targets=[canon(*conf(m,runs(L),rt(R))) for m,L,R in data]
OS={('A',0):(1,-1,'B'),('A',1):(1,1,'D'),('B',0):(1,-1,'C'),('B',1):(0,1,'A'),('C',0):(0,-1,'D'),('C',1):(1,-1,'B'),('D',0):(1,-1,'E'),('D',1):(0,-1,'F'),('E',0):(0,1,'A'),('E',1):(1,1,'E'),('F',0):None,('F',1):(0,-1,'A')}
N=8000; tape=bytearray(2*N); h=N; q='A'; lo=hi=N
k=0; steps=0
def cur():
    i=lo; j=hi+1
    while i<h and tape[i]==0: i+=1
    while j-1>h and tape[j-1]==0: j-=1
    return (q,h-i,bytes(tape[i:j]))
while k<len(targets) and steps<50_000_000:
    while k<len(targets) and cur()==targets[k]: k+=1
    if k>=len(targets): break
    tr=OS[(q,tape[h])]
    if tr is None: print('HALT'); break
    tape[h]=tr[0]; h+=tr[1]; q=tr[2]; lo=min(lo,h); hi=max(hi,h); steps+=1
print('matched',k,'of',len(targets),'direct steps',steps)
