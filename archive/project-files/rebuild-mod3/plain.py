import sys, itertools
M="1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB"
T={}
for i,s in enumerate(M.split('_')):
    for r in (0,1):
        t=s[3*r:3*r+3]; T[(i,r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def rle(s): return ' '.join('%s%d'%(k,len(list(g))) for k,g in itertools.groupby(s))
N=20000; tape=bytearray(2*N); h=N; q=0; t=0
t0=float(sys.argv[1]); t1=float(sys.argv[2]); hi=h
while t<t1:
    r=tape[h]; w,d,nq=T[(q,r)]; tape[h]=w; h+=d; q=nq; t+=1
    if h>hi: hi=h
    if t>=t0 and d==1 and tape[h]==1 and tape[h-1]==0 and q in (3,4):
        p=h
        while tape[p]: p+=1
        if p>=hi-1 and not any(tape[p:p+5]):
            lo=next(i for i in range(len(tape)) if tape[i]); 
            print(t,'DE'[q-3],p-h, '|', rle(''.join(map(str,tape[max(lo,h-150):p]))))
