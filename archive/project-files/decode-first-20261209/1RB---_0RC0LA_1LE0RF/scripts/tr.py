import sys
M="1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD"
T={}
for i,s in enumerate(M.split('_')):
    for b in (0,1):
        t=s[3*b:3*b+3]
        T[(i,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def run(lo_ev,hi_ev):
    tape={};h=0;st=0;ev=0;lo=0;hi=0;k=0
    while True:
        b=tape.get(h,0)
        if st==5 and h==lo:
            ev+=1
            if ev>hi_ev: return
        if lo_ev<=ev:
            s=''.join(str(tape.get(p,0)) if p!=h else '[%s%d]'%("ABCDEF"[st],b) for p in range(lo,hi+1))
            print(k,s)
        tr=T[(st,b)]
        if tr is None: print('halt');return
        w,d,ns=tr; tape[h]=w; h+=d; st=ns; k+=1; lo=min(lo,h); hi=max(hi,h)
run(int(sys.argv[1]),int(sys.argv[2]))
