import sys, pickle, time
MAXM=int(float(sys.argv[1]))
src=open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/js.py').read()
sys.argv=['js.py','1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA','0']
exec(src.split('lastn = -1')[0])
N={-1:'m',0:'0',1:'1',2:'2',3:'3'}
macro=0; out=[]; lastR=None
while macro<MAXM:
    macro+=1
    if s==2 and h==0:
        p=parse_rect()
        if p:
            word,d0,tp,zi=p
            if R and R[-1][0]==0:
                key=(len(R), R[-1][1])
                if key!=lastR:
                    # new gap start (first time we see this R-length / count combination)
                    nx=R[-2] if len(R)>1 else None
                    out.append((macro,''.join(N[x] for x in word)+'|'+N[d0], wv(list(word)+[d0]), R[-1][1], tuple(nx) if nx else None, len(R)))
                lastR=key
        if try_jump(): continue
    t=T[(s,h)]
    if t is None: print('halt'); break
    w,d,nq=t
    if nq==s:
        a,b=(R,L) if d==1 else (L,R); cnt=1
        if a and a[-1][0]==h: cnt+=a[-1][1]; a.pop()
        push(b,w,cnt); h=pop1(a); continue
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
pickle.dump(out,open('gaps.pkl','wb'))
print(len(out))
