import sys, pickle, time
MAXM=int(float(sys.argv[1]))
src=open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/js.py').read()
sys.argv=['js.py','1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA','0']
exec(src.split('lastn = -1')[0])
seen={}; macro=0; t0=time.time(); halted=False
def rtok():
    if not R: return 'blank'
    x=R[-1]
    if x[0]==0:
        nx=R[-2] if len(R)>1 else None
        return ('Z',min(x[1],9) if x[1]<9 else ('big',x[1]%2), (nx[0],min(nx[1],10)) if nx else None)
    return ('one',x[1])
while macro<MAXM:
    macro+=1
    if s==2 and h==0:
        p=parse_rect()
        if p:
            word,d0,tp,zi=p
            key=(tp,tuple(word),d0,rtok())
            seen[key]=seen.get(key,0)+1
        if try_jump(): continue
    t=T[(s,h)]
    if t is None: print('halt'); halted=True; break
    w,d,nq=t
    if nq==s:
        a,b=(R,L) if d==1 else (L,R); cnt=1
        if a and a[-1][0]==h: cnt+=a[-1][1]; a.pop()
        push(b,w,cnt); h=pop1(a); continue
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
pickle.dump(seen,open('real_%s.pkl'%sys.argv[1] if False else 'real.pkl','wb'))
print('macros',macro,'keys',len(seen),'time',round(time.time()-t0))
