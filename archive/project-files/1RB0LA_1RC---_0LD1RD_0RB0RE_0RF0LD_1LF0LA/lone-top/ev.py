import sys
TMs='1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA'
MAX=int(float(sys.argv[1]))
sys.argv=['j',TMs,'0']
exec(open('jumpsim.py').read().split('lastn = -1')[0])
def short(g):
    if g < 64: return str(g)
    k=g.bit_length()
    if 2**k-g<10**4: return f'2^{k}-{2**k-g}'
    if g-2**(k-1)<10**4: return f'2^{k-1}+{g-2**(k-1)}'
    return f'~2^{k}'
def rw(n=6):
    out=[]
    for a,b in R[::-1][:n]:
        out.append(short(b) if a==0 else f'1^{b}')
    return ' '.join(out)
macro=0
while macro<MAX:
    macro+=1
    if s==2 and h==0:
        before=parse_rect()
        if try_jump():
            word,d0,tp,zi=parse_rect()
            ds=''.join(NAME[d] for d in [d0]+word[::-1])
            bw,bd0,_,_=before
            bs=''.join(NAME[d] for d in [bd0]+bw[::-1])
            print(macro,'JUMP',bs,'->',ds,'| R:',rw(),flush=True)
            continue
    t=T[(s,h)]
    if t is None: print('HALT');break
    w,d,nq=t
    if nq==s:
        a,b=(R,L) if d==1 else (L,R)
        cnt=1
        if a and a[-1][0]==h: cnt+=a[-1][1]; a.pop()
        push(b,w,cnt); h=pop1(a); continue
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
