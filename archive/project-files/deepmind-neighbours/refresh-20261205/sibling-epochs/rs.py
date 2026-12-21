import sys
TMs=sys.argv[1]; MAX=int(sys.argv[2])
sys.argv=['acc.py',TMs,'0']
exec(open('/home/user/w/acc.py').read().split('lastn = -1')[0])
def sym(g):
    k=g.bit_length()
    if g<64: return str(g)
    c1=2**k-g; c0=g-2**(k-1)
    if c1<10**4: return f'2^{k}-{c1}'
    if c0<10**4: return f'2^{k-1}+{c0}'
    return f'~2^{k}'
def rle(R):
    out=[]
    for a,b in R[::-1]:
        if a==0: out.append(sym(b))
        else: out.append('|' if b==6 else f'[1^{b}]')
    return ' '.join(out)
macro=0; peak=0; lastn=0
while macro<MAX:
    macro+=1
    if s==2 and h==0:
        if try_jump():
            q=parse_rect(); n=len(q[0])+1
            if n>lastn and n>peak: pass
            if lastn==2 and n==3:
                print(macro,'RESTART R:',rle(R),flush=True)
            if n!=lastn:
                if lastn and n<lastn and lastn>=peak: print(macro,'  descent from n',lastn,'wall',sym(L[q[3]-1][1]) if False else '')
            lastn=n
            continue
    t=T[(s,h)]
    if t is None: print('HALT',macro); break
    w,d,nq=t
    if nq==s:
        src,dst=(R,L) if d==1 else (L,R)
        cnt=1
        if src and src[-1][0]==h: cnt+=src[-1][1]; src.pop()
        push(dst,w,cnt); h=pop1(src); continue
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
