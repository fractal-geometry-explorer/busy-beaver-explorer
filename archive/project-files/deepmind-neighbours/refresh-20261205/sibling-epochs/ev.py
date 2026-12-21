import sys
TMs=sys.argv[1]; MAX=int(sys.argv[2])
sys.argv=['acc.py',TMs,'0']
exec(open('/home/user/w/acc.py').read().split('lastn = -1')[0])
def c(x): return str(x) if x<10**6 else f'B{x.bit_length()}'
def rle(st): return ' '.join(f'{a}^{c(b)}' for a,b in st)
macro=0; lastn=None
while macro<MAX:
    macro+=1
    if s==2 and h==0:
        p=parse_rect()
        if try_jump():
            q=parse_rect(); n=len(q[0])+1
            if n!=lastn:
                word,d0,tp,zi=q
                ds=''.join(NAME[x] for x in [d0]+word[::-1])
                print(macro,'n',n,'tp',tp,'dig',ds,'| L0:',rle(L[:zi]),'| R:',rle(R[::-1]),flush=True)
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
print('end',macro)
