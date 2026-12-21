import sys
TMs=sys.argv[1]; A0=int(sys.argv[2]); A1=int(sys.argv[3])
sys.argv=['acc.py',TMs,'0']
exec(open('/home/user/w/acc.py').read().split('lastn = -1')[0])
def c(x): return str(x) if x<10**6 else f'B{x.bit_length()}'
def rle(st): return ' '.join(f'{a}^{c(b)}' for a,b in st)
macro=0
while macro<A1:
    macro+=1
    if macro>=A0: print(macro,'ABCDEF'[s],h,'| L:',rle(L[-16:]),'| R:',rle(R[-4:][::-1]))
    if s==2 and h==0 and try_jump():
        if macro>=A0: print('   JUMP')
        continue
    t=T[(s,h)]; w,d,nq=t
    if nq==s:
        src,dst=(R,L) if d==1 else (L,R)
        cnt=1
        if src and src[-1][0]==h: cnt+=src[-1][1]; src.pop()
        push(dst,w,cnt); h=pop1(src); continue
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
