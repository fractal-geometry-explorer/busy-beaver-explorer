import sys
TMs=sys.argv[1]; A0=int(sys.argv[2]); A1=int(sys.argv[3])
sys.argv=['acc.py',TMs,'0']
exec(open('/tmp/ep/acc.py').read().split('lastn = -1')[0])
def c(x): return str(x) if x<10**5 else f'B{x.bit_length()}'
def rle(st): return ' '.join(f'{a}^{c(b)}' for a,b in st)
macro=0
while macro<A1:
    macro+=1
    if s==2 and h==0:
        p=parse_rect() if macro>=A0 else None
        if try_jump():
            if p:
                word,d0,tp,zi=p; q=parse_rect()
                print(macro,'JUMP tp',tp,'from',''.join(NAME[x] for x in word)+'|'+NAME[d0],'to n',len(q[0])+1,'| l0:',rle(L[:q[3]-1][-8:]),'| wall',c(L[q[3]-1][1]) if q[3]>=1 else '-', '| R:',rle(R[-6:]))
            continue
    t=T[(s,h)]; w,d,nq=t
    if nq==s:
        src,dst=(R,L) if d==1 else (L,R)
        cnt=1
        if src and src[-1][0]==h: cnt+=src[-1][1]; src.pop()
        if cnt>300 and macro>=A0: print(macro,'CROSS',chr(65+s),h,'->',w,'R' if d==1 else 'L',c(cnt))
        push(dst,w,cnt); h=pop1(src); continue
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
