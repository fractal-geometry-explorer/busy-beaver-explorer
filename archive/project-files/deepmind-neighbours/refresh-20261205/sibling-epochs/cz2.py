import sys
TMs=sys.argv[1]; MAX=int(sys.argv[2])
sys.argv=['acc.py',TMs,'0']
exec(open('/home/user/w/acc.py').read().split('lastn = -1')[0])
def c(x): return str(x) if x<10**6 else f'B{x.bit_length()}'
def rle(st): return ' '.join(f'{a}^{c(b)}' for a,b in st)
macro=0; hist={}; seen={}; restarts=0
KNOWN={'1^3 0^1 1^2 0^1 1^1','1^3 0^1 1^3 0^1 1^3 0^1 1^2 0^1 1^2 0^1 1^2 0^1 1^1'}
while macro<MAX:
    macro+=1
    if s==2 and h==0 and try_jump(): continue
    t=T[(s,h)]
    if t is None: print('HALT',macro,flush=True); break
    if s==2 and h==1:
        if not R: za=None
        elif R[-1][0]==0: za=R[-1][1] if len(R)>1 else None
        else: za=0
        hist[za if (za is None or za<8) else '8+']=hist.get(za if (za is None or za<8) else '8+',0)+1
        if za is not None and za>=1:
            key=(za,rle(L) if len(L)<20 else 'BIG')
            if (za<=8 and key[1] not in KNOWN) or len(L)>=20:
                print(macro,'UNUSUAL C>1 za',za,'| L:',rle(L[-14:]),'| R:',rle(R[-5:][::-1]),flush=True)
            seen[key]=seen.get(key,0)+1
    w,d,nq=t
    if nq==s:
        src,dst=(R,L) if d==1 else (L,R)
        cnt=1
        if src and src[-1][0]==h: cnt+=src[-1][1]; src.pop()
        push(dst,w,cnt); h=pop1(src); continue
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
print('end',macro,'hist',hist); print('nearmiss kinds',seen)
