import sys
TMs=sys.argv[1]; MAX=int(sys.argv[2])
sys.argv=['acc.py',TMs,'0']
exec(open('/home/user/w/acc.py').read().split('lastn = -1')[0])
macro=0; sig={}; nj=0; ex={}
while macro<MAX:
    macro+=1
    if s==2 and h==0:
        if try_jump():
            nj+=1
            # zeros to the next 1, counting head cell
            if h==1: zl=0
            elif not R: zl=None
            elif R[-1][0]==0: zl=1+R[-1][1] if len(R)>1 else None
            else: zl=1
            if zl is not None and zl<40:
                q=parse_rect(); word,d0,tp,zi=q
                k=(zl, NAME[d0], ''.join(NAME[x] for x in word[-2:]))
                sig[k]=sig.get(k,0)+1
                if k not in ex: ex[k]=macro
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
print('jumps',nj)
for k in sorted(sig, key=lambda k:(k[0],k)): print(k, sig[k], 'first macro', ex[k])
