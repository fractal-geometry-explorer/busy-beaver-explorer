import sys
TMs=sys.argv[1]; MAX=int(sys.argv[2]); THR=int(sys.argv[3])
sys.argv=['acc.py',TMs,'0']
exec(open('/tmp/ep/acc.py').read().split('lastn = -1')[0])
macro=0; seen={}
def rle(st): return ' '.join(f'{a}^{b}' if b<10**6 else f'{a}^BIG' for a,b in st)
while macro<MAX:
    macro+=1
    if s==2 and h==0 and try_jump(): continue
    t=T[(s,h)]; w,d,nq=t
    if s==0 and h==0 and R and R[-1][0]==0 and R[-1][1]>=THR and len(L)<=40:
        key=rle(L)
        if key not in seen: seen[key]=1; print(macro,'L:',key,'|| R:',rle(R[-6:]),flush=True)
    if nq==s:
        src,dst=(R,L) if d==1 else (L,R)
        c=1
        if src and src[-1][0]==h: c+=src[-1][1]; src.pop()
        push(dst,w,c); h=pop1(src); continue
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq
