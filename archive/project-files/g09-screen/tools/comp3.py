import sys
src=open('/tmp/claude-0/g09/screen/comp2.py').read().split('for line in sys.stdin')[0]
exec(src)
for line in sys.stdin:
    f=line.split()
    out,raw=compress(f[4])
    L=len(f[4])
    big=[(len(w)*k,len(w),k) for w,k in out if len(w)*k>=max(300,L//100)]
    nbig=len(big); cb=sum(b[0] for b in big)
    ntok=raw+sum(1 for w,k in out if k>1)
    print(f[0],'t='+f[1],'len=%d tokens=%d bigblocks(>=1%%)=%d cells_outside_big=%d (%.1f%%)'%(L,ntok,nbig,L-cb,100*(L-cb)/L),sorted(big,reverse=True)[:8],flush=True)
