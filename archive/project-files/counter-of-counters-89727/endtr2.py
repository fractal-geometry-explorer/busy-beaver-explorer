exec(open("/home/user/w/endtr.py").read().split("if __name__=")[0])
import os
ZP=os.environ.get('ZP','00101001')
def norm(ycells):
    # ycells: concrete string; return (prefix, k) with ycells = prefix + ZP*k
    for i in range(len(ycells)+1):
        rest=ycells[i:]
        if len(rest)%8==0 and rest==ZP*(len(rest)//8):
            return ycells[:i], len(rest)//8
    return ycells,0
def run(prefix, k, steps, tail=''):
    for t in range(steps):
        Y=' '.join(prefix)+' '+' '.join(ZP*k)+' '+' '.join(tail)+' R'
        try: cells,r,st=endtr(Y)
        except Exception as e: print('ERR',type(e).__name__,str(e)[:80]); return
        yc=''.join(str(x) for x in r if isinstance(x,int))
        assert isinstance(r[-1],Ctx)
        if tail: 
            assert yc.endswith(tail); yc=yc[:-len(tail)]
        g=groups(cells) if cells else []
        prefix,k2=norm(yc)
        print(t,'groups+',g,'steps',st,'Y=',prefix,'Z^%d'%k2, '(consumed %d)'%(k-k2))
        k=k2
import sys
run(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4] if len(sys.argv)>4 else '')
