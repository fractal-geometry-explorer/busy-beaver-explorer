import sys,random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py')
sys.path.insert(0,'/tmp/tw')
import rle, frames, gen_twins as g
from tree import table, run as trun
from collections import Counter
K=40
def contexts(M,L,budget,out):
    s=rle.from_list(M,L)
    try:
        while s.steps<budget:
            if not s.try_cross():
                q0=s.q; s.step()
                if s.q==5 and q0!=5:
                    l,r=rle.near(s,K); l=l.rjust(K,'0'); r=r.ljust(K,'0')
                    ctx={}
                    for i,ch in enumerate(reversed(l)): ctx[-2-i]=int(ch)
                    ctx[-1]=int(r[0]); ctx[0]=1
                    for i,ch in enumerate(r[2:]): ctx[1+i]=int(ch)
                    out.append(ctx)
    except rle.Halt: pass
def classify(tx,ty,ctx,N=60000):
    ox,ex=trun(tx,ctx,N); oy,ey=trun(ty,ctx,N)
    sx={}
    for i,c in enumerate(ox): sx.setdefault(c,i)
    for j,c in enumerate(oy):
        if c in sx and c[2]!='F': return 'meet'
    if ex[0]=='halt' and ey[0]=='halt': return 'bothhalt'
    return 'open:%s/%s'%(ex[0],ey[0])
if __name__=='__main__':
    random.seed(int(sys.argv[3]))
    for x,y in g.PAIRS:
        fx=frames.info(x)[1]; fy=frames.info(y)[1]; tx,ty=table(fx),table(fy)
        cs=[]
        for _ in range(int(sys.argv[2])):
            L=[random.randint(0,60) for _ in range(random.randint(1,5))]
            contexts(fx,L,float(sys.argv[1]),cs)
        c=Counter(); ex={}
        for ctx in cs:
            k=classify(tx,ty,ctx); c[k]+=1
            if k.startswith('open') and k not in ex:
                ex[k]=''.join(str(ctx[i]) for i in range(-12,8))
        print(x[-12:],y[-12:],len(cs),dict(c),ex,flush=True)
