import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py')
import gen_twins as g, frames
def table(fa):  # frame-A table string -> dict
    t={}
    for i,s in enumerate(fa.split('_')):
        st='ABCDEF'[i]
        for b in (0,1):
            x=s[3*b:3*b+3]
            t[(st,b)]=None if x[2]=='-' else (int(x[0]),x[1],x[2])
    return t
def run(t,ctx,n):
    tape,pos,st=dict(ctx),0,'D'; out=[]
    for k in range(n):
        if pos not in tape: return out,('need',pos)
        x=t[(st,tape[pos])]
        if x is None: return out,('halt',k)
        w,d,s=x; tape[pos]=w; pos+=1 if d=='R' else -1; st=s
        out.append((frozenset(tape.items()),pos,st))
    return out,('max',n)
def explore(tx,ty,ctx,N,res,depth=0):
    ox,ex=run(tx,ctx,N); oy,ey=run(ty,ctx,N)
    sx={}
    for i,c in enumerate(ox): sx.setdefault(c,i)
    for j,c in enumerate(oy):
        if c in sx and c[2]!='F':
            res.append(('meet',dict(ctx),sx[c]+1,j+1)); return
    if ex[0]=='halt' and ey[0]=='halt': res.append(('bothhalt',dict(ctx))); return
    need=[e[1] for e in (ex,ey) if e[0]=='need']
    if need and len(ctx)<16:
        p=need[0]
        for b in (0,1):
            c=dict(ctx); c[p]=b; explore(tx,ty,c,N,res,depth+1)
        return
    res.append(('open',dict(ctx),ex,ey))
if __name__=='__main__':
    for x,y in g.PAIRS:
        fx=frames.info(x)[1]; fy=frames.info(y)[1]
        tx,ty=table(fx),table(fy)
        res=[]; explore(tx,ty,{0:1},int(sys.argv[1]) if len(sys.argv)>1 else 400,res)
        from collections import Counter
        print(x,y,fx[-6:],fy[-6:],fx.split('_')[3],fy.split('_')[3],Counter(r[0] for r in res))
        for r in res:
            if r[0]=='open': print('   open',sorted(r[1].items()),r[2],r[3])
