import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py'); sys.path.insert(0,'/tmp/tw')
import frames, gen_twins as g
from tree import table
def init(L):
    t=[0]
    for b in L: t+= [1,0]*b+[1]
    return t
def sim(t,L,N,start_snap=0):
    tape=dict(enumerate(init(L))); pos=0; st='A'; out={}
    for k in range(N):
        if k%1==0 and k>=start_snap and st=='A':
            key=(pos,st,tuple(sorted((p,v) for p,v in tape.items() if v)))
            out.setdefault(key,k)
        a=t[(st,tape.get(pos,0))]
        if a is None: return out,k
        w,d,st=a; tape[pos]=w; pos+=1 if d=='R' else -1
    return out,None
pi=int(sys.argv[1]); L=eval(sys.argv[2]); N=int(sys.argv[3])
x,y=g.PAIRS[pi]
ox,hx=sim(table(frames.info(x)[1]),L,N); oy,hy=sim(table(frames.info(y)[1]),L,N)
print('halts',hx,hy)
common=[(ox[k],oy[k]) for k in ox if k in oy]
common.sort()
print('common A-configs',len(common),'last',common[-3:] if common else None, 'X configs',len(ox))
