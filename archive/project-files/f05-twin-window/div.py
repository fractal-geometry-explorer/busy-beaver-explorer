import sys,random
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py')
import rle, frames, gen_twins as g
def run(M,L,budget):
    s=rle.from_list(M,L)
    try:
        while s.steps<budget:
            if not s.try_cross(): s.step()
    except rle.Halt: return s.steps
    return None
random.seed(1)
B=float(sys.argv[1]); n=int(sys.argv[2])
for x,y in g.PAIRS:
    fx=frames.info(x)[1]; fy=frames.info(y)[1]
    hx=hy=both=div=0; ex=[]
    for _ in range(n):
        L=[random.randint(0,60) for _ in range(random.randint(1,5))]
        a=run(fx,L,B); b=run(fy,L,B)
        if a and b: both+=1
        elif a or b:
            div+=1
            if len(ex)<2: ex.append((L,a,b))
    print(x[-12:],y[-12:],'both halt',both,'one only',div,ex,flush=True)
