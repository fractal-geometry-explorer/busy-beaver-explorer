exec(open('/home/user/w/tr.py').read())
from gm import groups, fmt
def front_events(start, K=30, maxm=200000):
    c=Config.parse(start); out=[]
    last=None
    for _ in range(maxm):
        if c.state==3 and len(c.right)==2 and isinstance(c.right[0],Rep):
            cells=''.join(str(x) for x in c.left[1:] if isinstance(x,int))
            key=(cells,str(c.right[0].n))
            if key!=last:
                out.append((str(c.steps),str(c.right[0].n),cells)); last=key
                if len(out)>=K: break
        x=try_cross(m,c)
        if x is None: step(m,c)
    return out
if __name__=='__main__':
    import sys
    for s,n,cells in front_events(sys.argv[1], int(sys.argv[2])):
        g=groups(cells+'0')  # D> sits after cells
        print(s,n,cells[-40:], fmt(g) if g else None)
