exec(open('/home/user/w/fam.py').read().split("if __name__")[0])
from gm import groups
def cs_stop(c):
    if c.state!=1 or c.steps.is_zero(): return False
    if not (isinstance(c.left[0],Ctx) and all(isinstance(x,int) for x in c.left[1:])): return False
    r=canon(list(c.right))
    if not (len(r)>=3 and r[:3]==[0,0,1]): return False
    cells=''.join(map(str,c.left[1:]))
    if cells=='': return True
    g=groups(cells)
    return cells.startswith('01') and len(cells)%2==0 and g is not None and all(p>=1 and q>=1 for p,q in g)
def endtr(Y, mm=5000):
    c=Config.parse("L 010 C> "+Y)
    S.run(m,c,cs_stop,max_moves=mm,rotate=True)
    cells=''.join(map(str,c.left[1:]))
    r=canon(list(c.right))[3:]
    return cells, r, c.steps
def ystr(r):
    out=[]
    for x in r:
        if isinstance(x,int): out.append(str(x))
        elif isinstance(x,Rep): out.append('(%s)^%s'%(''.join(map(str,x.word)),x.n))
        elif isinstance(x,Ctx): out.append(x.name)
        else: out.append('0^inf')
    return ' '.join(out)
if __name__=='__main__':
    Y=sys.argv[1]
    for k in range(int(sys.argv[2])):
        try: cells,r,st=endtr(Y)
        except Exception as e: print('ERR',type(e).__name__,e); break
        g=groups(cells) if cells else []
        print(k, 'new groups', g, 'steps', st, ' Y=', ystr(r)[:120])
        Y=ystr(r)
