import sys; sys.path.insert(0,'.')
from groups_lean import *
from group_pass import groups as pg, fmt
def cv(p,q):
    t='01'*p
    if q%3==0: t+='010010'*(q//3)
    else: t+='0'+'010010'*(q//3)+'010'
    return t
def stop(c):
    if c.state!=B or c.steps.is_zero(): return False
    r=c.right; l=c.left
    return len(r)>=3 and all(isinstance(x,int) for x in r[:3]) and r[:3]==[0,0,1] and len(l)>=3 and l[-2:]==[1,1]
def sp(s): return ' '.join(s)
def run(st):
    c=Config.parse(st)
    try:
        S.run(m,c,stop,max_moves=200000,rotate=True)
    except Exception as e: return 'EXC %s %s'%(type(e).__name__,e)
    l=''.join(str(x) for x in c.left[1:]); r=''.join(str(x) if isinstance(x,int) else '' for x in c.right[:-1])
    return l, r, c.steps
states=['01010100010','01010100101010010','0010010','00010','01010100010010010','0101010010010','0101010100010','00101010010','0010010010010','001010010']
olds=[(2,2),(2,3),(2,5),(3,3),(3,5),(4,3)]
import itertools
for s in states:
  for g in olds:
    tok=cv(*g)
    res=run('L 010 C> %s %s R'%(s,tok))
    if isinstance(res,str): print('RA',s,g,res); continue
    l,r,n=res
    rr=r[3:]
    if rr.endswith(tok): rest='[g kept]'; sp_=rr[:-len(tok)]
    else: rest='[g eaten]'; sp_=rr
    print('RA',s,fmt([g]),'-> left',fmt(pg(l)) if pg(l) else l,'| right 001',sp_,rest,n)
print('---- h1 windows')
def gstr(g): return '01'*g[0]+'11'*g[1]
for s in ['00010','00101010010','001010010']:
  for w in [(2,1),(2,2),(2,3),(3,5),(3,2),(4,1),(5,1),(2,5)]:
    res=run('L %s 010 C> %s 01010010 R'%(gstr(w),s))
    if isinstance(res,str): print(s,fmt([w]),res); continue
    l,r,n=res; print(s,'nearest',fmt([w]),'-> left',fmt(pg(l)) if pg(l) else l,'| right 001',r[3:],n)
