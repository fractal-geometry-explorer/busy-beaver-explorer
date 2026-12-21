exec(open('/home/user/w/tr.py').read())
def isB001(c):
    if c.state!=1 or c.left!=[Ctx('L')] or c.steps.is_zero(): return False
    r=canon(list(c.right))
    return r[:3]==[0,0,1] or (r[:2]==[0,0] and isinstance(r[2],Rep) and r[2].word[0]==1)
def carry_sym(P,Q):
    st=f"L {P} {Q} B> 001 R"
    c=Config.parse(st)
    try:
        run(m,c,isB001,max_moves=20000,rotate=True); r='ok'
    except Exception as e: r=type(e).__name__+' '+str(e)
    return st,r,c
import itertools
for P in ['01','0101','010101','(01)^p+1','(01)^p+2','(01)^p+3']:
  for Q in ['(111111)^i 111111','(111111)^i 11111111 11','(111111)^i 11111111','(111111)^i 11']:
    st,r,c=carry_sym(P,Q); print(st,'::',r,'::',c,'::',c.steps)
