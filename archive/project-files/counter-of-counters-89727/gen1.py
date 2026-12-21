exec(open('/home/user/w/tr.py').read())
def carry_sym(s, pe=3, qe=1):
    ones='1'*(2*s+6*qe)
    st=f"L (01)^p+{pe} (111)^2*i {ones} B> 001 R"
    c=Config.parse(st); t=[]
    try:
        run(m,c,lambda c: c.state==1 and c.left==[Ctx('L')] and c.right[:3]==[0,0,1] and not c.steps.is_zero(),max_moves=20000,trace=t,rotate=True); r='ok'
    except Exception as e: r=type(e).__name__+' '+str(e)
    return st,r,c
for s in [0,1,2]:
    st,r,c=carry_sym(s); print(st,'::',r,'::',c,'::',c.steps)
