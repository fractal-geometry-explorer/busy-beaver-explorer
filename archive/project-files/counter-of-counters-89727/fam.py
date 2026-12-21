exec(open('/home/user/w/gen.py').read())
B,C,D,E=1,2,3,4
def rightR(c): return len(c.right)==1 and isinstance(c.right[0],Ctx)
def rightBlank(c): return len(c.right)==1 and isinstance(c.right[0],Blank)
FAM=[
 ('carryA',"L (01)^p+1 (111111)^i 111111 B> 001 R", at_iface(B,1,[0,0])),
 ('carryB',"L (01)^p+1 (111111)^i 11111111 11 B> 001 R", at_iface(B,1,[0,0])),
 ('carryW',"L (01)^p+1 1111 B> 001 R", at_iface(B,1,[0,0])),
 ('turnC',"L (01)^p+2 (111111)^i 11111111 B> 001 R", lambda c: c.state==C and rightR(c)),
 ('turnE',"L (01)^p+2 11 B> 001 R", lambda c: c.state==E and rightR(c)),
 ('retA',"L 010 C> (01)^p+1 (010010)^i+1 R", lambda c: c.state==C and rightR(c)),
 ('retB',"L 010 C> (01)^p+1 0 (010010)^i 010 R", lambda c: c.state==C and rightR(c)),
 ('mergeA',"L 111 E> (01)^p+1 (010010)^i+1 R", lambda c: c.state==C and rightR(c)),
 ('mergeB',"L 111 E> (01)^p+1 0 (010010)^i 010 R", lambda c: c.state==C and rightR(c)),
 ('start1',"L 01 B> 0^inf", at_iface(B,1,[0,0])),
 ('startP',"L (01)^p+2 B> 0^inf", at_iface(B,1,[0,0])),
 ('fin1',"L 010 C> 0^inf", lambda c: c.state==B and rightBlank(c)),
 ('finP',"L 010 C> (01)^p+1 0^inf", lambda c: c.state==B and rightBlank(c)),
 ('mergeEnd1',"L 111 E> 0^inf", lambda c: c.state==B and rightBlank(c)),
 ('mergeEndP',"L 111 E> (01)^p+1 0^inf", lambda c: c.state==B and rightBlank(c)),
 ('bounce',"0^inf B> 001 R", lambda c: c.state==E and rightR(c)),
]
if __name__=='__main__':
  for name,st,stop in FAM:
    c=Config.parse(st)
    try:
        S.run(m,c,lambda c:(not c.steps.is_zero()) and stop(c),max_moves=20000,rotate=True); r='ok'
    except Exception as e: r=type(e).__name__+' '+str(e)[:60]
    print(f"{name:10s} {st:45s} => {c}   [{c.steps}] {r}")
