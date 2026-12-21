import sys
from macrorun import *
M='1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA'
m=Machine.parse(M)
def go(s, n=20000):
    c=Config.parse(s); hist=[]; evs=[]
    try:
        for it in range(n):
            if it>0 and at_left_end(c): break
            hist.append(repr(c))
            mm=try_macros(c)
            if mm: evs.append((mm[0].name, mm[0].lean[:150], repr(c)[:200]+"\n      -> "+repr(mm[1])[:200])); c=mm[1]; continue
            try: symtm.run(m,c,lambda _c:False,max_moves=1,rotate=True)
            except RuntimeError: pass
    except Exception as e: print('ERR',type(e).__name__,e)
    for e in evs: print('MAC',e[0],'|',e[2])
    print('LAST'); 
    for h in hist[-int(sys.argv[2]) if len(sys.argv)>2 else -3:]: print('  ',h[:220])
    print('END',c)
go(sys.argv[1])
