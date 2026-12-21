import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, Rep, Ctx, STATES, tokens, canon
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
ZT={'Z0':"0 (001)^c+5 0 0 1 0",'Z1':"1 0 (010)^c+5 0 1 0 0 1 0"}
SIG={'T':('C','1 1 0 1 1 (011)^u'),'O':('C','1 1 0 1 1 0 1 1 (100)^u'),'Q':('C','1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 (100)^u'),
 'b1':('B','1 0 1 0 0 (100)^u+5'),'c1':('C','1 1 0 1 1 (011)^u+5'),'b2':('B','0 0 1 0 (010)^u+5'),'b3':('B','1 0 (100)^u+5')}
def explore(s):
    c=Config.parse(s); tr=[]
    try:
        run(M,c,lambda c:False,max_moves=200000,trace=tr,rotate=True)
    except TouchContext as e:
        return str(e),(tr[-1][2] if tr else c)
for k,(q,p) in SIG.items():
    for zt,z in ZT.items():
        r,c=explore(f"X {z} {q}> {p} R")
        print(f"{k:3} {zt}: {q}> {p} R\n      -> {STATES[c.state]}> {' '.join(map(str,c.right))}   [{c.steps}]")
for s in ["X A> (110)^c+6 1 1 R","X A> (110)^c+6 1 1 1 0 0 R","X A> (110)^a+1 1 1 (100)^b+2 R","X A> 1 1 (100)^b+2 R","X A> 1 1 1 1 1 1 1 1 (100)^b+4 R"]:
    r,c=explore(s); print(s,'\n      ->',r,c,c.steps)
