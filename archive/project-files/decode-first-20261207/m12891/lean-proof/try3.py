import sys
sys.path.insert(0, "/home/user/bbe/tools/py")
from bbtools.symtm import prove, ProofError
M = "1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA"
R = [
 ("zeroS", "0^inf 1111 F> (111)^k+1 0 1^c 011 0^inf", "0^inf 1111 000000 (000)^k F> 0 1 1 1^c 011 0^inf"),
 ("one0", "0^inf 1111 0 F> 0 1^c+2 011 0^inf", None),
 ("oneS", "0^inf 1111 0 F> (111)^k+1 0 1^c+2 011 0^inf", None),
 ("e00", "0^inf 1111 0^b+2 F> 0 011 0^inf", None),
 ("e0S", "0^inf 1111 0^b+2 F> (111)^k+1 0 011 0^inf", None),
 ("e10", "0^inf 1111 0^b+2 F> 0 1 011 0^inf", None),
 ("e1S", "0^inf 1111 0^b+2 F> (111)^k+1 0 1 011 0^inf", None),
]
from bbtools.symtm import Config, run
from bbtools.machine import Machine
m=Machine.parse(M)
for n,s,e in R:
    if e:
        try: th,fin=prove(M,n,s,e,rotate=True,count_first=True,max_seg=40); print(n,"OK",fin)
        except ProofError as ex: print(n,"FAIL",ex)
    else:
        c=Config.parse(s); seen=[]
        def stop(x):
            if x.state==5 and len(seen)<40: seen.append(str(x))
            return False
        try: run(m,c,stop,max_moves=5000,rotate=True)
        except Exception as ex: print(n,type(ex).__name__,ex)
        print(n,"F-configs:",seen[-4:])
