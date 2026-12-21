import sys
sys.path.insert(0, "/home/user/bbe/tools/py")
from bbtools.symtm import prove, ProofError, Config, run
from bbtools.machine import Machine
M = "1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA"
P = lambda b,k,c: f"0^inf 1111 0^{b} F> (111)^{k} 0 1^{c} 011 0^inf"
R = [
 ("inner0", P("b+2","0","c+2"), P("b+1","1","c")),
 ("innerS", P("b+2","k+1","c+2"), P("b+1","k+2","c")),
 ("zero0", P("0","0","c"), P("3","0","c+2")),
 ("zeroS", P("0","k+1","c"), P("3*k+6","0","c+2")),
 ("end0_0", P("b+2","0","0"), P("b","0","5")),
 ("end0_S", P("b+2","k+1","0"), P("b","0","3*k+8")),
]
for n,s,e in R:
    try:
        th,fin = prove(M,n,s,e,rotate=True,count_first=True,max_seg=40); print(n,"OK",fin)
    except ProofError as ex: print(n,"FAIL",ex)
