import sys
sys.path.insert(0, "/home/user/bbe/tools/py")
from bbtools.symtm import prove, ProofError
M = "1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA"
P = lambda b,k,c: f"0^inf 1111 0^{b} F> (111)^{k} 0 1^{c} 011 0^inf"
R = [
 ("inner", P("b+2","k","c+2"), P("b+1","k+1","c")),
 ("zero", P("0","k","c"), P("3*k+3","0","c+2")),
 ("one", P("1","k","c+2"), P("0","k+1","c")),
 ("end0", P("b+2","k","0"), P("b","0","3*k+5")),
 ("end1", P("b+2","k","1"), P("b","0","3*k+8")),
 ("blank", "0^inf A> 0^inf", P("4","0","11")),
]
for n,s,e in R:
    try:
        th,fin = prove(M,n,s,e,rotate=True,count_first=True,max_seg=40); print(n,"OK",fin)
    except ProofError as ex: print(n,"FAIL",ex)
