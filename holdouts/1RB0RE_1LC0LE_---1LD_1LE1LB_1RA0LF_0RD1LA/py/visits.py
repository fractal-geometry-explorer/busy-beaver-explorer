"""visits.py SECONDS [plain]: the accelerated run (ws.Sim + cyc.Acc, exact integers) from blank tape; prints the macro
configurations with the head in A within 12 cells of the left end, as 'steps Lbits A> Rtokens' (k = word 1^k 0,
k^m = m copies).  Cycle jumps skip some of them; with 'plain' no jumps."""
import sys,time
from cyc import *
sys.set_int_max_str_digits(0)
M="1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA"
def lbits(L):
    """the cells left of the head, far end first"""
    out=[]
    for l,m in L: out.append(('0'+'1'*l)*m)
    return ''.join(out)  # far-left first (bottom of stack first)
def run(TL,plain,out):
    a=Sim(M); ac=Acc(a); t0=time.time()
    stepf=a.step if plain else ac.step
    while stepf():
        if a.st==0 and a.d==1 and sum((l+1)*m for l,m in a.L)<=12:
            out(a.steps, lbits(a.L), ' '.join(str(l) if m==1 else f"{l}^{m}" for l,m in reversed(a.R)))
        if a.nmacro%1000==0 and time.time()-t0>TL: break
    return a
if __name__=='__main__':
    run(float(sys.argv[1]),len(sys.argv)>2,lambda s,l,r: print(s,l,'A>',r))
