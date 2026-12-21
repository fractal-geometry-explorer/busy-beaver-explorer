import sys, re
from macro import *
def tk_of(s):
    m=re.findall(r't\^(\d+)|(D)|([01])', s); tk=[]
    for c,d,e in m:
        if c: tk.append(int(c))
        elif d: tk.extend(DTOK)
        else: tk.append(e)
    return tk
def go(s,k):
    S=Sim(); S.L=to_stack(tk_of(s)); S.q=4; S.d=1; r=0
    print(0,s)
    while r<k and not S.halted:
        S.step()
        if not S.R and S.d==1 and S.q==4:
            r+=1; print(r, fmt(parse(tokens(S.L))))
    if S.halted: print("HALT")
go(sys.argv[1], int(sys.argv[2]))
