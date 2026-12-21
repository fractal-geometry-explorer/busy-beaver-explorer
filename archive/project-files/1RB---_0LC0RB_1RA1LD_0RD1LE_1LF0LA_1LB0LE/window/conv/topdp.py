# Worst-case crossing cost of a 17-token top, using the conversion automaton and the cost formula
# K <= sum_wsteps 2^{e_P(pos)} + sum_{P digits} 2^{e_P}  (+1)
# tokens of X in the top: D, d1 (digit with eff bit 1), d0 (eff 0); eff bits are free (bits of X and m arbitrary).
from functools import lru_cache
import sys
L=17
def step(g, t, eP):
    """widget state g before consuming token t at new position p with excess eP.
    returns (cost, new_g, emitted_is_digit)"""
    w={'000':3,'011':2,'110':1,'U':0}[g]
    cost=w*2.0**eP
    mode='S' if g in ('000','011') else 'U'
    if mode=='S':
        ng={'D':'110','d0':'U','d1':'000'}[t]; dig=True
    else:
        ng={'D':'U','d0':'U','d1':'011'}[t]; dig=False
    return cost, ng, dig
best={}
def solve(EX0, EP0, g0, withcap=True):
    @lru_cache(None)
    def f(i, eX, eP, g):
        if i==L:
            return 0.0 if eX==17 else float('-inf')
        res=float('-inf')
        for t in ('D','d0','d1'):
            neX=eX+(-1 if t=='D' else 1)
            if neX>17: continue
            c,ng,dig=step(g,t,eP)
            neP=eP+(1 if dig else -1)
            if dig and withcap: c+=2.0**eP
            r=f(i+1,neX,neP,ng)
            if r>float('-inf'): res=max(res,c+r)
        return res
    return f(0,EX0,EP0,g0)
if __name__=='__main__':
    for g0 in ('000','011','110','U'):
        row=[]
        for EX0 in range(0,18):
            row.append(solve(EX0,EX0,g0))
        print(g0, ['%d'%x if x>-1 else '-' for x in row])
