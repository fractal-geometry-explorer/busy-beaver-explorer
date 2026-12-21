from macro import *
from gm import groups as pg, fmt
import sys, time
def frame_from_tmrun_line(cells):
    g=pg(cells)  # reading order, last is end
    e=g[-1][0]; gs=list(reversed(g[:-1]))
    return e,gs
def cs_from_bright(e,gs):
    Y=[Blank()] if e==1 else [0,1]*(e-1)+[Blank()]
    return gs,Y
def is_normal(Y):
    s=ystr(Y)
    return s=='_' or (s.endswith('_') and set(s[:-1])<=set('01') and s[:-1]==('01'*(len(s[:-1])//2)))
def run_macro(gs,Y,K,verbose=False):
    t0=time.time(); hist=[]
    for k in range(K):
        r=core(gs)
        if r[0]=='ok':
            gs=r[1]
            gs,Y,st=end_transition(gs,Y)
        elif r[0]=='overflow':
            _,pre,g=r
            ng,Y,st=overflow(pre,g,Y)
            gs=ng
            if verbose: print('OVERFLOW at pass',k,'->',fmt(list(reversed(gs))),ystr(Y)[:80])
        elif r[0]=='Eend':
            _,P,rr=r
            # E-turn adjacent to Y: local solve from <L (01)^P 111 E> Y>
            reading=gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
            ng,Y,st=local(reading,4,Y,ctxleft=len(rr)>2)
            gs=ng+rr[2:]
        else:
            print('STUCK',k,r); break
        hist.append((list(gs),ystr(Y)))
    return gs,Y,hist
if __name__=='__main__':
    pass
