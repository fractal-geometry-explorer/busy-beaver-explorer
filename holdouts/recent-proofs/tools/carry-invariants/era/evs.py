import os, sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py'))
import sys
from wordchain import ptab, Sim, tape_left, tape_right, parse_words, show
M='1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---'
def evs(n,nw,w,maxev=40):
    s=Sim(ptab(M),1<<16); s.load(tape_left(n,nw),tape_right(w)); out=[]; tot=0
    for _ in range(maxev):
        e,k=s.run_to_event(10**6); tot+=k
        if e=='HALT': out.append('HALT after %d more steps'%k); break
        if e is None: out.append('none'); break
        ww=parse_words(e[2])
        out.append('%6d  %s'%(tot, show(e[0],e[1],ww) if ww else 'N=%d(%d) [no layout] %s'%(e[0],e[1],e[2])))
    return out
if __name__=='__main__':
    for l in evs(int(sys.argv[1]),int(sys.argv[2]),eval(sys.argv[3]),int(sys.argv[4]) if len(sys.argv)>4 else 40): print(l)
