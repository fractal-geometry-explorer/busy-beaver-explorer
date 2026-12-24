"""Follow the second counter with the jump simulator.

  python3 g2run.py WALL_SECONDS LOGFILE

Starts from start.txt (the left part of the tape at one trip of the second
counter, about 3*10^19 steps in; the head sits right of it on blank tape).
Each log line: jump number, live levels, trips since the start, size of the
stock w^n, and the live part of the tape (cut when long)."""
import sys,re,os
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here)
from trip import *
import levels,jump3
start=open(os.path.join(here,'start.txt')).read().strip()
s=Sim(); load(s,parse(start),[('1',1)],0,0)
log=open(sys.argv[2],'w')
class L:
    def write(self,t):
        if t.startswith('jump'):
            p=t.split(' ',6); body=p[6]
            w=re.findall(r'w\^(\d+)',body)[-1]
            i=body.rindex(' w^'); live=body[i:]
            log.write(f'{p[1]} lv {p[3]} trips {p[5]} w {w} live: {live[:400] if len(live)<3000 else live[:300]+" ... "+live[-200:]}\n')
        elif t.strip(): log.write(t[:3000]+'\n')
    def flush(self): log.flush()
jump3.run(s,L(),wall=float(sys.argv[1]))
