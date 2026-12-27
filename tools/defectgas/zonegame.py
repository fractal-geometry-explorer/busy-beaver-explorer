# zonegame: is the slow edge safe against anything the rest of the tape can do?
# State: the Z cells next to the outermost visited cell (edge on the left; mirror the machine for a right edge), exact.
# Adversary move: put the head on the zone's last cell in any state that moves toward the edge.  The machine then runs
# on zone + never-visited blanks until the head steps past the zone (zone = first Z visited cells, so it slides with the
# edge and the cells that slide out are forgotten).  Unsafe = some play reaches a halt.  With --edgeonly, a halt on a
# visited cell ends the play without counting (sound once the marked-blank closure shows such halts are unreachable).
# usage: zonegame.py MACHINE SIDE Z START_WORD [--edgeonly] [cap]
import sys
from coltree import parse
M=sys.argv[1];side=sys.argv[2];Z=int(sys.argv[3]);w0=sys.argv[4];eo='--edgeonly' in sys.argv
T=parse(M)
if side=='R': T={k:(None if v is None else (v[0],-v[1],v[2])) for k,v in T.items()}
CAP=200000
ent=sorted({v[2] for v in T.values() if v is not None and v[1]<0})
def play(w,s):
    t=dict(enumerate(w)); lo=0; p=len(w)-1
    for n in range(CAP):
        r=t.get(p)
        tr=T[(s,0 if r is None else int(r))]
        if tr is None: return ('haltE' if r is None else 'haltV',None,None)
        t[p]=str(tr[0]); p+=tr[1]; s=tr[2]
        if p<lo: lo=p
        if p>=lo+Z or p not in t and p>lo: # past the zone (or past a short start word)
            return ('exit',s,''.join(t.get(i,'?') for i in range(lo,lo+Z)))
    return ('cap',None,None)
seen={w0};todo=[w0];par={};bad=None;caps=0;hv=0
while todo and not bad:
    w=todo.pop()
    for s in ent:
        if '?' in w: raise SystemExit('start word shorter than zone after play; give Z cells')
        k,s2,w2=play(w,s)
        if k=='haltE' or (k=='haltV' and not eo): bad=(w,s,k);break
        if k=='haltV': hv+=1;continue
        if k=='cap': caps+=1;continue
        if w2 not in seen: seen.add(w2);par[w2]=(w,s);todo.append(w2)
    if len(seen)>3000000: print('limit');break
print('Z=%d start %s: %d zone words, %s, %d capped plays, %d visited-cell halts pruned'%(Z,w0,len(seen),'UNSAFE' if bad else 'SAFE (closed)',caps,hv))
if bad:
    w,s,k=bad;path=[(w,s,k)]
    while w in par: w,s=par[w];path.append((w,s,''))
    for w,s,k in reversed(path[-40:]): print('  ',w,'enter',s,k)
