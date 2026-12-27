#!/usr/bin/env python3
"""What one pass does to a small word standing in a sea of 6s, in the two sea modes.

F = the pass crosses 6s as (B, 4 pending, next run whole), O = as (B, 4 pending, first 1 of the next run used).
Prints  mode word -> (exit mode, new word, 6s before, 6s after, last runs).  Uses run_pass of game.py.
"""
import os, sys
_K = sys.argv[1] if len(sys.argv) > 1 else '6'
_argv, sys.argv = sys.argv, ['game.py', _K]
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'game.py')).read().replace('\nmain()\n', '\n'))
sys.argv = _argv
print('---- defect table: mode word -> word mode   (F = full, O = offset; counts of leading/trailing 6s shown as shift)')
def norm_out(out):
    # strip leading and trailing 6s
    a=0
    while a<len(out) and out[a]==6: a+=1
    b=len(out)
    while b>a and out[b-1]==6: b-=1
    return a,out[a:b],len(out)-b
SEA=10
def apply(mode,word):
    st,p,e=('B',4,0) if mode=='F' else ('B',4,1)
    rest=[6]*SEA+list(word)+[6]*SEA+[1,1,1]
    out,rem=None,None
    try: out,rem,h=run_pass([6],st,p,e,rest,[])
    except NeedPick: return None
    # exit mode: offset if the pass stopped at the first terminator 1 (ate it)
    if len(rem)==2: m2='O'; body=out[:-1]   # last emitted = 4+... 
    elif len(rem)==0: m2='F'; body=out[:-4] if out[-3:]==[1,1,1] else out
    else: m2='?'+str(len(rem)); body=out
    a,w,b=norm_out(body)
    return m2,w,a,b,out[-5:]
import itertools
seen={}
todo=[(2,),(10,),(10,2),(2,10),(10,6,2),(2,6,10),(2,10,2),(10,2,10),(10,2,10,2),(2,10,2,10),(2,10,6),(10,2,6),(2,2),(10,10)]
done=set()
while todo:
    w=todo.pop(0)
    if w in done or len(done)>60: continue
    done.add(w)
    for mode in 'FO':
        r=apply(mode,w)
        print(mode,' '.join(map(str,w)),'->',r)
        if r and r[1] and tuple(r[1]) not in done and len(r[1])<=6: todo.append(tuple(r[1]))
