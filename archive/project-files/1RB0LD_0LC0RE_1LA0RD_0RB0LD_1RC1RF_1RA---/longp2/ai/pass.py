import sys; sys.path.insert(0,'/tmp/w/ai3')
from ai3 import *
def run_local(w,c):
    """head enters word w (tuple) from the right in state c; returns ('L', state, w') when it leaves left, ('R', state, w') right"""
    cl=list(w); pos=len(cl)-1; q=c; n=0
    while 0<=pos<len(cl) and n<1000:
        tr=T[(q,cl[pos])]
        if tr is None: return ('H',None,None)
        cl[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1
    return ('L' if pos<0 else 'R', q, tuple(cl))
def resume(w,a):
    cl=list(w); pos=0; q=a; n=0
    while 0<=pos<len(cl) and n<1000:
        tr=T[(q,cl[pos])]
        if tr is None: return ('H',None,None)
        cl[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1
    return ('L' if pos<0 else 'R', q, tuple(cl))
words=set()
for r,(encs,ty,nx) in ROWS.items():
    for e in encs: words.add(tw(e))
for w in sorted(words,key=lambda x:(len(x),x)):
    row=[]
    for c in 'ACD':
        d,q,w1=run_local(w,c)
        if d=='R': row.append('%s->%s'%(c,q)); continue
        if d=='H': row.append('%s:HALT'%c); continue
        sub=[]
        for a in 'ABCDEF':
            d2,q2,w2=resume(w1,a)
            sub.append('%s%s%s'%(a,q2 if d2=='R' else ('<'+(q2 or 'H')),'' if w2==w else '*'))
        row.append('%s=>%s[%s]'%(c,q,' '.join(sub)))
    print(''.join(map(str,w)),' | '.join(row))
