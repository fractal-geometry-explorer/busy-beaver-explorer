"""The rule of a return on 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- (mirrored, renamed, from B).

A *return*: a carry leaves the last word R, and the run comes back to the same event cell. Rule tested here: the
return is the event with the carry out of R dropped (`drop_event`: Z empty, one unit into item 0, a unit is three
increments of Q, each wrap of Q three increments of P, each wrap of P a unit into the next item, and a unit past the
last item is lost), and the left words get one increment (`linc`). The script follows STAGES stages and compares the
next reading in the layout after each carry out with that prediction, item by item, and cell by cell up to the last
item.

usage: ST=STAGES python3 holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/py/mreturn_rule.py
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.argv=[sys.argv[0],'check']
import mstagechange
import stage_law as L
from wordchain import ptab
from stage_change import val
def inc(w):
    w=list(w); 
    for i in range(len(w)):
        if w[i]==0: w[i]=1; return w,False
        w[i]=0
    return w,True
def drop_event(its):
    its=[[list(q),list(p)] for q,p in its]
    def unit(k):
        if k>=len(its): return
        for _ in range(3):
            its[k][0],c=inc(its[k][0])
            if c:
                for _ in range(3):
                    its[k][1],c2=inc(its[k][1])
                    if c2: unit(k+1)
    unit(0)
    return its
tr=ptab(L.M); s,cell,_,_=mstagechange.start(tr)
e=None; stage=0; stats={}
while stage<int(os.environ.get('ST','40')):
    ep=e; e=L.find_event_cell(s,e)
    if e is None: break
    if e!=ep: stage+=1
    ev,r=L.next_event(s,e)
    if ev!='event': break
    if ep is not None and old is not None:
        its_old=old[2]+[old[3]]
        pred=drop_event([(q,p if p else []) for q,p in its_old])
        new=r[2]+[r[3]]
        kind='return' if e==ep else 'newcell'
        from latestage import copy_sim
        from stage_change import separators
        if kind=='return':
            pr=[(q,p) for q,p in pred]
            rd=(r[0], [], pr[:-1], pr[-1])
            cp=copy_sim(s); L.write(cp,e,rd)
            endc=separators(e,rd)[-1][0]
            same=all(cp.t[i]==s.t[i] for i in range(e, endc))
            lo=L.linc(old[0])
            lok = lo is not None and [u for u in lo if u not in ('top','rest')][:len(r[0])-1]==[u for u in r[0] if u not in ('top','rest')][:len(r[0])-1]
            if not same:
                bad=[i-endc for i in range(e,endc) if cp.t[i]!=s.t[i]]
                if stats.get('shown',0)<8:
                    stats['shown']=stats.get('shown',0)+1
                    print('cells differ at (from the last item start)', bad[:10], 'len', len(bad), 'last two pred', [(len(q),val(q),len(p),val(p)) for q,p in pred[-2:]], 'got', [(len(q),val(q),len(p or []),val(p or [])) for q,p in new[-3:]])
            k2=('return cells up to the last item', same, 'left = linc', lok)
            stats[k2]=stats.get(k2,0)+1
        n=min(len(pred),len(new))
        ok=[ (list(pred[k][0])==list(new[k][0]) and (list(pred[k][1])==list(new[k][1] or []))) for k in range(n)]
        # count prefix of matching items
        pre=0
        while pre<n and ok[pre]: pre+=1
        key=(kind, 'all but last' if pre>=n-1 else ('prefix %d of %d'%(pre,n)))
        stats[key]=stats.get(key,0)+1
        if kind=='return' and pre<n-1 and stats[key]<=4:
            print('MISS', [(len(q),val(q),len(p or []),val(p or [])) for q,p in its_old], '->', [(len(q),val(q),len(p),val(p)) for q,p in pred], 'got', [(len(q),val(q),len(p or []),val(p or [])) for q,p in new])
    old=None
    while True:
        if L.law(r) is None: old=r; break
        j=L.longest(lambda x:L.jump(r,x))
        if j>1: L.write(s,e,L.jump(r,j-1))
        ev,r=L.next_event(s,e)
        if ev!='event': break
    if old is None: break
print(stats)
