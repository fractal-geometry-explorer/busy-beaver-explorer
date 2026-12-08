"""The rule of a return on 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- (mirrored, renamed, from B).

A *return*: a carry leaves the last word R, and the run comes back to the same event cell. Rule tested here: the
return is the event with the carry out of R dropped (`drop_event`: Z empty, one unit into item 0, a unit is three
increments of Q, each wrap of Q three increments of P, each wrap of P a unit into the next item, and a unit past the
last item is lost), and the left words get one increment (`linc`). The script follows STAGES stages and compares the
next reading in the layout after each carry out with that prediction, item by item, and cell by cell up to the last
item.

usage: ST=STAGES python3 holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/py/mreturn_rule.py

Also, for every return, the steps of the return are run again from the carry out and the first cell right of the
event cell where D reads a 1 is found; the cells left of it are compared with the drop-law prediction ('drop law left
of first D1'), the cells right of it with the family's C-wave rule (`stage_change.predict`, None where it does not
apply), and the place of that D1 is classified: the `01` of an item, or the cell before the `11` of an item, with the
phases (a, b) there.
Last check ('right of D1'): the cells right of that first D1 at the end of the return are compared with the tape
at the moment of the D1.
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
e=None; stage=0; stats={}; SHOWN=[0]
from latestage import copy_sim
from stage_change import phases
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
        from stage_change import separators
        if kind=='return':
            import stage_change as SC
            sp=separators(e,old)
            pr=[(q,p) for q,p in pred]; rd=(r[0],[],pr[:-1],pr[-1])
            cp=copy_sim(s); L.write(cp,e,rd)
            sib,why=SC.predict(e,old)
            # D1 positions right of e during the return
            c=copy_sim(OLDS); t=c.t; d1=[]; n_=0
            while n_<10**6:
                if c.st==3 and t[c.p]==1 and c.p>e:
                    if not d1: SNAP=bytes(t)
                    d1.append(c.p-e)
                y=c.tr[(c.st,t[c.p])]; t[c.p]=y[0]; c.p+=y[1]; c.st=y[2]; n_+=1
                if c.st==0 and t[c.p]==0 and c.p==e and L.read(c,e) is not None: break
            hi=sp[-1][1]+4*len(old[3][1] or [])+8
            bad_drop=[i-e for i in range(e+1,hi) if cp.t[i]!=s.t[i]]
            bad_sib=None if sib is None else [i-e for i in sib if sib[i]!=s.t[i]]
            D1=min(d1) if d1 else None
            if D1 is None: key='no D1 on the right'
            else:
                okd = all(x>=D1 for x in bad_drop)
                oks = None if bad_sib is None else all(x<=D1 for x in bad_sib)
                key=('drop law left of first D1', okd, 'sibling rule right of it', oks, 'D1 count', len(d1))
            stats[key]=stats.get(key,0)+1
            if d1:
                x0=e+d1[0]; hi2=max(i for i in range(x0, x0+3000) if s.t[i] or SNAP[i])+1
                rng=range(x0+1, hi2)
                sh=[i-x0 for i in rng if s.t[i]!=SNAP[i-2]]
                same=[i-x0 for i in rng if s.t[i]!=SNAP[i]]
                k3=('right of D1: equal to the tape at the first D1 except cells', tuple(same[:3]) if len(same)<=2 else 'more')
                stats[k3]=stats.get(k3,0)+1
                if SHOWN[0]<int(os.environ.get('SHOW','0')) and same and sh:
                    SHOWN[0]+=1
                    print('R', 'D1', d1[:3], 'len', hi2-x0, 'diff vs moved', sh[:16], len(sh), 'diff vs same', same[:8], len(same))
                    print('  snap ', ' '.join(''.join(map(str,SNAP[i:i+2])) for i in range(x0-1, min(hi2,x0+80), 2)))
                    print('  new  ', ' '.join(''.join(map(str,s.t[i:i+2])) for i in range(x0-1, min(hi2,x0+80), 2)))
            if D1 is not None:
                m=len(sp); kind2=None
                for k,x in enumerate(sp):
                    if D1==x[1]-e: kind2=('01 of item', 'last' if k==m-1 else ('last-1' if k==m-2 else 'earlier'), 'phase', phases(its_old)[k])
                    if D1==x[0]-e-1: kind2=('before 11 of item', 'last' if k==m-1 else ('last-1' if k==m-2 else 'earlier'), 'phase of item before', phases(its_old)[k-1] if k else None)
                kind2=kind2 or ('elsewhere',)
                stats[kind2]=stats.get(kind2,0)+1
            if SHOWN[0]<int(os.environ.get('SHOW','0')) and key!=('drop law left of first D1', True, 'sibling rule right of it', True, 'D1 count', 1):
                SHOWN[0]+=1
                print('CASE', key, 'd1', d1[:6], 'seps', [(x[0]-e,x[1]-e) for x in sp], 'bad_drop', bad_drop[:12], 'bad_sib', None if bad_sib is None else sorted(bad_sib)[:12], why)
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
        if L.law(r) is None:
            old=r
            from latestage import copy_sim as _cs
            OLDS=_cs(s); break
        j=L.longest(lambda x:L.jump(r,x))
        if j>1: L.write(s,e,L.jump(r,j-1))
        ev,r=L.next_event(s,e)
        if ev!='event': break
    if old is None: break
print(stats)
