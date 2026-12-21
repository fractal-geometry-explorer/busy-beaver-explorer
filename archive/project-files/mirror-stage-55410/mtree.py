# Record every block visit of a return whose visit tree reaches past the end of the chain (rows of mwave_gen.py).
# usage: ST=20 python3 holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/py/mwave_rec.py | grep "^R"
"""Where a return of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- turns back, predicted from the phases.

`mreturn_rule.py` with one more check ('D1 place predicted from the phases'). Going left from the end of the chain,
the return in C meets the items from the last one down; with (a, b) the phases of an item (`stage_change.phases`):
b = 2: D first reads a 1 at the item's `01`; else a = 2: at the cell before its `11`; else (a, b in {1, 3}) the
wave crosses the item (leaving it in A when a = 1 and in D when a = 3) and goes on. No item stops it: no D1.

usage: ST=STAGES python3 holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/py/mreturn_hit.py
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
            starts={x[0]:k for k,x in enumerate(sp)}; crossed={}; right_end=max(x[1] for x in sp)
            reached_end=False
            BND={}
            for kk,(a0,a1,q_,p_) in enumerate(sp):
                BND[a0]=('11',kk); 
                for i in range(len(q_)): BND[a0+2+4*i]=('Q',kk)
                BND[a1]=('01',kk)
                pl=len(p_ or [])
                for i in range(pl): BND[a1+2+4*i]=('P',kk)
                if kk<len(sp)-1: BND[a1+2+4*pl]=('10',kk)
            bl=sorted(BND); nxt={b:(bl[i+1] if i+1<len(bl) else b+4) for i,b in enumerate(bl)}
            stk={}; REC=[]; prevp=c.p
            while n_<10**6:
                for b_ in stk: stk[b_][4]=max(stk[b_][4],c.p)
                if c.p in BND and prevp==c.p-1 and c.p not in stk:
                    stk[c.p]=['ABCDEF'[c.st], ''.join(str(t[i]) for i in range(c.p,nxt[c.p])), [], c.p, c.p]
                if c.p>right_end+4*len(old[3][1] or [])+2: reached_end=True
                if reached_end and not d1 and c.p in starts and t[c.p]==1 and starts[c.p] not in crossed:
                    pass
                if c.st==3 and t[c.p]==1 and c.p>e: d1.append(c.p-e)
                p0=c.p
                y=c.tr[(c.st,t[c.p])]; t[c.p]=y[0]; c.p+=y[1]; c.st=y[2]; n_+=1
                if reached_end and not d1 and y[1]<0 and p0 in starts and starts[p0] not in crossed:
                    crossed[starts[p0]]='CDEFAB'[0] if False else 'ABCDEF'[c.st]
                prevp=p0
                if y[1]<0 and p0 in stk:
                    o=stk.pop(p0); ex='ABCDEF'[c.st]
                    par=max([b for b in stk if b<p0], default=None)
                    if par is not None: stk[par][2].append((o[0],ex))
                    if o[4]>right_end: REC.append((p0-e,BND[p0], o[0], tuple(o[2]), ex, o[1], ''.join(str(t[i]) for i in range(p0,nxt[p0]))))
                if c.st==0 and t[c.p]==0 and c.p==e and L.read(c,e) is not None: break
            PH=phases(old[2]+[old[3]]); DD=min(d1) if d1 else None
            if any(PH and PH[bk[1]]==(1,1) and bk[1]<len(sp)-1 and DD is not None and DD<sp[bk[1]][0]-e and bk[0]=='11' for (_p,bk,a,calls,b,x0,x1) in REC) and SHOWN[0]<3:
              SHOWN[0]+=1
              print('TREE', [(x[0]-e,x[1]-e,len(x[2]),len(x[3] or [])) for x in sp], PH, DD)
              for (pp,bk,a,calls,b,x0,x1) in REC:
                print('N', pp, bk, a, '-'.join(x+y for x,y in calls) or '.', b, x0, x1)
            for (pp,bk,a,calls,b,x0,x1) in REC:
                kk=bk[1]; ss=sp[kk][0]
                print('R', bk[0], str(PH[kk] if PH else None).replace(' ',''), 'right' if (DD is not None and DD<ss-e) else 'left', 'last' if kk==len(sp)-1 else 'mid', a, '-'.join(x+y for x,y in calls) or '.', b, x0[:4], x1[:4])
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
            ph_=phases(its_old) or [(0,0)]*len(its_old); W_=[(len(q)>0,len(p or [])>0) for q,p in its_old]
            pred_=None
            for k in range(len(sp)-1,-1,-1):
                a_,b_=ph_[k]
                if b_==2: pred_=('01 of item',k); break
                if a_==2: pred_=('before 11 of item',k); break
            act_=None
            if D1 is not None:
                for k,x in enumerate(sp):
                    if D1==x[1]-e: act_=('01 of item',k)
                    if D1==x[0]-e-1: act_=('before 11 of item',k)
                if act_ is None: act_=('elsewhere',D1)
            k6=('D1 place predicted from the phases', pred_==act_, 'predicted none' if pred_ is None else '', 'actual none' if act_ is None else '')
            stats[k6]=stats.get(k6,0)+1
            if pred_!=act_ and stats[k6]<=6: print('PRED', pred_, 'ACT', act_, ph_, W_)
            if D1 is not None:
                m=len(sp); kind2=None
                for k,x in enumerate(sp):
                    if D1==x[1]-e: kind2=('01 of item', 'last' if k==m-1 else ('last-1' if k==m-2 else 'earlier'), 'phase', phases(its_old)[k])
                    if D1==x[0]-e-1: kind2=('before 11 of item', 'last' if k==m-1 else ('last-1' if k==m-2 else 'earlier'), 'phase of item before', phases(its_old)[k-1] if k else None)
                kind2=kind2 or ('elsewhere',)
                loc=[k for k,x in enumerate(sp) if D1==x[1]-e or D1==x[0]-e-1]
                if loc:
                    K=loc[0]; ph=phases(its_old); W=[(len(q)>0,len(p or [])>0) for q,p in its_old]
                    for k in range(m-1, K, -1):
                        if k in crossed:
                            key4=('cross', 'item', ph[k], 'nonempty QP', W[k], 'state left of its 11', crossed[k], 'next phase', ph[k-1])
                            stats[key4]=stats.get(key4,0)+1
                    key5=('hit', kind2[0], ph[K], W[K], 'entered in', crossed.get(K+1,'end'))
                    stats[key5]=stats.get(key5,0)+1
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
