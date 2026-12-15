# Exact closure check of a k-window language of pass-start words under py/stack.py's pass_map, iterated to a fixpoint.
# usage: window_closure.py k VMAX ITERS WORDFILE   (WORDFILE: one word c M per line, as printed by stacksim.c)
# Result 15 Dec 2026: no k from 4 to 8 closes; every run ends in a word with 0 0 then a nonzero entry (a halt).
import sys,os
from collections import defaultdict
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','py')); import stack as passfn
k=int(sys.argv[1]); VMAX=int(sys.argv[2]); maxit=int(sys.argv[3]); wfile=sys.argv[4]
def fl_block(a): return passfn.fl_block(a)
def windows_of(syms):
    s=['^']*(k-1)+syms+['$']
    return {tuple(s[i:i+k]) for i in range(len(s)-k+1)}
W=set()
for line in open(wfile):
    v=[int(ch) for ch in line.strip()]; W|=windows_of(v)
print('initial',len(W)); sys.stdout.flush()

def check(W):
    # input graph on (k-1)-histories
    nxt=defaultdict(list)
    for w in W: nxt[w[:-1]].append(w[-1])
    # co-reachability: histories from which '$' reachable
    hist=set(w[:-1] for w in W)|set(w[1:] for w in W)
    good=set(); changed=True
    rev=defaultdict(list)
    for w in W: rev[w[1:]].append(w[:-1])
    stack=[w[:-1] for w in W if w[-1]=='$']; good=set(stack)
    while stack:
        h=stack.pop()
        for g in rev[h]:
            if g not in good: good.add(g); stack.append(g)
    new=set(); fails=[]
    start=('^',)*(k-1)
    # transducer state: (phase, aprev, p) ; output tracker: (hist (k-1 tuple), zeros pending)
    init=(start,('c',None,0),(start,0))
    seen={init}; todo=[init]
    def out_emit(ot,syms,acc):
        h,z=ot
        for x in syms:
            if x==0:
                z+=1
                if z>2: acc.append(('zeros',)); return None
                continue
            while z>0:
                win=h+(0,)
                if win not in W: new.add(win)
                h=win[1:]; z-=1
            if x!='$' and x>VMAX: acc.append(('big',x)); return None
            win=h+(x,)
            if win not in W: new.add(win)
            h=win[1:]
        return (h,z)
    def out_end(ot):
        h,z=ot  # trailing zeros dropped
        win=h+('$',)
        if win not in W: new.add(win)
    while todo:
        ih,ts,ot=todo.pop()
        if ih not in good: continue
        for x in nxt[ih]:
            ih2=ih[1:]+(x,)
            if x!='$' and ih2 not in good: continue
            phase,ap,p=ts; acc=[]; emitted=[]; endflag=False; halt=False
            # transducer step
            def flush(a,p):
                if a==1: return p+3,[]
                if a==0: return None,None
                b=fl_block(a); b[0]+=p; return 2,b
            if phase=='c':
                ts2=('pair',x,0)
            elif phase=='copy':
                emitted=[x]; ts2=('copy',None,0)
                if x=='$': endflag=True
            elif phase=='pair':
                if x==1: ts2=('u',ap,p)
                elif x=='$':
                    p2,b=flush(ap+1,p); emitted=b+[1+p2,'$']; endflag=True; ts2=('copy',None,0)
                elif x>=2:
                    p2,b=flush(ap,p); emitted=b+[1+p2,x-2]; ts2=('copy',None,0)
                else: ts2=('z1',ap,p)
            elif phase=='u':
                u=0 if x=='$' else x
                p2,b=flush(ap,p); emitted=b
                if x=='$':
                    p3,b2=flush(2,p2); emitted=b+b2+[1+p3,'$']; endflag=True; ts2=('copy',None,0)
                else: ts2=('pair',u+1,p2)
            elif phase=='z1':
                if x=='$':
                    p2,b=flush(ap+1,p); emitted=b+[1+p2,'$']; endflag=True; ts2=('copy',None,0)
                elif x>=1:
                    b=fl_block(ap+1+2); b[0]+=p; emitted=b+[x]; ts2=('copy',None,0)
                else: ts2=('z2',ap,p)
            elif phase=='z2':
                if x=='$' or x==0:
                    p2,b=flush(ap+1,p); emitted=b+[1+p2]+(['$'] if x=='$' else []); endflag=(x=='$'); ts2=('copy',None,0)
                else:
                    fails.append(('HALT',ih,ts)); continue
            if ts2[2] is not None and ts2[2]>VMAX: fails.append(('bigp',ih,ts)); continue
            if endflag:
                emitted=[e for e in emitted if e!='$']
                ot2=out_emit(ot,emitted,acc)
                if ot2 is None: fails.append((acc,ih,ts)); continue
                out_end(ot2); continue
            ot2=out_emit(ot,emitted,acc)
            if ot2 is None: fails.append((acc,ih,ts)); continue
            st=(ih2,ts2,ot2)
            if st not in seen: seen.add(st); todo.append(st)
    return new,fails,len(seen)
for it in range(maxit):
    new,fails,ns=check(W)
    print('it',it,'|W|',len(W),'states',ns,'new',len(new),'fails',len(fails)); sys.stdout.flush()
    if fails:
        for f in fails[:8]: print('  ',f)
        break
    if not new: print('CLOSED k=%d |W|=%d'%(k,len(W))); 
    if not new: 
        import pickle; pickle.dump(W,open('W_k%d.pkl'%k,'wb')); break
    W|=new
