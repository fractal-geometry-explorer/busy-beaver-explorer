# coltree: every way a head can leave its travel rhythm, by exhaustive case analysis on the cells it reads.
# Travel rules are those of gencol.cpp (one-cycle shift rules  s> w -> w' s>  and mirrors, |w| <= P).  From a state s
# with every cell unknown, the run is followed; an unknown cell that is read (by the machine or by the test "does a
# travel rule apply here") splits the case in two.  A case ends when the machine halts (a *halting window*), when a
# travel rule applies after at least one step (a *collision*), or at the depth limit (*open*).  The cases of one state
# partition all tapes, so: the machine halts iff, right after some travel step (or at the start), the tape around the
# head matches a halting window of the head's state -- provided no case is open.
# usage: python3 coltree.py MACHINE [P=12] [maxsteps=300]
import sys
sys.setrecursionlimit(100000)
def parse(s):
    T={}
    for i,g in enumerate(s.split('_')):
        for r in range(2):
            t=g[3*r:3*r+3]
            T[(i,r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
def find_rules(T,P):
    """rules[(s,d)] = {word (tuple, travel order): (out tuple, steps)}; only words with no shorter rule as a prefix"""
    rules={}
    for s in range(6):
        for d in (1,-1):
            R={}
            for L in range(1,P+1):
                for w in range(1<<L):
                    c=[(w>>i)&1 for i in range(L)]; key=tuple(c)
                    if any(key[:q] in R for q in range(1,L)): continue
                    p=0;st=s;n=0;ok=False
                    while n<4*L*L+50:
                        tr=T[(st,c[p])]
                        if tr is None: break
                        c[p]=tr[0];p+=tr[1]*d;st=tr[2];n+=1
                        if p<0: break
                        if p>=L: ok=(st==s);break
                    if ok: R[key]=(tuple(c),n)
            if R: rules[(s,d)]=R
    return rules
def tries(rules):
    tr={}
    for k,R in rules.items():
        root={}
        for w in R:
            n=root
            for b in w: n=n.setdefault(b,{})
            n['$']=w
        tr[k]=root
    return tr
def enumerate_state(T,TR,s0,maxsteps=300,maxwin=80):
    leaves=[]
    def applies(tape,p,st):
        """('rule',d,w) | ('no',) | ('ask',cell)"""
        for d in (-1,1):
            n=TR.get((st,d))
            if n is None: continue
            q=p
            while True:
                if '$' in n: return ('rule',d,n['$'])
                if q not in tape: return ('ask',q)
                n=n.get(tape[q])
                if n is None: break
                q+=d
        return ('no',)
    def go(tape,init,p,st,steps):
        while True:
            a=applies(tape,p,st)
            if a[0]=='ask' or (a[0]=='no' and p not in tape):
                q=a[1] if a[0]=='ask' else p
                for b in (0,1):
                    t2=dict(tape);i2=dict(init);t2[q]=b;i2[q]=b
                    go(t2,i2,p,st,steps)
                return
            if a[0]=='rule':
                if steps>0: leaves.append(('col',init,dict(tape),p,st,steps,a[1]))
                else: leaves.append(('travel',init,dict(tape),p,st,0,a[1]))
                return
            tr=T[(st,tape[p])]
            if tr is None:
                leaves.append(('halt',init,dict(tape),p,st,steps,0)); return
            if steps>=maxsteps or (init and max(init)-min(init)>maxwin):
                leaves.append(('open',init,dict(tape),p,st,steps,0)); return
            tape[p]=tr[0];p+=tr[1];st=tr[2];steps+=1
    go({},{},0,s0,0)
    return leaves
def show(init,p0,s0):
    lo=min(list(init)+[p0]);hi=max(list(init)+[p0])
    o=''
    for x in range(lo,hi+1):
        if x==p0: o+='['+'ABCDEF'[s0]+']'
        o+=str(init[x]) if x in init else '.'
    return o
def show_after(init,tape,p,st):
    lo=min(list(init)+[p]);hi=max(list(init)+[p])
    o=''
    for x in range(lo,hi+1):
        if x==p: o+='['+'ABCDEF'[st]+']'
        o+=str(tape[x]) if x in tape else '.'
    return o
if __name__=='__main__':
    M=sys.argv[1];P=int(sys.argv[2]) if len(sys.argv)>2 else 12;ms=int(sys.argv[3]) if len(sys.argv)>3 else 300
    T=parse(M);rules=find_rules(T,P);TR=tries(rules)
    for s in range(6):
        if not any((s,d) in rules for d in (1,-1)):
            print('state','ABCDEF'[s],'has no travel rule'); continue
        lv=enumerate_state(T,TR,s,ms)
        cnt={}
        for l in lv: cnt[l[0]]=cnt.get(l[0],0)+1
        print('state','ABCDEF'[s],cnt)
        for kind,init,tape,p,st,steps,d in lv:
            if kind=='travel': continue
            print(' ',kind,show(init,0,s),'->',show_after(init,tape,p,st),{1:'>',-1:'<',0:''}[d],f'({steps} steps)')
