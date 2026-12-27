#!/usr/bin/env python3
"""Fit exact linear rules between consecutive round-level events of ./phase (built from phase.cpp).

  phase_rules.py N STEPS K [PATTERN]   N random segment tapes, STEPS steps or K left-end tapes each; prints, per source form
                                       (matching the regular expression PATTERN), the next forms with counts and the rule

A form keeps the words and writes N for a run of two or more a or b, and 1^k for a block of 1s left of the head; the rule
gives the new exponents from the old ones p0, p1, ... in order. Unchanged blocks at the right end are dropped. Where one
linear rule does not fit, the cases are split by one exponent modulo 2, 3 or 4."""
import re,sys,subprocess,collections,random
import numpy as np
def rle(w): return [(m.group(0)[0], len(m.group(0))) for m in re.finditer(r'a+|b+|0|1', w)]
W={'a':'10','b':'110','0':'0','1':'1'}
def form(ev):
    if ev[0]=='E': r=rle(ev[2:]); pre='E '; ps=[]
    else:
        l,q,rt=ev[2:].split('|'); r=rle(rt); ps=[]; lt=[]
        for m in re.finditer(r'a+|b+|0|1+',l):
            g=m.group(0)
            if g[0]=='1': lt.append('1^k'); ps.append(len(g))
            elif g[0]=='0' or len(g)==1: lt.append(g)
            else: lt.append(g[0]+'N'); ps.append(len(g))
        pre='T '+(' '.join(lt) or '-')+' '+q+' '
    return pre+' '.join(s if s in '01' or n==1 else s+'N' for s,n in r), tuple(ps+[n for s,n in r if s in 'ab' and n>1])
def events(words,steps=3000000,K=1000,blank=False,minrun=6):
    inp='\n'.join('0'+''.join(W[c] for c in w) for w in words)+'\n'
    if blank: inp='A\n'
    out=subprocess.run(['./phase',str(steps),str(K),str(minrun)],input=inp,capture_output=True,text=True).stdout.split('\n')
    runs=[[]]
    for o in out:
        if o in('END','HALT','TIMEOUT'): runs.append([])
        elif o: runs[-1].append(o)
    return [r for r in runs if r]
def collect(runs,D):
    for r in runs:
        f=[form(w) for w in r]
        for (fa,pa),(fb,pb) in zip(f,f[1:]): D[(fa,fb)].append((pa,pb))
def fit(pairs):
    A=np.array([list(p[0])+[1] for p in pairs],float); B=np.array([list(p[1]) for p in pairs],float)
    if B.shape[1]==0: return np.zeros((0,A.shape[1])),True
    X,res,rk,sv=np.linalg.lstsq(A,B,rcond=None); return np.round(X.T,3),bool(np.allclose(A@X,B,atol=1e-6))
def show(X):
    out=[]
    for row in X:
        t=[('' if abs(c-1)<1e-9 else '%g*'%c)+'p%d'%i for i,c in enumerate(row[:-1]) if abs(c)>1e-9]
        if abs(row[-1])>1e-9 or not t: t.append('%g'%row[-1])
        out.append('+'.join(t).replace('+-','-'))
    return '('+', '.join(out)+')'
def randtapes(n,seed,xm=40,ym=9,zm=14):
    random.seed(seed); ws=[]
    for _ in range(n):
        w='a'*random.randint(0,xm)
        for i in range(random.choice([0,1,1,2,3])): w+='0a'+'b'*random.randint(0,ym)+'a'*random.randint(0,zm)
        ws.append(w+'0a'+'b'*random.randint(0,ym)+'1')
    return ws
if __name__=='__main__':
    NOT=0
    D=collections.defaultdict(list); collect(events(randtapes(int(sys.argv[1]),7),steps=int(float(sys.argv[2])),K=int(sys.argv[3])),D)
    print(sum(len(v) for v in D.values()),'transitions,',len(D),'form pairs')
    def split(f): return f.split(' ')
    agg=collections.defaultdict(list)
    for (fa,fb),v in D.items():
        A=split(fa);B=split(fb)
        # count params in common suffix
        i=0
        while i<min(len(A),len(B))-3 and A[-1-i]==B[-1-i]: i+=1
        # verify the suffix params unchanged; number of N params in suffix
        ns=sum(t.endswith('N') for t in A[len(A)-i:]) if i else 0
        ok=all(p[0][len(p[0])-ns:]==p[1][len(p[1])-ns:] for p in v) if ns else True
        if not ok: i=0; ns=0
        ka=' '.join(A[:len(A)-i]); kb=' '.join(B[:len(B)-i])
        agg[(ka,kb)]+= [ (p[0][:len(p[0])-ns], p[1][:len(p[1])-ns]) for p in v]
    by=collections.defaultdict(list)
    for (a,b),v in agg.items(): by[a].append((b,v))
    pat=sys.argv[4] if len(sys.argv)>4 else ''
    for a,l in sorted(by.items(),key=lambda x:-sum(len(v) for _,v in x[1])):
        if not re.search(pat,a): continue
        print(a,' [%d]'%sum(len(v) for _,v in l))
        for b,v in sorted(l,key=lambda x:-len(x[1])):
            X,ok=fit(v)
            if ok: print('    -> %-34s %7d %s'%(b,len(v),show(X))); continue
            # split by parity of each param
            np_=len(v[0][0]); done=False
            for i in range(np_):
                for M in (2,3,4):
                    g=collections.defaultdict(list)
                    for p in v: g[p[0][i]%M].append(p)
                    if all(fit(x)[1] for x in g.values()):
                        for r,x in sorted(g.items()): print('    -> %-34s %7d p%d%%%d=%d: %s'%(b,len(x),i,M,r,show(fit(x)[0])))
                        done=True; break
                if done: break
            if not done: print('    -> %-34s %7d NOT LINEAR'%(b,len(v))); NOT+=1
    print('not linear even after splitting:',NOT)
